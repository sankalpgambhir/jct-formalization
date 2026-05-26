#!/usr/bin/env python3
"""
Extract theorem counts, definitions, and vocabulary from Mizar MML prel files
for all articles in the Jordan Curve Theorem dependency chain.

Also reads the actual .miz source files to extract theorem/definition labels
more accurately.

Outputs: scripts/jordan_blueprint.json
"""

import json
import os
import re
import sys
from collections import defaultdict
from pathlib import Path
from xml.etree import ElementTree as ET

BASE = Path(__file__).resolve().parent.parent
PREL_DIR = BASE / "mizar-rs" / "miz" / "mizshare" / "prel"
MML_DIR  = BASE / "mizar-rs" / "miz" / "mizshare" / "mml"
MML_VCT  = BASE / "mizar" / "share" / "mml.vct"
DEPS_FILE = Path(__file__).resolve().parent / "jordan_deps.json"
OUT_FILE  = Path(__file__).resolve().parent / "jordan_blueprint.json"


def load_deps():
    with open(DEPS_FILE) as f:
        return json.load(f)


def parse_vocabulary(mml_vct: Path) -> dict[str, list[dict]]:
    """Parse mml.vct to extract symbol names per article."""
    KIND_MAP = {
        "O": "functor",
        "V": "attribute",
        "M": "mode",
        "R": "predicate",
        "G": "structure",
        "K": "selector",
        "U": "selector",
        "L": "right_bracket",
    }
    vocab = {}
    current_article = None
    symbols = []
    with open(mml_vct) as f:
        for line in f:
            line = line.rstrip("\n")
            if line.startswith("#"):
                if current_article is not None:
                    vocab[current_article.lower()] = symbols
                current_article = line[1:]
                symbols = []
            elif current_article and line and not line[0].isdigit() and len(line) > 1:
                kind_char = line[0]
                rest = line[1:].split()
                name = rest[0] if rest else ""
                if name:
                    symbols.append({
                        "kind": KIND_MAP.get(kind_char, kind_char),
                        "kind_char": kind_char,
                        "name": name,
                    })
    if current_article is not None:
        vocab[current_article.lower()] = symbols
    return vocab


def count_xml_elements(filepath: Path) -> dict:
    """Count top-level elements in a prel XML file."""
    counts = {}
    try:
        tree = ET.parse(filepath)
        root = tree.getroot()
        for child in root:
            if child.tag == "Signature":
                continue
            tag = child.tag
            kind = child.get("kind", "")
            key = f"{tag}:{kind}" if kind else tag
            counts[key] = counts.get(key, 0) + 1
    except ET.ParseError:
        pass
    return counts


def extract_constructors(filepath: Path) -> list[dict]:
    """Extract constructor info from a .dco file."""
    constructors = []
    try:
        tree = ET.parse(filepath)
        root = tree.getroot()
        for constr in root.findall("Constructor"):
            info = {
                "kind": constr.get("kind", ""),
                "nr": constr.get("nr", ""),
                "aid": constr.get("aid", ""),
                "relnr": constr.get("relnr", ""),
            }
            # Count properties
            props = constr.find("Properties")
            if props is not None:
                info["properties"] = [p.tag for p in props]
            constructors.append(info)
    except ET.ParseError:
        pass
    return constructors


def extract_theorem_count(filepath: Path) -> dict:
    """Count theorems by kind in a .the file."""
    counts = {"T": 0, "D": 0}  # T=theorem, D=definitional theorem
    try:
        tree = ET.parse(filepath)
        root = tree.getroot()
        for thm in root.findall("Theorem"):
            kind = thm.get("kind", "T")
            counts[kind] = counts.get(kind, 0) + 1
    except ET.ParseError:
        pass
    return counts


def extract_scheme_count(filepath: Path) -> int:
    try:
        tree = ET.parse(filepath)
        root = tree.getroot()
        return len(root.findall("Scheme"))
    except (ET.ParseError, FileNotFoundError):
        return 0


def extract_miz_summary(miz_path: Path) -> dict:
    """Extract a structured summary from a .miz source file."""
    if not miz_path.exists():
        return {}

    result = {
        "title": "",
        "author": "",
        "theorems": 0,
        "definitions": 0,
        "registrations": 0,
        "schemes": 0,
        "environ_theorems": [],
        "environ_constructors": [],
    }

    try:
        text = miz_path.read_text(errors="replace")
    except Exception:
        return result

    # Extract header
    title_match = re.search(r"::\s*(.*?)(?:\n|$)", text)
    if title_match:
        # Usually the file starts with :: Title
        for line in text.split("\n")[:10]:
            if line.strip().startswith("::"):
                t = line.strip().lstrip(":").strip()
                if t and not t.startswith("by") and not t.startswith("Copyright"):
                    result["title"] = t
                    break

    # Count theorems, definitions by scanning keywords
    # These are rough counts from source
    result["theorems"] = len(re.findall(r"^theorem\b", text, re.MULTILINE))
    result["definitions"] = len(re.findall(r"^definition\b", text, re.MULTILINE))
    result["registrations"] = len(re.findall(r"^registration\b", text, re.MULTILINE))
    result["schemes"] = len(re.findall(r"^scheme\b", text, re.MULTILINE))

    # Extract environ section for theorems/constructors directives
    environ_match = re.search(r"environ(.*?)begin", text, re.DOTALL)
    if environ_match:
        env_text = environ_match.group(1)
        thm_match = re.search(r"theorems\s+(.*?);", env_text, re.DOTALL | re.IGNORECASE)
        if thm_match:
            result["environ_theorems"] = [
                s.strip().lower() for s in thm_match.group(1).replace("\n", " ").split(",")
                if s.strip()
            ]
        constr_match = re.search(r"constructors\s+(.*?);", env_text, re.DOTALL | re.IGNORECASE)
        if constr_match:
            result["environ_constructors"] = [
                s.strip().lower() for s in constr_match.group(1).replace("\n", " ").split(",")
                if s.strip()
            ]

    return result


def prel_file(article: str, ext: str) -> Path:
    """Get the path to a prel file for an article."""
    first_letter = article[0].lower()
    return PREL_DIR / first_letter / f"{article}.{ext}"


def main():
    print("Loading dependency graph...")
    deps = load_deps()
    jordan_articles = set()
    for cat_articles in deps["categories"].values():
        jordan_articles.update(cat_articles)

    print(f"Processing {len(jordan_articles)} articles...")

    print("Parsing vocabulary...")
    vocabulary = parse_vocabulary(MML_VCT)

    blueprint = {}

    for article in sorted(jordan_articles):
        info = {
            "order": deps["article_order"].get(article),
            "category": None,
            "vocab": vocabulary.get(article, []),
            "direct_deps": deps["dep_graph"].get(article, []),
        }

        # Determine category
        for cat, arts in deps["categories"].items():
            if article in arts:
                info["category"] = cat
                break

        # Extract from prel files
        the_path = prel_file(article, "the")
        if the_path.exists():
            info["theorem_counts"] = extract_theorem_count(the_path)

        dco_path = prel_file(article, "dco")
        if dco_path.exists():
            constructors = extract_constructors(dco_path)
            info["constructors"] = constructors

        sch_path = prel_file(article, "sch")
        if sch_path.exists():
            info["scheme_count"] = extract_scheme_count(sch_path)

        # Extract from .miz source
        miz_path = MML_DIR / f"{article}.miz"
        miz_summary = extract_miz_summary(miz_path)
        if miz_summary:
            info["miz_summary"] = miz_summary

        blueprint[article] = info

    # Focus report on jordan-specific articles
    print("\n=== Jordan-Specific Articles ===\n")
    for cat in ["jordan", "goboard", "special_polygon", "euclidean_plane", "topology"]:
        cat_articles = deps["categories"].get(cat, [])
        if not cat_articles:
            continue
        print(f"\n--- {cat.upper()} ({len(cat_articles)} articles) ---")
        for art in cat_articles:
            b = blueprint.get(art, {})
            thm = b.get("theorem_counts", {})
            miz = b.get("miz_summary", {})
            vocab = b.get("vocab", [])
            constrs = b.get("constructors", [])
            title = miz.get("title", "")
            n_thm = thm.get("T", 0)
            n_def_thm = thm.get("D", 0)
            n_constr = len(constrs)
            n_def = miz.get("definitions", 0)
            n_src_thm = miz.get("theorems", 0)
            vocab_names = [v["name"] for v in vocab]
            print(f"  [{b.get('order', '?')}] {art}: {title}")
            print(f"       theorems={n_src_thm} defs={n_def} constructors={n_constr} "
                  f"prel_thm={n_thm}+{n_def_thm}D")
            if vocab_names:
                print(f"       vocab: {', '.join(vocab_names)}")

    # Write output
    output = {
        "total_articles": len(blueprint),
        "categories": {cat: arts for cat, arts in deps["categories"].items()},
        "articles": blueprint,
    }

    print(f"\nWriting {OUT_FILE}...")
    with open(OUT_FILE, "w") as f:
        json.dump(output, f, indent=2, default=str)
    print("Done.")


if __name__ == "__main__":
    main()
