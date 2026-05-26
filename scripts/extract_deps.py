#!/usr/bin/env python3
"""
Extract dependency graph from Mizar MML prel files.

Parses the <Signature> sections of .the (theorem), .dco (constructor),
.def (definition), .dcl (registration) files to build a DAG of article
dependencies, then computes the transitive closure from `jordan`.

Outputs: scripts/jordan_deps.json
"""

import json
import os
import sys
from collections import defaultdict
from pathlib import Path
from xml.etree import ElementTree as ET

PREL_DIR = Path(__file__).resolve().parent.parent / "mizar-rs" / "miz" / "mizshare" / "prel"
MML_LAR  = Path(__file__).resolve().parent.parent / "mizar" / "share" / "mml.lar"
MML_VCT  = Path(__file__).resolve().parent.parent / "mizar" / "share" / "mml.vct"
OUT_FILE = Path(__file__).resolve().parent / "jordan_deps.json"


def parse_article_order(mml_lar: Path) -> dict[str, int]:
    """Read mml.lar to get canonical ordering of articles."""
    order = {}
    with open(mml_lar) as f:
        for i, line in enumerate(f, 1):
            name = line.strip().lower()
            if name:
                order[name] = i
    return order


def parse_vocabulary(mml_vct: Path) -> dict[str, dict]:
    """Parse mml.vct to extract symbol names per article."""
    vocab = {}
    current_article = None
    symbols = []
    with open(mml_vct) as f:
        for line in f:
            line = line.strip()
            if line.startswith("#"):
                if current_article is not None:
                    vocab[current_article.lower()] = symbols
                current_article = line[1:]
                symbols = []
            elif current_article and line and not line[0].isdigit():
                # Symbol lines start with a kind letter (O, V, M, R, G, K, U, L)
                kind = line[0]
                name = line[1:].split()[0] if len(line) > 1 else ""
                if name:
                    symbols.append({"kind": kind, "name": name})
    if current_article is not None:
        vocab[current_article.lower()] = symbols
    return vocab


def find_prel_files(prel_dir: Path) -> dict[str, list[Path]]:
    """Index all prel files by article name."""
    articles = defaultdict(list)
    for subdir in sorted(prel_dir.iterdir()):
        if subdir.is_dir() and len(subdir.name) == 1:
            for f in sorted(subdir.iterdir()):
                stem = f.stem.lower()
                articles[stem].append(f)
    return dict(articles)


def extract_signature(filepath: Path) -> list[str]:
    """Extract ArticleID names from the Signature section of a prel XML file."""
    deps = []
    try:
        tree = ET.parse(filepath)
        root = tree.getroot()
        sig = root.find("Signature")
        if sig is not None:
            for aid in sig.findall("ArticleID"):
                name = aid.get("name", "").lower()
                if name and name != "hidden":
                    deps.append(name)
    except ET.ParseError:
        print(f"  Warning: XML parse error in {filepath}", file=sys.stderr)
    return deps


def build_dep_graph(prel_index: dict[str, list[Path]]) -> dict[str, set[str]]:
    """Build dependency graph: article -> set of direct dependencies."""
    graph = {}
    for article, files in prel_index.items():
        deps = set()
        for f in files:
            for dep in extract_signature(f):
                if dep != article:
                    deps.add(dep)
        graph[article] = deps
    return graph


def transitive_closure(graph: dict[str, set[str]], root: str) -> set[str]:
    """Compute all articles reachable from root in the dependency graph."""
    visited = set()
    stack = [root]
    while stack:
        node = stack.pop()
        if node in visited:
            continue
        visited.add(node)
        for dep in graph.get(node, set()):
            if dep not in visited:
                stack.append(dep)
    return visited


def classify_article(name: str) -> str:
    """Classify an article into a category."""
    n = name.lower()
    # Jordan-specific
    if n.startswith("jordan") or n == "jordan":
        return "jordan"
    if n.startswith("goboard") or n.startswith("gobrd"):
        return "goboard"
    if n.startswith("sppol") or n.startswith("sprect"):
        return "special_polygon"
    if n.startswith("topreal") or n in ("topreala", "toprealb", "toprealc"):
        return "euclidean_plane"
    if n == "euclid" or n.startswith("euclid"):
        return "euclidean_plane"
    if n.startswith("jgraph"):
        return "jordan"
    if n.startswith("pscomp") or n.startswith("pcomps"):
        return "topology"
    if n.startswith("brouwer"):
        return "topology"
    if n.startswith("borsuk"):
        return "topology"
    if n.startswith("connsp") or n.startswith("compts") or n.startswith("tops_") or n == "pre_topc":
        return "topology"
    if n.startswith("topgrp") or n.startswith("topalg"):
        return "topology"
    if n.startswith("topmetr"):
        return "topology"
    if n.startswith("metric"):
        return "topology"
    return "foundational"


def main():
    print("Parsing article ordering from mml.lar...")
    article_order = parse_article_order(MML_LAR)
    print(f"  Found {len(article_order)} articles")

    print("Parsing vocabulary from mml.vct...")
    vocabulary = parse_vocabulary(MML_VCT)
    print(f"  Found vocabulary for {len(vocabulary)} articles")

    print("Indexing prel files...")
    prel_index = find_prel_files(PREL_DIR)
    print(f"  Found {len(prel_index)} articles with prel data")

    print("Building dependency graph...")
    dep_graph = build_dep_graph(prel_index)

    print("Computing transitive closure from 'jordan'...")
    jordan_deps = transitive_closure(dep_graph, "jordan")
    print(f"  Jordan depends on {len(jordan_deps)} articles (including itself)")

    # Classify
    categories = defaultdict(list)
    for art in sorted(jordan_deps):
        cat = classify_article(art)
        categories[cat].append(art)

    print("\nDependency categories:")
    for cat in ["foundational", "topology", "euclidean_plane", "goboard",
                 "special_polygon", "jordan"]:
        arts = categories.get(cat, [])
        print(f"  {cat}: {len(arts)} articles")
        for a in sorted(arts, key=lambda x: article_order.get(x, 9999)):
            order = article_order.get(a, "?")
            print(f"    [{order}] {a}")

    # Build output
    result = {
        "root": "jordan",
        "total_deps": len(jordan_deps),
        "article_order": {a: article_order.get(a, None) for a in jordan_deps},
        "categories": {cat: sorted(arts, key=lambda x: article_order.get(x, 9999))
                       for cat, arts in categories.items()},
        "dep_graph": {a: sorted(dep_graph.get(a, set()))
                      for a in sorted(jordan_deps)},
        "vocabulary": {a: vocabulary.get(a, []) for a in sorted(jordan_deps)
                       if a in vocabulary},
    }

    print(f"\nWriting {OUT_FILE}...")
    with open(OUT_FILE, "w") as f:
        json.dump(result, f, indent=2)
    print("Done.")


if __name__ == "__main__":
    main()
