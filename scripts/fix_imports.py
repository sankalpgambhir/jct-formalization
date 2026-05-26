#!/usr/bin/env python3
"""Move doc comment headers after import blocks in Lean files."""
import glob

files = glob.glob('jord/Jord/**/*.lean', recursive=True)
fixed = 0
for f in sorted(files):
    with open(f) as fh:
        content = fh.read()
    lines = content.split('\n')
    if lines and lines[0].startswith('/-!') and len(lines) > 2 and lines[1] == '' and lines[2].startswith('import'):
        header = lines[0]
        i = 2
        while i < len(lines) and (lines[i].startswith('import') or lines[i] == ''):
            i += 1
        new_lines = lines[2:i] + ['', header] + lines[i:]
        with open(f, 'w') as fh:
            fh.write('\n'.join(new_lines))
        fixed += 1
        print(f'Fixed: {f}')
    else:
        print(f'Skipped: {f}')
print(f'\nFixed {fixed} files')
