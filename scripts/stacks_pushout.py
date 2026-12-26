"""Factor three unchanged sections of the pinned Stacks sources for low-memory builds.

This is a local, reversible import refactoring. No theorem in these sections is
renamed, edited, or replaced by an assumption. See docs/STACKS_RUNTIME.md.
"""
import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
STACKS = ROOT / '.lake/packages/Stacks'
REV = '5ed82d14634e8d9576bb844c7bd4e3da66d450e7'
REL = Path('StacksFrontier/RingTheory/MilnorPatching/Relative.lean')
BASE = Path('StacksFrontier/AlgebraicGeometry/Descent/ModuleBaseChange.lean')
PART = REL.with_name('PushoutBaseChange.lean')
NOTICE = ('/- Local import refactoring by nc-cubic-lean for memory-constrained builds.\n'
          f'   Stacks {REV}, Apache-2.0. -/\n')


def git(*args):
    return subprocess.check_output(['git', '-C', str(STACKS), *args]).decode()


def split(relative, base):
    """Return proposed texts, copying the declarations byte for byte."""
    start = relative.index('section Pushout\n')
    stop = relative.index('lemma extension_iso_one_tmul\n', start)
    header = relative[:relative.index('/-!')]
    context = relative[relative.index('section\n\nopen CategoryTheory CategoryTheory.Limits\n'
                                      'open scoped ChangeOfRings TensorProduct'):start]
    body = relative[start:stop]
    if not body.endswith('end Tensor\n\n'):
        raise ValueError('Unexpected Stacks section boundaries')
    part = NOTICE + header + context + body + 'end\n\nend MilnorPatching\n\nend\n'
    old = 'public import StacksFrontier.RingTheory.MilnorPatching.Relative\n'
    new = 'public import StacksFrontier.RingTheory.MilnorPatching.PushoutBaseChange\n'
    if base.count(old) != 1:
        raise ValueError('Unexpected imports in ModuleBaseChange')
    # Keep Relative as a public re-export so consumers of both files get
    # exactly one copy of each declaration.
    rest = NOTICE + header + new + relative[len(header):start] + relative[stop:]
    return {PART: part, REL: rest, BASE: NOTICE + base.replace(old, new)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--restore', action='store_true', help='restore the two pinned imports')
    parser.add_argument('--check', action='store_true', help='report the current layout only')
    args = parser.parse_args()
    if git('rev-parse', 'HEAD').strip() != REV:
        raise SystemExit('Unexpected Stacks revision. No changes made.')
    original = {p: git('show', f'{REV}:{p}') for p in [REL, BASE]}
    original[PART] = None
    factored = split(original[REL], original[BASE])
    current = {}
    for path in original:
        file = STACKS / path
        if file.is_symlink():
            raise SystemExit(f'Refusing to edit symlink {file}')
        current[path] = file.read_bytes().decode() if file.exists() else None
        if current[path] not in (original[path], factored[path]):
            raise SystemExit(f'Unexpected content at {file}. No changes made.')
    if args.check:
        if current == original:
            print('Stacks: pinned layout')
        elif current == factored:
            print('Stacks: split pushout sections (unchanged declarations)')
        else:
            raise SystemExit('Incomplete local split. Rerun this script to finish or restore.')
        return
    target = original if args.restore else factored
    for path, text in target.items():
        file = STACKS / path
        if current[path] == text:
            continue
        if text is None:
            # The only absent upstream file is our exact generated section.
            file.unlink()
        else:
            file.write_bytes(text.encode())
    print('Stacks: restored pinned layout' if args.restore else
          'Stacks: split pushout sections (unchanged declarations)')


if __name__ == '__main__':
    main()
