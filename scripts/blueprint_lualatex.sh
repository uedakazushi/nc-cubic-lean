#!/usr/bin/env bash
# LuaLaTeX engine used by Verso Blueprint; add Japanese text support to generated TeX.
set -euo pipefail
command -v lualatex >/dev/null || {
  echo '[nc-cubic] LuaLaTeX is required for the Blueprint PDF.' >&2
  exit 1
}
command -v kpsewhich >/dev/null || {
  echo '[nc-cubic] kpsewhich (TeX Live) is required for the Blueprint PDF.' >&2
  exit 1
}
if [[ -z "$(kpsewhich luatexja.sty)" ]]; then
  echo '[nc-cubic] The luatexja package is missing. Install LuaTeX-ja with your TeX distribution.' >&2
  exit 1
fi
python3 - <<'PY'
from pathlib import Path
import re

tex = Path('main.tex')
if not tex.is_file():
    raise SystemExit('[nc-cubic] Expected generated Verso TeX at main.tex')
source = tex.read_text(encoding='utf-8')
# Japanese text with inline Lean names needs more than memoir's default
# measure. Keep the double-struck C in DejaVu Sans Mono inside LeanVerb.
header = r'''\usepackage{luatexja}
\setlrmarginsandblock{31mm}{31mm}{*}
\setheadfoot{15pt}{28pt}
\checkandfixthelayout
\newunicodechar{₁}{\textsubscript{1}}
\newunicodechar{₂}{\textsubscript{2}}
\newunicodechar{⁰}{\textsuperscript{0}}
\ltjdefcharrange{200}{"2102}
\ltjsetparameter{jacharrange={-200}}
\AtBeginDocument{\emergencystretch=4em}'''
marker = r'\begin{document}'
if header not in source:
    if source.count(marker) != 1:
        raise SystemExit('[nc-cubic] Cannot locate a unique TeX document start; refusing to patch output')
    source = source.replace(marker, header + '\n' + marker, 1)
    # Inline verbatim boxes do not break at namespace or path separators.
    # Limit splitting to plain identifiers and paths, leaving Lean markup intact.
    def break_name(match):
        parts = re.split(r'(?<=[./_])(?=[a-zA-Z0-9])', match[1])
        return r'\allowbreak{}'.join(r'\LeanVerb|' + p + '|' for p in parts)
    source = re.sub(r'\\LeanVerb\|([a-zA-Z0-9_./]{18,})\|', break_name, source)
    tex.write_text(source, encoding='utf-8')
PY
exec lualatex "$@"
