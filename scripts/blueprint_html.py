"""Restore chapter targets omitted by the pinned multi-page Verso renderer."""

import html
import json
import re
from pathlib import Path

SITE = Path(__file__).resolve().parents[1] / "blueprint/verso/_out/site/html-multi"


def restore_chapter(page: Path, anchor: str) -> bool:
    source = page.read_text(encoding="utf-8")
    escaped = html.escape(anchor, quote=True)
    if f' id="{escaped}"' in source:
        return False
    # Use only the chapter's own title, never a navigation or preview title.
    start = re.search(r"<main>.*?<section>(?=\s*<h1>)", source, flags=re.DOTALL)
    if start is None:
        raise ValueError(f"Cannot locate chapter title in {page}")
    pos = start.end() - 1
    page.write_text(source[:pos] + f' id="{escaped}"' + source[pos:], encoding="utf-8")
    return True


def main() -> None:
    xrefs = json.loads((SITE / "xref.json").read_text(encoding="utf-8"))
    sections = xrefs["Verso.Genre.Manual.section"]["contents"]
    count = 0
    for entries in sections.values():
        for entry in entries:
            if len(entry["data"]["context"]) != 2:
                continue
            path = (SITE / entry["address"].lstrip("/") / "index.html").resolve()
            if path.parent.parent != SITE:
                raise ValueError(f"Unexpected chapter path {path}")
            count += restore_chapter(path, entry["id"])
    print(f"Restored {count} Verso chapter targets.")


if __name__ == "__main__":
    main()
