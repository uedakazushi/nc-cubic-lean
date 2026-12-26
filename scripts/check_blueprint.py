#!/usr/bin/env python3
"""Check the task graph against Verso and the frozen A-v66 source inventory."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
BASE = set("P0 P1 P2 P3 P4 P5 P6a P6b L0 L1 L2 L3 L4 L5 A G0 G1 G2 T".split())
# Changing sources or splitting a claim requires an explicit inventory review.
INVENTORY_SHA256 = "e80956f4947502440ffde7bbedc0ac3cdd5b21e5a06266053db387453340ca84"
CHAPTERS = ROOT / "blueprint/verso/NcCubicBlueprint/Chapters"
NODE = re.compile(r'^:::(?:definition|lemma_|proposition|theorem)\s+"([^"]+)"([^\n]*)\n(.*?)^:::$', re.M | re.S)


def endpoints(key):
    """Names are reserved for future proofs. No placeholder axioms are generated."""
    return ("NcCubic.Paper." + key + "Statement", "NcCubic.Paper." + key[0].lower() + key[1:])


def check_source(source, manifest):
    """A-v66 has literal inputs and a primary label in each named environment."""
    for path, digest in manifest["sha256"].items():
        file = source / path
        if not file.is_file() or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or changed A-v66 input: {path}")
    pending, seen, found = [manifest["main"]], set(), {}
    while pending:
        path = pending.pop()
        if path in seen or path not in manifest["sha256"]:
            raise SystemExit(f"Unexpected or repeated TeX input: {path}")
        seen.add(path)
        tex = re.sub(r"(?m)(?<!\\)%.*", "", (source / path).read_text())
        pending.extend(str(Path(x).with_suffix(".tex")) for x in re.findall(r"\\input{([^}]+)}", tex))
        pattern = r"\\begin{(theorem|proposition|lemma|corollary|example)}(.*?)\\end{\1}"
        for kind, body in re.findall(pattern, tex, re.S):
            label = re.search(r"\\label{([^}]+)}", body)
            if not label or label[1] in found:
                raise SystemExit(f"Missing or duplicate primary label in {path}")
            found[label[1]] = (kind, path)
    if seen != {p for p in manifest["sha256"] if p.endswith(".tex")}:
        raise SystemExit("TeX inputs differ from the pinned inventory")
    if found != {k: (v["kind"], v["file"]) for k, v in manifest["claims"].items()}:
        raise SystemExit("Source environments differ from the pinned inventory")
    print(f"Verified {len(manifest['sha256'])} inputs and {len(found)} A-v66 environments.")


def check(tasks, source=None):
    raw = (ROOT / "paper/poisson-cubic.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != INVENTORY_SHA256:
        raise SystemExit("Source inventory changed. Review the paper, coverage and task splits.")
    manifest = json.loads(raw)
    if source is not None:
        check_source(source, manifest)
    bound = {i: None for i in manifest["auxiliaries"]}
    for label, claim in manifest["claims"].items():
        if not claim["tasks"]:
            raise SystemExit(f"Missing proof obligation for {label}")
        for key in claim["tasks"]:
            if key in bound or key in BASE:
                raise SystemExit(f"Repeated proof obligation: {key}")
            bound[key] = label
    if set(tasks) != BASE | set(bound):
        raise SystemExit(f"Task inventory mismatch: {sorted(set(tasks) ^ (BASE | set(bound)))}")
    book = (CHAPTERS.parent / "Blueprint.lean").read_text()
    nodes = {}
    for chapter in sorted(CHAPTERS.glob("*.lean")):
        module = "NcCubicBlueprint.Chapters." + chapter.stem
        if f"import {module}" not in book.splitlines() or "{include 0 " + module + "}" not in book:
            raise SystemExit(f"Unlinked Verso chapter: {module}")
        text = chapter.read_text()
        for key, opts, body in NODE.findall(text):
            if key in nodes:
                raise SystemExit(f"Duplicate Blueprint node {key}")
            uses = re.search(r'\(uses\s*:=\s*"([^"]+)"\)', opts)
            nodes[key] = [] if uses is None else [x.strip() for x in uses[1].split(",")]
            if key not in bound:
                continue
            task = tasks[key]
            if task["source_label"] != bound[key] or (bound[key] and ('`' + bound[key] + '`') not in body):
                raise SystemExit(f"Source label mismatch for {key}")
            if not task["acceptance"] or task["acceptance"] not in body:
                raise SystemExit(f"Acceptance mismatch for {key}")
            _, proof = endpoints(key)
            proved = task["status"] == "proved"
            if proved and (task.get("review") != "passed" or proof not in task["declarations"]):
                raise SystemExit(f"Missing semantic review or named theorem for {key}")
            if not proved and task.get("review") == "passed":
                raise SystemExit(f"Unproved task marked as reviewed: {key}")
            lean = re.findall(r'\(lean\s*:=\s*"([^"]+)"\)', opts)
            if lean != ([proof] if proved else []) or (f':::proof "{key}"' in text) != proved:
                raise SystemExit(f"Verso proof status mismatch for {key}")
    if set(tasks) != set(nodes):
        raise SystemExit(f"Verso/task mismatch: {sorted(set(tasks) ^ set(nodes))}")
    for key, deps in nodes.items():
        t = tasks[key]
        if t.get("required") is not True or sorted(deps) != sorted(t["depends_on"]):
            raise SystemExit(f"Required task or dependency mismatch: {key}")
    done = sum(all(tasks[i]["status"] == "proved" for i in c["tasks"])
               for c in manifest["claims"].values())
    print(f"Verso and {len(tasks)} tasks agree. A-v66 claims marked proved: {done}/{len(manifest['claims'])}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local checkout of pinned poisson-cubic")
    items = json.loads((ROOT / "blueprint/tasks.json").read_text())["tasks"]
    tasks = {t["id"]: t for t in items}
    if len(tasks) != len(items):
        raise SystemExit("Duplicate task ID")
    check(tasks, parser.parse_args().source)
