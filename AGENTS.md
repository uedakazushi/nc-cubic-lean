# nc-cubic-lean formalization instructions

2026-12-27 / v1.0.0

## Objective and scope

At restart consult the relevant entry of the joint research hub
(`uedakazushi/research-hub-okawa`). In this repository read
`docs/RESEARCH_PLAN.md` first, then these instructions, `docs/STATUS.md`,
`docs/RESEARCH_NOTES.md`, `blueprint/README.md` and `blueprint/tasks.json`.
If the hub is inaccessible, proceed with the repository and report that limitation.

Formalize all the classical results of `uedakazushi/poisson-cubic` A-v66
pinned by `paper/poisson-cubic.json`. Include every theorem, proposition,
lemma, corollary and example in the main paper and appendix. Track every part
of compound statements and all necessary hypotheses. Separate quantization
and noncommutative reconstruction papers are out of scope.

The first milestone is the proved block classification in Theorem 1.1(3)
of `paper/cubic_poisson_paper_20261104.pdf` (printed pp. 2–3, pin in
`paper/source.json`). Preserve the polynomial classification, geometric
representation, Jacobi lifting and descent/comparison. This milestone alone
does not include the generic ranks of the ambient and restricted bivectors
in A-v66. Use the verified line quotient lemma in BlockRank and prove both generic ranks.
Run `bash scripts/check.sh --classical-check` to test the reviewed additions.
Use `NcCubic.Paper.KeyStatement` and `NcCubic.Paper.key` for each new Key.
Keep the reviewed endpoints reachable from `NcCubic.Classical`.

## Work without repeated approval

Run `python3 scripts/next_task.py` and choose a ready mathematical task in the
current priority order in `blueprint/tasks.json`. Read its
dependencies and acceptance criterion. Search the pinned mathlib and Stacks
sources before reimplementing a result. Split independent tasks among agents
when useful, with disjoint file ownership. Prove a useful lemma, build it, audit
it, and continue to the next ready task. If blocked, work on another ready node
and leave a precise current blocker and next experiment in the research notes.
Do not repeatedly request permission for ordinary proofs, refactoring, dependency
inspection, or commits. Ask only for a material change of mathematical scope,
unavailable credentials/access, or a genuinely destructive operation.

Keep source, definitions, hypotheses, and proof status aligned. Verify the
paper against the actual definitions and arguments. If a claim is wrong, repair the statement and all
dependent claims, and record the useful counterexample or obstacle. Do not weaken
the target silently to make a proof succeed.

## Trusted mathematical code

- Keep all production declarations under `NcCubic` and import them from
  `NcCubic.lean`. Use focused imports. Avoid `import Mathlib` and `import Stacks`.
- No `sorry`, `admit`, custom `axiom`, `sorryAx`, `unsafe` proof shortcuts,
  `native_decide`, `implemented_by`, or disabled kernel checking in production.
- Unproved targets belong in clearly labelled proposition definitions or the
  blueprint. A definition of a proposition is not a proof. Do not assume the
  desired conclusion, hide it in a typeclass, or introduce an opaque oracle.
- Explicit conditional helper lemmas are useful. Their hypotheses must be
  visible. They do not close the unconditional target.
- `scripts/check.sh` builds the library, audits all declarations in the
  `NcCubic` namespace, and checks project metadata. Allow only `propext`,
  `Classical.choice` and `Quot.sound`. Symbolic experiments guide
  proofs but do not count as Lean proofs.
- Run `bash scripts/check.sh --normal-form` for the 19 classification tasks.
  Reserve `bash scripts/check.sh --complete` for the full classical scope.
  It must return nonzero while required proofs or reviews are outstanding.
  Neither a successful build nor complete source coverage is a completion test.
- Independently review the actual final Lean type against the paper. A successful
  kernel check does not establish faithfulness to the informal statement.

## Dependencies and execution

Lean and mathlib are pinned. Run `bash scripts/bootstrap.sh` once, then
`bash scripts/check.sh`. The standalone Stacks adapter is under
`integrations/stacks/`. Read its README before building it. Inspect the actual
Lean statement and source tag of each imported theorem, particularly Frontier
results. Preserve upstream notices when adapting code. Pin any new dependency
and document why it closes a concrete gap. Do not update all dependencies merely
because a newer version exists.

Respect configured proxy, TLS, credentials, and domain policy. A redirect target
may need its own domain entry. Do not try to evade a denied destination. Never
print credentials or add them to the repository. A machine-specific runtime
workaround must be documented separately from the mathematical proof.

## Collaboration, Git and handoff

- Keep the joint project credit for 大川新之介 and 植田一石 immediately after
  the README title. Keep authorship of each manuscript separate. Leave
  unconfirmed author fields blank. Preserve the repository visibility and
  access settings. Major scope changes, changes in access, authorship,
  acknowledgements, publication, submission or external distribution require
  both collaborators’ agreement. Do not infer approval or human review.
- This repository is public. Use only material cleared for public sharing.
  Keep private research, conversations, unpublished joint material and
  credentials out of public files. Do not copy confidential material to
  external services. Use separate accounts. Do not message maintainers, create
  issues, or publish a site without explicit authorization.
- Use `uedakazushi/nc-cubic-lean` main as the source of truth. Check the remote
  at the start and before saving. Commit coherent changes and push to main
  without requesting repeated approval, at milestones and approximately every
  15–30 minutes in long sessions. Preserve concurrent changes and integrate
  them by ordinary fast-forward updates. Coordinate overlapping edits or major
  restructuring. Report unresolved conflicts. Never force-push, discard work,
  rewrite history, add or trigger GitHub Actions.
- Avoid duplicate backups and ZIP files. If push is impossible, use only a
  private fallback destination approved by both collaborators. Otherwise
  report what remains unsaved and why.
- At each research milestone first update and save this repository's paper,
  notes, plan, README, STATUS, proof registry and Blueprint. Then read the
  latest joint hub instructions and README. Update the relevant entry on
  `research-hub-okawa` main with results, certainty, unresolved issues, next
  concrete step, dependencies, canonical restart path and date actually
  checked. Include corrections and significant blockers. Preserve unrelated
  and concurrent changes, omit detailed proof logs and avoid date-only edits.
- Verify and report the project and hub saves separately. If the hub cannot
  be updated, save this repository and report the missing changes and reason.
  Distinguish what was written, mathematically reviewed, computed, checked by
  Lean, audited, typeset, confirmed by collaborators, peer-reviewed and pushed.

## Research documents

Use Japanese for project explanations and LuaLaTeX for the main formalization
manuscript `papers/nc-cubic-lean.tex`. Keep the mathematical text there or in
included sections. Use the joint hub's `papers/paper-template.tex`,
`papers/README.md`, `.latexmkrc` and VS Code LaTeX Workshop settings as guides.
Run `latexmk papers/nc-cubic-lean.tex` from the root. Keep PDF and SyncTeX
together in `build/`. Keep inputs, bibliography, root directives and build and
editor settings aligned. Do not commit generated PDFs, logs, caches or old
versions. Preserve the supplied source PDF as a pinned input.

Keep current, dated, versioned documents and the minimum inputs and instructions
for reproduction. Preserve valuable mathematics, examples and obstacles.
Verify prior work against primary sources and distinguish it from contributions,
conditional arguments, unfinished proofs, conjectures and experiments. Do
not infer novelty. Apply the general principles in `docs/RESEARCH_PLAN.md`.

## Verso mathematical Blueprint

The authored Verso chapters are in `blueprint/verso/NcCubicBlueprint/Chapters/`.
This is a separate Lake package that uses VersoBlueprint v4.35.0. Do not add
Verso to the main proof package just for documentation.
Both nested workspaces use the same pinned dependency package directory,
root `.lake/packages/`, via `packagesDir = "../../.lake/packages"`. This shares
Git checkouts and compiled Mathlib/Stacks artifacts, while keeping their own
local targets and site outputs. Never revert to separate package stores.
To reuse pre-existing legacy builds, run `scripts/reuse_legacy_builds.py --apply`
only while no Lake or Lean build is running. The migration does not delete
legacy caches. Only clean them up after a successful build.
After changing a task or proof, run `python3 scripts/check_blueprint.py`
and update the corresponding labeled Verso statement. For a source audit run
`python3 scripts/check_blueprint.py --source ../poisson-cubic` with the pinned
checkout to check hashes and coverage. Keep the lockfiles pinned. When dependencies are
available, run `bash scripts/build_blueprint.sh` and check the HTML graph,
summary, links, and the LuaLaTeX-generated PDF at
`blueprint/verso/_out/site/pdf/main.pdf`. The PDF build requires LuaTeX-ja
for Japanese text. Do not silently skip PDF if the TeX toolchain is missing.
No GitHub Actions or GitHub Pages setup is authorized.

## Default build entry point

Root `lake build` is intended to run NcCubic build, global axiom audit,
Stacks adapter build/audit, Blueprint consistency check, and Verso HTML +
LuaLaTeX PDF rendering through a default Lake custom target and `scripts/full_build.sh`.
Do not remove these checks to mask a dependency or build failure.
For fast proof iterations, `lake build NcCubic` remains available. Run
`lake build` before reporting a complete project build. Check the manuscript
and the two mathematical completion criteria separately.
