# Verso Blueprint: Codex handoff

2026-12-27 / v1.0.0

The first three chapters cover Theorem 1.1(3) of the classification reference.
The Classical chapter covers the broader goals in `paper/poisson-cubic.json`,
including every theorem, lemma, proposition, corollary and example in the
paper and appendix. Keep its import and include in `Blueprint.lean`.

VersoBlueprint v4.35.0 has been added as a separate Lake package in
`blueprint/verso`. Read its README and the root AGENTS.md.

Run these steps from the repository root.

1. `bash scripts/bootstrap.sh` from the repo root if the main Lean
   dependencies are not present.
2. `python3 scripts/check_blueprint.py` to verify graph labels and edges offline.
   Use `python3 scripts/check_blueprint.py --source ../poisson-cubic` with
   the pinned checkout to verify hashes and source coverage as well.
3. `bash scripts/build_blueprint.sh` to resolve dependencies and
   render the Blueprint site.
4. Fix API/package incompatibilities revealed by actual Lean compilation.
   Do not weaken the main proof target.
5. Check the subpackage lockfile against mathlib and root lock.
   Commit the lockfile only after a successful resolution and build.
6. Update `docs/STATUS.md` with actual verification outcomes, then
   save to main and update the joint research hub as in AGENTS.md.

Use `bash scripts/check.sh --normal-form` for the 19 classification tasks
and `bash scripts/check.sh --complete` for all classical results. The latter
returns nonzero while incomplete. Build the separate manuscript with
`latexmk papers/nc-cubic-lean.tex`.

No GitHub Actions, Pages deployment or external publication is configured.
If network access denies GitHub release asset redirects, check exact hosts
rather than bypassing the policy. The existing main Lean project remains
independent of this documentation package.

Maintain a single task registry in `blueprint/tasks.json` and labeled
mathematical statements in the Verso chapters. Use stable labels and
`(lean := "Qualified.Theorem.Name")` only for declarations that exist
and faithfully support the relevant claim.
