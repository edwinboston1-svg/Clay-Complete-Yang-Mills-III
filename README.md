# Clay-Complete Yang–Mills III — research and verification archive

**Current source snapshot: roots 1–3337 at III commit `98c0d29dcdbbe7d19053af2b2f86fa0e013fbd7e`. Research archive updated 31 December 2026.**

This repository contains Edwin Boston III’s Yang–Mills research, Lean source, historical verification records and the available Claude/Codex research continuations. The continuum existence and mass-gap endpoint remains open. Conditional theorems retain their stated premises, and paper calculations are distinguished from registered source and historical check records.

Start with [current progress and proof status](PROGRESS.md), the [complete module index](INDEX.md), the [open physical estimates](research/OPEN-ESTIMATES.md), and the [Claude/Codex session index](research/sessions/INDEX.md).

## Current contents

- [Aperanton/](Aperanton/) contains all 3,602 committed Lean modules from the pinned source snapshot. [Aperanton.lean](Aperanton.lean) has 3,337 registered imports.
- [New roots 2594–3337](timeline/ROOTS-2594-3337.tsv) records the 744 additions after the previous publication, with their entry commits, dates and source hashes. [Current roots](timeline/CURRENT-ROOTS.tsv) and [MODULES.tab.txt](MODULES.tab.txt) index the full snapshot.
- [Probes/](Probes/) and [historical verdicts](records/through-root-3337/) preserve committed verification artifacts. This update did not rerun Lean or the experiments.
- The 87 committed papers beside the Lean package and [42 additional DOCS papers](research/papers/DOCS/) preserve the analytical work and its open obligations.
- [Research sessions](research/sessions/INDEX.md) preserves 2,615 public research responses from 95 Codex and 96 Claude sessions. The scan covered 559 available local archive files.
- [Recovered research](research/recovered/) holds 404 earlier handoff, paper, public-conversation and computational artifacts.
- [Working-tree research](research/working-tree/) holds 12 separately labeled drafts. These files are outside the registered build aggregate.
- [SNAPSHOT.tsv](research/SNAPSHOT.tsv), [MANIFEST.sha256.txt](MANIFEST.sha256.txt) and [SHA256SUMS](SHA256SUMS) identify the current collected material and its provenance. Their scope is stated in their headers.

## Verification and interpretation

The package retains its pinned [Lean toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [Mathlib manifest](lake-manifest.json). A fresh build is still required to independently reproduce historical verification. An axiom probe records the dependencies of the statements it queried; it does not discharge hypotheses in those statements or validate an unformalized physical estimate.

The main assembly remains [ClayMasterAssembly4D.lean](Aperanton/ClayMasterAssembly4D.lean). Its conditional assembly theorems are read with all their premises. The source headers, theorem signatures and linked records determine the strength of each claim.

## Earlier publication

The [December 25 README](timeline/2026-12-25/README.md) preserves the full earlier dated record and verification instructions. Its module counts, root boundary, preprint and ZIP describe that historical snapshot. The existing preprint titled “The mass gap of four-dimensional Yang-Mills theory from the Wilson lattice” and `clay_master_assembly_4d.zip` remain the December 25 artifacts; they are not the full December 31 research archive. Download the current repository for the updated collection.

All publication work used read-only source/session retrieval and GitHub’s repository API. No live research source, build, process, FIFO, lock or shared Git index was modified.
