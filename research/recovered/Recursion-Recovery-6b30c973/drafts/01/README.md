# Independent checks for the III form note

This bundle contains a proposed additive Lean source file and three Python utilities. The mathematics is in the separate report. The changes do not edit any root, source or build record.

## Exact arithmetic

Run `python checks/binary.py` in the unpacked bundle with SymPy installed. The recorded output is in `binary.out`. The path calculation is a single Schur step from side four to two.

## Lean preparation and tests

Use an isolated, already built III checkout at 23bedc242fa9d0d4daf08215fe3c60ed16716cd3 and the repository toolchain leanprover/lean4:v4.35.0. Start from LEAN/aperanton there. Supply the absolute path to the unpacked scripts. The scripts read pinned source files, check Git blob IDs after newline normalization and write to new temporary directories. No lake build is requested.

* `python /path/to/checks/audit.py --prepare` writes full positive sources with 24 and 25 declaration probes, two single-line forgeries, and the proposed module with probes. Without --prepare it also calls lake env lean on each file in order. A probe must report no axioms or only propext, Classical.choice, Quot.sound. Inspect the logs for the reasons for rejection. Each altered conclusion makes a nonnegative absolute value bounded by a strictly negative multiple of a positive weight. An infrastructure or parsing error is not a rejection. This is an independent proposed test. It does not modify the historical obligations.
* `python /path/to/checks/chart.py --prepare` writes a separate chart module at the displayed temporary path. It reuses source proofs from roots 2724 and 2727 with the loss and tightened kernel constant of Section 7. Without --prepare the script invokes lake env lean on that source and prints both terminal axiom probes for review. The generated namespaces are Aperanton.FormLossStep4D and Aperanton.FormLossLevel4D. Its LevelBounds has a final loss argument.
* `lake env lean /path/to/FormBudget4D.lean` checks only the compact companion using the prebuilt imports.

During preparation the Python arithmetic and both --prepare modes ran. Lean and Lake were unavailable. No negative rejection, axiom report or successful elaboration is asserted.
