# ClayMasterAssembly4D: the verification folder

Main file: `Aperanton/ClayMasterAssembly4D.lean` (Lean 4.35.0, Mathlib at the revision pinned in
`lake-manifest.json`). Library commit: `b894484a13e38d031d587ac55d06cdce4765027d`, 2026-12-12.

## 1. What the main file proves, at its exact strength

Every final theorem of the main file is an implication. Its premises are written in its statement.
The main file's own header says it in these words: "Every premise of a statement of this module is
written in that statement: the route, the four statements on the fields, the statement on the
tower. No statement of this module derives one of them for Wilson's weight."

| Theorem (line) | FROM | THEN |
|---|---|---|
| `groundedTheory_of_either_route` (310) | `GapPremise` and `FieldStatements` | a grounded 4D Yang-Mills theory of the group whose gap is `log (20/17) / l_conf` |
| `completeTheory_of_either_route` (332) | `GapPremise`, `FieldStatements` and `TowerStatement`, the group simply connected | the grounded theory, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` |
| `su2_groundedTheory_of_either_route` (437), `su2_completeTheory_of_either_route` (456) | the same premises for SU(2); the entry box is proved | the same conclusions for SU(2) |
| `unboundedCold_of_coldWindowStep` (614) | a cold base window and the cold-window step | cold boxes at unbounded couplings |
| `su2_groundedTheory_of_coldWindowRoute` (783) | `SU2ColdWindowRoute` and `FieldStatements` | the grounded theory of SU(2) with the gap |
| `clayStatements_of_one_cold_schedule_per_group` (555) | one cold two-loop schedule per group with the three layer statements at it | `ClayYangMillsUniformCarrierStatement4D` and `ClayYangMillsStatement4D` |

The premises:

* `GapPremise` (line 190): Route A or Route B. Route A (`MatchingRoute`, 129): an entry box and
  the one-sided matching of the swap defects of consecutive boxes along the orbit of the explicit
  two-loop step, with losses whose partial sums are at most the margin. Route B (`SandwichRoute`,
  158): an anchor on the last cold schedule at or above a threshold, two size conditions, and the
  sandwich by cold tilts above the threshold.
* `FieldStatements` (264): four statements on Wilson's correlators along the cold faithful
  two-loop schedules (the two sign products, the floor of the four-point cumulant, the test-free
  midpoint statement, the two-loop matching of the two-point function).
* `TowerStatement` (285): the clauses of the free-base tower class at the lattice limit.

These three premises are hypotheses of the theorems of this folder. The folder holds no
derivation of any of them for Wilson's lattice measure. The folder therefore establishes a
kernel-checked reduction: the Clay statements of the main file FROM the three premises. It does
not establish those statements with no hypothesis.

With no premise, the main file carries by name (lines 560 to 574): the entry box of SU(2)
(`su2_entry_box`), the entry box of every compact connected simple Lie group
(`everyGroup_entry_box`), the gap along the last cold couplings (`everyGroup_gap_along_lastCold`)
and the boxes of the last cold couplings at the bar (`everyGroup_lastCold_at_the_bar`).

One statement of the main file is to be read with care. `SU2ThickSheetStep` (488) asks its bound
at every coupling at or above 241/2000 and every side from `32 M0` on. On a fixed box at weak
coupling the twisted ratios fall like `beta^(-3/2)` (a count of flat configurations on paper,
not a kernel statement), so that premise cannot hold there. The implication
`su2_coarseStep_of_thickSheetStep` is valid; the form to use is `SU2ThickSheetColdStep` (724),
which asks the bound only above a window of couplings on which the smaller box is cold.

## 2. What is in the folder

* `Aperanton/`: 1,011 library modules. 823 are the main module and every library module it
  imports, down to Mathlib. 188 more are the modules cited beside the main file that it does not
  import, with their imports. `MODULES.tab.txt` lists every module with its root line in the
  library and its place.
* `Aperanton.lean`: the root file. It imports the main module, then the cited modules.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the package files of the library.
* `Probes/`: for each module that has one, the axiom probe `Axioms_<Module>.lean` and its
  record `Axioms_<Module>.out`.
* `records/`: the records of the two entries of the main module (the root builds, the probe
  runs, the three compiles of the text alone before the entries).
* `MANIFEST.sha256.txt`: every file with its SHA-256, its size and, for a library file, its git
  blob at the commit above. `SHA256SUMS`: the same digests in the form `sha256sum -c` reads.

Every file under `Aperanton/` and `Probes/` and the three package files are byte for byte the
files of the library at the commit above.

## 3. How to verify

1. Install `elan` (the Lean toolchain manager). The file `lean-toolchain` selects Lean 4.35.0.
2. In this folder: `lake exe cache get` (the compiled files of Mathlib at the pinned revision).
3. `lake build Aperanton.ClayMasterAssembly4D` compiles the main module and the 822 library
   modules it imports. `lake build` compiles all 1,011.
4. The axioms: `lake env lean Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.lean`.
   Compare the output with `Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.out`:
   28 statements; 27 depend on `propext`, `Classical.choice`, `Quot.sound` and one on `propext`
   alone. No statement depends on `sorryAx` or on an added axiom.
5. The files: `sha256sum -c SHA256SUMS`.

## 4. The records of the library's own run

* `records/build_root1264_ClayMasterAssembly4D_bolstered.verdict.txt`: the root build of the
  library at the commit above, with the main module in its present text.
* `records/bolster_1212u.out`: that entry, 2026-12-12 23:26 to 23:27 EST: build verdict OK,
  probe `asked=28 on_axioms=28 standard=28 errors=0`, commit `b894484a13`.
* `records/enter_1212t.out`: the first entry of the main module, commit `4eade36bbf`.
* `records/ClayMasterAssembly4D.try1.out`, `.withprobes.out`, `.try3.out`: the text put to the
  kernel alone before each entry (`LEAN_RC=0`).

A build of this folder from an empty `.lake` directory was not run before the folder was
written. The files are the library's, and the library's root build at the commit above is the
build of record.

## 5. Where each premise is reduced in the library, and where the reduction ends

Each line names library theorems of this folder. Each chain ends at a statement about Wilson's
integrals that no theorem of the library concludes from proved premises.

* The hinge (`ColdSequenceWithSummableTwoLoopSteps`): concluded from Route A or Route B.
* Route A, entry box: `su2_entry_box_of_decimation`, `simple_entry_box_of_oneLink`, no premise.
  Route A, matching along the orbit: a premise.
* Route B, anchor: one box under the bar at one coupling at or above the threshold
  (`AnchorOfTheSecondStatementIsAPropertyOfTheThresholdAlone4D`); for SU(2) from the coarse step
  or from the cold-window step. The cold-window step: a premise.
* Route B, sandwich: its exact form is `uvColdTiltSandwich_iff_wholeTilt_and_upperEndpoint`
  (`FirstStatementExactForm4D`): a tilt slope of one sign on the whole tilt and the upper
  endpoint `lastColdOf (2 N) <= b + D(b) + C_rem / b^2`. A premise.
* Cold boxes at unbounded couplings are equivalent, in the library, to bounds of the slope of
  the swap defect on bands with divergent reciprocal sum
  (`unboundedCold_iff_compact_ceiling_divergent_slopes`) and to one-sided rates at the last cold
  couplings (`unboundedCold_iff_oneSidedRates_at_lastCold`).
* The sign products: from the larger conditional moment product, which is the rung proxies,
  from any one of the rung moment product, the rung ranges, the rung terms. Each a premise.
* The floor of the four-point cumulant: from the conditioned planar-square box, which is the
  small-field Gaussian transfer; also from the tree value with a remainder of relative order the
  square of the coupling (`spanningCutSetCondPlanarSquareBoxHyp_of_treeLevel_remainder`). A premise.
* The test-free midpoint statement: from the finite-mode O(4) midpoint statement, from the
  small-field Wick midpoint expansion. A premise.
* The two-loop matching of the two-point function: from a lattice match to a profile and that
  profile's approach to the two-loop model. The first lattice match: a premise.
* The tower: its clauses are premises.
