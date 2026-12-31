# ClayMasterAssembly4D: the verification folder

## Dated record of priority

Each row is a statement that the Lean kernel has checked in the library. It gives the time at
which the statement entered the library (the author time of the commit that entered it, at the
offset −05:00 from UTC), the root of its module in the library's root file, the first commit of
this repository that holds it, and its checks. The probe is `#print axioms` on every statement
of the module: each lies within `propext`, `Classical.choice` and `Quot.sound`. The forged claim
is a changed statement staked on the same proof, which the kernel must refuse. "No hypothesis"
means that the statement takes no assumption on Wilson's law. Where hypotheses are named, the
statement is proved from them, and this folder does not prove them. `timeline/ROOTS.tsv` holds
the commit and the time of every root.

| Entered the library | Root | Statement | First commit here | Checks |
|---|---|---|---|---|
| 2026-11-15 17:37:04 | module `SimpleLieMatrixReduction4D`; in the main module, root 1264, as `brick5_gap_along_lastCold` since 2026-12-13 02:19:37 | **The mass gap of the lattice theory along the last cold couplings.** `general_slice_gap_along_lastCold`: for every compact connected simple Lie group, every base side `M ≠ 0` and every spacing `a > 0`, the Osterwalder–Schrader datum of the time-slice fields along the last cold couplings has the mass gap `(13/80)/(M a)`. No hypothesis. | `021377b`, 2026-12-13 00:04:51 | probe of the main module: `brick5_gap_along_lastCold` within the three axioms |
| 2026-11-16 15:34:42 | module `UnboundedColdDichotomy4D`; in the main module, root 1264, as `brick6_limit_of_lastCold` since 2026-12-13 02:19:37 | **The limit of the last cold couplings.** `lastColdOf_tendsto_dichotomy`: for every compact connected simple Lie group, the last cold couplings of the boxes tend to `+∞`, or they tend to a coupling `βc > 0` at and above which every box of every positive side is hot. No hypothesis. | `021377b`, 2026-12-13 00:04:51 | probe of the main module: `brick6_limit_of_lastCold` within the three axioms |
| 2026-12-12 23:12:07 | 1264 | **The complete theory from three premises.** `completeTheory_of_either_route`: for a simply connected compact connected simple Lie group with a faithful carrier, `GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` are inhabited, from the premise on the gap (`GapPremise`), the four statements on the fields (`FieldStatements`) and the statement on the tower (`TowerStatement`). The three are hypotheses. | `021377b`, 2026-12-13 00:04:51 | probe 58 of 58 |
| 2026-12-20 00:05:13 | 1594 | **The complete theory from one cold schedule.** `complete_of_cold_schedule_and_spanning_cut_set`: for every compact connected simple Lie group with a faithful carrier, the same three structures from one cold schedule (`ColdSchedule`), the statement on the spanning cut set (`CoverSpanningCutSetLayer2AHyp`) and the tower statement (`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`). The three are hypotheses. | `4065f47`, 2026-12-21 23:45:15 | probe 3 of 3; forged claim refused |
| 2026-12-23 17:52:56 | 2354 | **The two-point function of SU(2) at the scale of the lattice.** `su2_cube_pair_law`: for every `ε > 0` and all large `t`: for cells `t` to `8 t − 1` apart, on a torus of even side at least `16 t³⁶`, at a coupling `β ≥ t³⁰⁰`, the eighth power of the distance times `β²` times the covariance of two cube fields is within `ε` of `1/(16 π⁴)`. No hypothesis. | `f8ceb36`, 2026-12-23 18:07:05 | probe 5 of 5; forged claim refused |
| 2026-12-23 22:28:08 | 2391 | **The two-point clause of SU(2) from the carry.** `su2_two_point_clause_of_carry`: along couplings with the relation of one loop, the two-point clause of `CoverSpanningCutSetLayer2AHyp`, with its weight `r⁸ log²(1/r)`, from the carry of the two-point function between the rungs (`TwoPointCarry`). The carry is a hypothesis. | `07bed88`, 2026-12-24 01:28:01 | probe 38 of 38; forged claim refused |
| 2026-12-23 23:13:06 | 2404 | **The first rung of SU(2).** `su2_first_rung_from_tenth`: the coupling of the two-loop step from `1/10` is a cold coupling, and for all large sides `M` the comparison of the boxes at `1/10` is at most `1/700` and that at the step, on the side `2 M`, exceeds it by at most `1/700`. No hypothesis. | `07bed88`, 2026-12-24 01:28:01 | probe 23 of 23; forged claim refused |
| 2026-12-24 03:37:50 | 2439 | **The carry of SU(2) within the reach of its law.** `su2_carry_over_rungs_within_reach`: for every fixed number `k` of rungs, along couplings whose ratio `k` rungs apart tends to one, at pairs of distant cells within the reach of the law at the levels `j` and `j + k`, the two-point function at the level `j + k` is within `ε` times its size at the level `j` of its value there. No hypothesis on Wilson's law. | `4f46767`, 2026-12-24 03:47:42 | probe 18 of 18; forged claim refused |
| 2026-12-24 03:58:48 and 04:37:00 | 2443, 2454 | **Cold boxes beyond every bound from chains of the hierarchy.** `unboundedCold_of_coldChains`, `unboundedCold_of_coldFactorChains`: `UnboundedCold` of the comparison of the boxes from cold chains at couplings beyond every bound (`ColdChainAt`, `ColdFactorChainAt`). The chains, with their bound of the curvature or of the shift along the move, are hypotheses. | `84df38e`, 2026-12-24 05:05:23 | probes 22 of 22 and 9 of 9; forged claims refused |
| 2026-12-24 04:01:10 | 2444 | **The three theories of SU(2) from cold chains.** `su2_complete_of_coldChains_sandwich_excess_variance_and_two_carries`: the three structures for SU(2) from cold chains of the hierarchy at couplings beyond every bound, the sandwich above a threshold, the bundle of the second premise in the form of root 2432 and the tower statement. All four are hypotheses. | `84df38e`, 2026-12-24 05:05:23 | probe 4 of 4; forged claim refused |
| 2026-12-24 04:21:48 | 2452 | **The second premise of SU(2) from the split of the variance.** `su2_complete_of_cold_schedule_split_carry_and_stress_limits`: the three structures for SU(2) from one cold schedule, the bundle `CoverSplitVarianceCarryAndStressLimitsLayer2AHyp` and the tower statement. The three are hypotheses. | `84df38e`, 2026-12-24 05:05:23 | probe 7 of 7; forged claim refused |
| 2026-12-24 04:26:22 and 05:51:43 | 2453, 2461 | **The end of the hierarchy.** For every compact group and every continuous weight: `abs_levelDefect_succ_le`: after a level of square mean `E < 1`, the comparison of the boxes of the side `L` at the next level is at most `192 (−log(1 − E²)) L⁴` in size; `abs_levelDefect_add_succ_le`: from a level with `E ≤ 1/8`, it is at most `6 L⁴ (1/25)^j` at the level `k + j + 1`. No hypothesis on the law. | `84df38e`, 2026-12-24 05:05:23, and `396a721`, 06:55:30 | probes 17 of 17 and 7 of 7; forged claims refused |
| 2026-12-24 05:45:41 | 2459 | **The doubling law with the bar one tenth.** `swapDefect4D_double_le_ten_sq`, `unboundedCold_iff_tenth`: for every compact group, every continuous unitary representation, every coupling and every side, a box whose comparison is at most `1/10` has, doubled in every direction, a comparison at most ten times its square; boxes at the bar `1/80` at couplings beyond every bound exist exactly if boxes at the bar `1/10` do. No hypothesis. | `396a721`, 2026-12-24 06:55:30 | probe 132 of 132; forged claim refused |
| 2026-12-24 05:47:48, 05:56:26 and 06:03:29 | 2460, 2462, 2464 | **The carry of SU(2) from one step of its two-point function.** `su2_twoPointCarry_of_steps_beyond_reach_twoLoop`: `TwoPointCarry` from the step over one rung asked at the rungs beyond the reach of the law alone (`TwoPointStepsBeyondReach`). `su2_twoPoint_tendsto_of_steps_beyond_reach`: under the steps the two-point function has a limit over all the rungs. `su2_twoPointCarry_of_scaling_violation_steps_beyond_reach_twoLoop`: the carry from one inequality with two constants. The step is a hypothesis. | `396a721`, 2026-12-24 06:55:30 | probes 16 of 16, 8 of 8 and 2 of 2; forged claims refused |
| 2026-12-24 06:41:34 | 2471 | **The limits of the reflected pairings of SU(2).** `su2_rungPairing_tendsto_of_steps_beyond_reach`: under the steps, the reflected pairing of the smeared cube fields of two symbols of small support at positive times has a limit along the rungs; `StressThreePointLimits` then follows from `StressTwoLimitsAtSmallSupports`. The steps and the two limits of the stress field are hypotheses. | `396a721`, 2026-12-24 06:55:30 | probe 19 of 19; forged claim refused |
| 2026-12-24 05:59:54 and 06:44:50 | 2463, 2472 | **The end theorems of SU(2) with the steps.** `su2_complete_of_cold_schedule_split_steps_and_stress_limits`, `su2_complete_of_cold_schedule_split_steps_and_two_stress_limits`: the three structures for SU(2) from one cold schedule, a bundle of the second premise with the steps as its member on the two-point function, and the tower statement. The three are hypotheses. | `396a721`, 2026-12-24 06:55:30 | probes 6 of 6 and 3 of 3; forged claims refused |
| 2026-12-24 09:02:54 | 2485 | **The second mirror, and the endless world of one cold box.** `second_mirror`: for every compact group, every continuous unitary representation, every `β ≥ 0` and all sides, in the box crossed through time and length the mean of `F(θU) · F(U)` is not negative for every continuous `F` that looks only at the side where the time is ahead of the length. `endless_world`, `no_direction_is_time`, `endless_second_mirror`: with `β ≥ 0` and one box whose comparison is at most `1/10`, the means of a bounded continuous function of the links of a cube have a limit along the boxes doubled again and again, the same along the crossed boxes and after every exchange of the four directions, and in the limit the second mirror holds with nothing taken off. No hypothesis beyond the one box. | `8e9c23b`, 2026-12-25 10:10:16 | probe 229 of 229; forged claim refused |
| 2026-12-24 15:41:47 and 2026-12-25 09:03:52 | 2538, 2581 | **Rotation invariance at two points from two mirrors.** `o4_invariant_of_two_mirrors`: a real function of one separation of the four-dimensional space that is continuous away from the origin, unchanged by the permutations and the changes of sign of the axes, positive in the mirror of the time and in the mirror that exchanges the time and the first length, and at most `C (1 + ‖v‖⁻⁸)`, is unchanged by every element of `O(4)`; no hypothesis on Wilson's law. `two_point_clause_of_annulus_orders_and_coarse_law`: along a cold schedule with `m ≤ K m`, from the moment bounds of the annulus and the law of the two-point functions near the axis, every limit of the two-point functions of the rungs along a subsequence is unchanged by `O(4)`. The cold schedule and the two clauses are hypotheses. | `8e9c23b`, 2026-12-25 10:10:16 | probes 94 of 94 and 27 of 27; forged claims refused |
| 2026-12-24 16:13:33 | 2542 | **The law of the difference of two curvature components of SU(2) at the scale of the lattice.** `su2_curvDiff_pair_law`, `su2_curvDiff_pair_cone`: for Wilson's weight of SU(2) with the character of the fundamental representation on a cubic torus of the even side `M = 2m`, `m ≥ 2`: for every `ε > 0` there is `T₀` such that for `t ≥ T₀`, `16 t³⁶ ≤ M`, `t³⁰⁰ ≤ β`, every site and every displacement whose largest coordinate in size is at least `t` and at most `8t − 1`, the fourth power of the sum of the squares of the coordinates of the displacement, times `β²` times the covariance of the differences `ivfsWeylCurvDiff` of the curvature components `(0 1 2 3)` and `(0 2 3 1)` at the site and at the displaced site, is within `ε` of `diffLimit` of the displacement; and with a `T₀` of its own, in the cone where `15` times that sum of squares is at most `16` times the square of the coordinate of time, it is at most `−48/π⁴`. No hypothesis. | `8e9c23b`, 2026-12-25 10:10:16 | probe 32 of 32; forged claim refused |
| 2026-12-25 08:23:48 | 2580 | **No pair of positive multipliers makes the second order of the stress row turn as a tensor.** `rowSecondOrder_turn_entry_iff`, `exists_turn_rowSecondOrder_ne_of_pos`, `rowSecondOrder_neg_turns`: for a real multiplier on the diagonal, a real multiplier off it and every real function of a matrix added on the diagonal, the entry `(1, 2)` of the row `rowSecondOrder` at the turned potential `turn34 * pot13 * turn34ᵀ` equals that of the turned row if and only if the multiplier off the diagonal is minus the one on it; for two positive multipliers there are an orthogonal matrix and a potential at which the row at the turned potential is not the turned row; with the two multipliers opposite and the added function unchanged by the turns, the row at the turned potential is the turned row for every orthogonal matrix and every potential. No hypothesis. | `8e9c23b`, 2026-12-25 10:10:16 | probe 17 of 17; forged claim refused |
| 2026-12-25 09:32:42 | 2584 | **The end theorem with the product bound from three points on.** `complete_of_cold_schedule_and_productBound_from_three`: for a simply connected group with a faithful defining representation, the three structures from one cold schedule with `m ≤ K m`, the bundle `CoverProductBoundFromThreeLayer2AHyp` and the tower statement `FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp`. The three are hypotheses. | `8e9c23b`, 2026-12-25 10:10:16 | probe 12 of 12; forged claim refused |

**What the end theorem of SU(2) takes.** `su2_complete_of_cold_schedule_split_steps_and_two_stress_limits`
(root 2472) concludes that `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
`ClayCompleteFaithfulYangMills4D` are inhabited for SU(2), from three hypotheses: one cold
schedule of the carrier of SU(2) (`ColdSchedule`); the bundle
`CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp` (two bounds of the split of the excess
variance, a bound of the interior oscillation, the midpoint clause, the steps of the two-point
function beyond the reach of its law, `TwoPointStepsBeyondReach`, and two limits of the stress
field with one inequality, `StressTwoLimitsAtSmallSupports`); and the tower statement
`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`. Roots 2433, 2452 and 2463 hold the same
conclusion from other forms of the second hypothesis (`CoverTwoAndFourPointCarryLayer2AHyp`,
`CoverSplitVarianceCarryAndStressLimitsLayer2AHyp`,
`CoverSplitVarianceStepsAndStressLimitsLayer2AHyp`), and root 2444 from cold chains of the
hierarchy and the sandwich in the place of the cold schedule. No statement of this folder
concludes these hypotheses. The record is of what is proved, by date.

Main file: `Aperanton/ClayMasterAssembly4D.lean` (Lean 4.35.0, Mathlib at the revision pinned in
`lake-manifest.json`). Library commit: `23f87e388628df8688e743a762ccf5f2503b5f40`, 2026-12-25.
The main file is the library's file as of commit `8fe940b75e1997b5697f10452d5dea5f543e1365`.

The [index](INDEX.md) links all 2,502 Lean modules. Its first table lists the 1502 files
beyond the first 1,000 shown on GitHub.

The [sparse Wilson comparison](Aperanton/SparseWilson4D.lean) accompanies Sections 6.2
and 6.4 of the preprint. The [axiom report](Probes/SparseWilson4D/Axioms_SparseWilson4D.out)
covers its 35 theorems and lemmas. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

The main file is one module: 45 theorems, 13 definitions and 13 aliases, in 19 pieces. Its header
lists the pieces in order. The comment above each statement says what the statement is proved
from, and the statement itself, with every hypothesis it takes, is what `#check` prints (step 5
below).

## 1. What is in the folder

* `Aperanton/`: 2,502 library modules. 914 are the main module and every library module it
  imports, down to Mathlib. 1588 more are the modules cited beside the main file that it does not
  import, with their imports; among them are the roots entered after the main file (section 4)
  and every module of the library that the preprint names.
  `MODULES.tab.txt` lists every module with its root line in the library and its place.
* `Aperanton.lean`: the root file. It imports the main module, then the cited modules.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the package files of the library.
* `Probes/`: for each module that has one, the axiom probe `Axioms_<Module>.lean` and its
  record `Axioms_<Module>.out` (3,318 files).
* `records/`: the records of the five entries of the main module (the root builds, the probe
  runs, the compiles of the text alone before the entries).
* `timeline/`: the dated records of the two folders of the library at the commit above. For each
  root, the commit that entered it and the time of that commit; for each file, the commit that
  created it, the time of that commit, and the SHA-256 of its content (`timeline/README.md`).
* `The mass gap of four-dimensional Yang-Mills theory from the Wilson lattice - Edwin Boston III - 2026-12-12.md`:
  the preprint, as its text stood on 2026-12-25. Each statement it marks **Proven** names the
  Lean declarations that state it.
* `MANIFEST.sha256.txt`: every file with its SHA-256, its size and, for a library file, its git
  blob at the library commit above. `SHA256SUMS`: the same digests in the form `sha256sum -c`
  reads.

Every file under `Aperanton/` and `Probes/` and the three package files are byte for byte the
files of the library at the commit above. The module list follows both `import` and
`public import` declarations. The main assembly file is unchanged.

## 2. How to verify

1. Install `elan` (the Lean toolchain manager). The file `lean-toolchain` selects Lean 4.35.0.
2. In this folder: `lake exe cache get` (the compiled files of Mathlib at the pinned revision).
3. `lake build Aperanton.ClayMasterAssembly4D` compiles the main module and the 913 library
   modules it imports. `lake build` compiles all 2,502.
4. The axioms: `lake env lean Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.lean`.
   Compare the output with `Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.out`:
   58 statements; 57 depend on `propext`, `Classical.choice`, `Quot.sound` and one
   (`le_walkSide`) on `propext` alone. No statement depends on `sorryAx` or on an added axiom.
5. A statement with all of its hypotheses: in a file that begins
   `import Aperanton.ClayMasterAssembly4D`, the line
   `#check @Aperanton.ClayMasterAssembly4D.completeTheory_of_either_route`
   prints it. The same for any other name of the main file.
6. The files: `sha256sum -c SHA256SUMS`.

For the sparse comparison run `lake build Aperanton.SparseWilson4D` followed by
`lake env lean Probes/SparseWilson4D/Axioms_SparseWilson4D.lean`. The recorded output
includes the exit code on the last line.

* `orbit_cost` proves absolute summability of the change in the integrated signed tilt
  increment when configurations with too many rough plaquettes in a ball are excluded.
* `wall_iff_sparseStarts` gives the finite-path cost criterion for the Wilson cold route.
  The same bound must hold for every horizon.
* `orbit_obstruction` shows that any sufficiently late failed step on the exact orbit
  forces the two rescaled conditional responses to exceed `1/1920` and `1/960` at one
  intermediate coupling.

## 3. The records of the library's own run

* `records/build_root1264_ClayMasterAssembly4D_bolstered.verdict.txt`: the root build of the
  library with the main module in its present text (2026-12-13 03:08 to 03:09 EST): the module
  built, the build completed, no warning that names the module, the probe of 58 statements.
* `records/bolster_1213y.log`: that entry (Piece 19), commit `8fe940b75e`.
* `records/bolster_1213x.log`: the entry before it (six comments written again; no line outside
  a comment changed), commit `458f03fc3c`.
* `records/bolster_1213w.log`: the entry of Pieces 14 to 18, commit `197cb6de46`.
* `records/bolster_1212u.out`: the entry of Piece 13, commit `b894484a13`.
* `records/enter_1212t.out`: the first entry of the main module (Pieces 1 to 12), commit
  `4eade36bbf`.
* `records/ClayMasterAssembly4D.*.out`: the text put to the kernel alone before each entry, with
  one `#print axioms` line for each statement in the later ones (`LEAN_RC=0`).

A build of this folder from an empty `.lake` directory was not run before the folder was
written. The files are the library's, and every import of a file of the folder is a file of the
folder or of a pinned dependency (Mathlib, Batteries). The library's own records are the build of
record. At the commit above the record of the last entry (`timeline/build_set1224fz.verdict.txt`)
reads: the module of root 2593 built with no error line, and the root file of the commit, 2,593
lines, elaborated as a file of imports with no error line.

## 4. The roots entered after the main file

The library's root file has 2,593 lines at the commit above; the main file is root 1264. The 1329
modules of the roots 1265 to 2593 are in this folder with their imports. 1098 of them have their
probe in `Probes/`; 231 have none at the commit above. Each probe record
`Probes/<Module>/Axioms_<Module>.out` lists the axioms of every statement of its module; for the
roots 1338 to 2593, 1025 modules have a probe record (24,560 statements), and every statement of
these records depends on `propext`, `Classical.choice` and `Quot.sound` only.

The 231 modules with no probe record are those of the roots 2131 to 2180, 2182 to 2186, 2190 to
2191, 2193 to 2206, 2208, 2211, 2213 to 2216, 2218, 2221, 2223, 2225 to 2226, 2228, 2230 to 2231,
2234 to 2236, 2239 to 2240, 2244 to 2245, 2247, 2249, 2251, 2253 to 2256, 2258, 2260, 2262 to
2264, 2267 to 2268, 2270, 2273, 2275 to 2277, 2279, 2281, 2284, 2286, 2289 to 2290, 2294, 2296,
2300 to 2301, 2306, 2310, 2315, 2320 to 2321, 2326, 2331, 2337, 2345, 2349, 2357 to 2358, 2360,
2363, 2367 to 2368, 2371 to 2372, 2374 to 2375, 2377, 2380 to 2381, 2386 to 2387, 2389, 2392, 2401
to 2403, 2406 to 2407, 2409 to 2415, 2417, 2419, 2423 to 2424, 2429, 2431, 2437 to 2438, 2445,
2449 to 2450, 2466, 2469, 2474, 2477, 2482, 2484, 2486 to 2487, 2493 to 2494, 2499 to 2501, 2503
to 2504, 2507, 2512 to 2517, 2521 to 2524, 2527, 2531, 2537, 2539, 2543, 2545, 2547, 2550, 2553 to
2557, 2560 to 2564, 2566 to 2576, 2588 to 2592. Each of them entered the library after
`lake build` of the module ended with no error line and the root file, with the line of the
module, elaborated as a file of imports with no error line: its record of entry in the library, a
file `build_set<tag>.verdict.txt`, names the module and reads so. The run of `#print axioms` on
the statements of these modules is owed.

The roots entered on 2026-12-15:

* 1338 `CurrentStateToMillennium4D`: four criteria for cold boxes at unbounded couplings, the
  step of one scale above a threshold (`UVTwoLoopDyadicStep4D`), five routes to the cold
  sequences, the statement `millennium_master_assembly_4D` from one route and the four
  statements on the fields, and nine statements of the library in one structure
  (`currentAperantonState4D`).
* 1339: the variance of the action and the zeros of the box totals.
* 1340 `HardPartsProved4D`, 1341 `RemainingPillarsProved4D`: shells and the one-loop shift,
  the explicit form of a sequence with summable two-loop steps, a determinant bound relative
  to the matrix, sums over pieces that exclude one another, pairs of paths, the traces of the
  powers of a symmetric matrix, a twist through a plane, a bound of the gap from a surviving
  correlation.
* 1342 to 1345: the Hessian of a block near the flat field, the commutators of a frame of a
  Lie subalgebra, the second order of the deficit carried to an integral, the third order of
  the deficit of a square.
* 1346 `WeitzenbockSplitAndHaarJacobian4D`: on every periodic box, for every field of unitary
  matrices on the links, the curl form plus the gauge-fixing form is the Bochner form plus the
  Weitzenböck form; the frames of so(3) and u(1); the commutators of an element with a frame.
* 1347 `BalabanBlockPropagatorCoercivity4D`, 1348
  `BalabanShermanMorrisonAndTomboulisDecimation4D`: the flat form with a block average on
  blocks of sixteen sites between `min 2 γ` and `16 + γ` times the square norm, at every
  size of the box; the inverse of a diagonal matrix plus a rank-one matrix in closed form; the
  lattice symbol against `|k|²`.
* 1349 to 1355 (`Aperanton.WilsonStepControl`): one blocking step of the stapled weight to
  second order with a cubic bound, and the comparison along a ladder as a sum of signed moment
  sums (`uv_iff_moments`: `UVTwoLoopDyadicStep4D` as an equivalence).
* 1356 to 1361 (`Aperanton.SignedWilson`): the comparison `D` of a faithful carrier at the
  two-loop coupling `T y`, with `c` its one-loop slope. `half_drop`: `D(y, 2N) ≤ D(y, N) / 2`
  for `D(y, N) ≤ 1/80`. `increment_abs`: `|D(z, m) - D(y, m)| ≤ ((z - y)/y) (2m)⁴ P(d, y)` for
  `0 < y ≤ z`. `uniform_window`, `signed_window`: for `y ≥ 4c` and
  `n⁴ ≤ y / (81920 c P(d, y))`, `|D(T y, 2n) - D(y, 2n)| ≤ 1/160`, and from `D(y, n) ≤ 1/80`
  the signed mean at rung zero, `D(T y, 2n) - D(y, n)`, is at most `1/80 - D(y, n)`.
  `uniform_matching`: for `y ≥ 4c` and `D(y, n) ≤ 1/80` the signed mean is at most
  `areaCost F n - D(y, n) / 2`. `failure_contact`: for `D(y, N) ≤ 1/80`, `0 < h`, `2h < y` and
  `D(y + h, 2N) > 1/80` there is `x = y + h t` with `-2 < t < 1`, `D(x, 2N) < 1/80`,
  `h D'(x, 2N) = (2t + 5)/960` and `h² D''(x, 2N) ≥ 1/480`.

The roots entered after those, to 2026-12-16 (1362 to 1394). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. The roots
1389 to 1394 are on the integral over one block of the lattice:

* 1389 `UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D`: the smooth background of the
  unit coarse field is the unit field, and the block Hessian at the unit field is bounded below
  by `min (β / 46208) (a / 32) + c_R / 12` times the square norm.
* 1390 `CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D`: the block Hessian
  is bounded below by `min (β / 2691840) (a / 192) + c_R / 12` times the square norm at every
  background whose links inside the blocks are within `δ` of one, `52 δ ≤ 1`, with no
  condition on the links that leave a block; the same at the smooth background of a coarse
  field with small Wilson deficit. A field on the non-tree links with plaquettes within `ε` of
  one and stapled deficits at most `a τ²` is within `20 τ + 3 ε + (27/2) s` of the smooth
  background; outside the chart set the integrand of the block integral is at most
  `exp (2 a d |L_c|) · exp (−min (β ε² / 2) (a τ²))`. The chart set around the smooth
  background lies between two chart sets around the block background, and its complement
  under the block integrand lies inside the tail `stepStapledNonChartTail`.
* 1391 `BlockIntegralRankMTailAndLinearTransport4D`: the Gaussian integral over a product of
  balls with the tail factor `|I| (1 − θ)^(−m/2) exp (−(θ c / 2) r²)`, the determinant-ratio
  sandwich with that tail, and the two-sided bound of the forms of the block Hessian at a
  background with every link within `ε` of one.
* 1392 `VolumeFreeComparisonPerturbationAndBulkCancellation4D`: a common number in the
  logarithms of the totals of the two boxes cancels from the comparison, with the bounds
  `768 M / a⁴` and `768 ε / a⁴`; a two-phase pair in which a cold box is not cold after a shift
  of the setting of order `N⁻⁴`.
* 1393 `TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D`: at a background
  with every link within `ε` of one, `2 n log (1 − η₀) ≤ log det H_U − log det H_1 ≤
  2 n log (1 + η₀)` and `|tr (Y^(j+1))| ≤ n (3 η₀)^(j+1)`,
  `η₀ = sqrt ((384 β + 320000 a) ε² / c₁)`.
* 1394 `CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D`: the saddle pullback and the
  determinant-ratio sandwich under a bound `η_g` of the covariant differences of the coarse
  curvature; the determinant ratio of the smooth background against the block background at
  every coarse field with small shifts; `det H_{g·U} = det H_U` for every gauge transformation
  `g`; and, for the weight `W` of the step at the Wilson fine weight,
  `|log (W(V) / W(1)) − (−β S_W − (1/2) (log det H_V − log det H_1))| ≤ E_g + E_1 −
  log (1 − δ_tail) + C / I_block(V) + C / I_block(1)`.

Root 1319 (`covSmoothQuarter_stapledPath_reduction_of_gradBound`,
`covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound`) and root 1321
(`curvedQuadHessMat_quadForm_exists`, `posDef_logDet_and_trace_bounds_of_form_sandwich`) carry
statements added on 2026-12-15 and 2026-12-16. Root 1377
(`AffineNodeDeletionAndRankFourBuildingHecke`) carries 22 declarations added on 2026-12-17: the
values of the third and the fourth coloured operators at five parameters (`heckeThree`,
`heckeFour`), of norm at most `10 q³` and `5 q²` at parameters of modulus one
(`norm_heckeThree_le`, `norm_heckeFour_le`), and the parameters `s², 1, s⁻², s, s⁻¹` of the
trivial representation of the Levi of type `(3, 2)` at `q = s²` (`leviParam`): for `s > 0`,
`s ≠ 1` its two values are above those two bounds and below the degrees `lines5 q`, `planes5 q`
of the constant function (`levi_between`).

The roots entered after those, to 2026-12-18 (1395 to 1491). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. The roots
1483, 1485 and 1488 to 1491 are on one step of the comparison between two scales. For a
continuous reading `s` of a square, `S(U)` is the sum of `s` over the squares of a box, and the
weight of the box at the setting `β` is `exp (β S(U))`. The half box of the side `N` has `N`
sites on one axis and `2N` on the other three, the full box has `2N` on every axis, and for
`β ≥ 0` the comparison `A(β; N)` is twice the logarithm of the total of the half box less the
logarithm of the total of the full box (`swapDefect4D`). `B` is the path block map, which reads
a configuration of a box of the doubled sides on the box itself (`pathBlockConf`);
`δ(j) = (68/700)^(2^j) / 68` (`deepBar`) and `θ(x) = (exp x − 1) log (1 / (1 − exp (−x)))`
(`relRate`).

* 1483 `StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D`: for every
  continuous `F`, `∫ F(B(U)) dU = ∫ F(V) dV` (`integral_comp_pathBlockConf`), so the weight
  `exp (b S(B(U)))` on the fine box has the total of the coarse box at `b`
  (`integral_coarseRead`). Let `D(t)` be the comparison of the weights
  `exp (t β S(U) + (1 − t) b S(B(U)))` on the two fine boxes of the side `2N` (`readDefect`).
  Then `D(0) = A(b; N)` for `b ≥ 0`, `D(1) = A(β; 2N)` for `β ≥ 0`, and `D′(t)` is twice the
  mean of `E(U) = β S(U) − b S(B(U))` on the tilted half box less its mean on the tilted full
  box (`readDefect_zero`, `readDefect_one`, `hasDerivAt_readDefect`). For `b ≥ 0`, `β ≥ 0`,
  `0 < w < 1` with `A(b; N) ≤ w`, and `r < r′`, `r′ ≥ 0`, with `w ^ exp (−r′) ≤ 1/46`: if
  `D′(t) ≤ r θ(D(t))` at every `t` of `[0, 1)` with `D(t) > 0` and `1 − exp (−D(t)) ≤ 1/46`,
  then `A(β; 2N) ≤ 1/45` (`swapDefect4D_le_of_readShift`).
* 1485 `StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D`: `ReadShiftStep` at a depth `j`
  is the statement that some `r ≥ 0` with `exp r < 2^j + 1` has `D′(t) ≤ r θ(D(t))` at those
  `t`. For `b ≥ 0`, `β ≥ 0`, with it `A(b; N) ≤ δ(j + 1)` gives `A(β; 2N) ≤ 1/45`
  (`swapDefect4D_le_of_readShiftStep`). Along a schedule: let the group be compact, connected
  and simple, `s` the reading of its carrier, of dimension `d`, `M ≥ 1` and `a_UV > 0`. Let
  `J(k)` be any depths, `S(0) = 13728`, `S(k + 1) = 2048 · 2^(J(k)) · S(k)` (`stageSide`),
  `K_k = 2^(J(k)) · 32 · S(k)`, and let the settings `b(k) ≥ 0` have `b(0) ≤ 1/(24 d)` and
  pass every bound. If at every stage `k`, whenever `A(b(k); K_k) ≤ δ(J(k))` and
  `A(b(k); 2 K_k) ≤ δ(J(k) + 1)`, `ReadShiftStep` holds from `b(k)` to `b(k + 1)` at the depth
  `J(k)` and the side `2 K_k`, then there are boxes with `A ≤ 1/80` at settings beyond every
  bound (`UnboundedCold`), the last cold settings of the ladder tend to infinity, and the
  time-slice datum of 2.9 of the preprint has the mass gap `(13/80) / (M · a_UV)` along them
  (`simple_gap_along_lastCold_and_tendsto_of_readShiftStep_at_the_stage_sides`).
* 1488 `FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D`: every square `p` of
  the fine box holds a link that `B` does not read, and for continuous `f` on the group and
  continuous `F`, `∫ f(U_p) F(B(U)) dU = (∫ f(g) dg) · (∫ F(V) dV)`
  (`exists_unread_link_of_square`, `integral_hol_mul_comp_pathBlockConf`). So
  `D′(0) = −b · A′(b; N)`, where `A′(b; N)` is `defectSlope`, for `b > 0` the derivative of the
  comparison in the setting (`readShift_zero`, `readShift_zero_eq_neg_mul_deriv`). With `D″(t)`
  twice the variance of `E` on the tilted half box less its variance on the tilted full box
  (`readCurv`, `hasDerivAt_readShift`): for `b ≥ 0`, `β ≥ 0`, if `D″(t) ≤ w` at every `t` of
  `[0, 1]`, then `A(β; 2N) ≤ A(b; N) − b · A′(b; N) + w/2` (`swapDefect4D_le_of_readCurv`).
* 1489 `CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D`: for `b ≥ 0`, `β ≥ 0`, `s₀ ≥ 0` with
  `−b · A′(b; N) ≤ s₀`, `w ≥ 0` and a bar `h` with `A(b; N) + s₀ + w/2 < h`: if `D″(t) ≤ w` at
  every `t` of `[0, 1]` with `D(t) ≤ h`, then `A(β; 2N) ≤ A(b; N) + s₀ + w/2`
  (`swapDefect4D_le_of_readCurv_where_cold`).
* 1490 `StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D`: a leg goes
  from a pair of continuous weights `(C_half, C_full)` on the two fine boxes, not negative and
  with positive totals, to the pair `(exp (X_half) C_half, exp (X_full) C_full)` for continuous
  `X_half`, `X_full`. With `D(t)` the comparison of the weights `exp (t X) C`, its rate is a
  number `r′ ≥ 0` above some `r` with `D′(t) ≤ r θ(D(t))` at every `t` of `[0, 1)` with
  `D(t) > 0` and `1 − exp (−D(t)) ≤ 1/46` (`LegRate`). A path is a finite chain of legs, and
  its rate is the sum of the rates of its legs (`WeightPath`). Along a path of the rate `r`,
  for `0 < w < 1`: `1 − exp (−D) ≤ w` at its first pair and `w ^ exp (−r) ≤ 1/46` give
  `1 − exp (−D) ≤ w ^ exp (−r)` at its last pair
  (`one_sub_exp_neg_pairDefect_le_rpow_of_weightPath`). For `b ≥ 0`, `β ≥ 0`: a path of a rate
  `r` with `exp r ≤ 2^j + 1` from the pair of the weights `exp (b S(B(U)))` on the two fine
  boxes of the side `2N` to the pair of their weights at `β` (`ReadPathStep`), with
  `A(b; N) ≤ δ(j + 1)`, gives `A(β; 2N) ≤ 1/45` (`swapDefect4D_le_of_readPathStep`).
* 1491 `CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D`: the statement of root 1489
  with the bound `D″(t) ≤ w` asked only at the `t` of `[0, 1]` with `D(t) ≤ h` and `D′(t) > 0`
  (`swapDefect4D_le_of_readCurv_where_cold_and_rising`).

The roots 1488 to 1491 each hold the statement along a schedule of root 1485, with the same
group, settings, sides and conclusions, from their own form of the step at the one box of each
stage (`ReadCurvStep`, `ReadCurvStepWhereCold`, `ReadPathStep`, `ReadCurvStepWhereRising`; the
theorems named `simple_gap_along_lastCold_and_tendsto_of_…_at_the_stage_sides`).

The roots entered after those, to 2026-12-19 (1492 to 1588). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. Below,
`A′(β; N)` and `A″(β; N)` are the first and the second derivative of the comparison in the setting
(`defectSlope`, `defectCurvature`), and `D(t)` is the comparison along the read tilt of root 1483.

Three modules of earlier roots are their texts of 2026-12-18 23:43 EST. Root 1426 holds one
section more (`CIB7`): for a comparison `D` along a tilt, with `Q(t) = D(t) + (1 − t) D′(t)`,
`D(1)` is `D(0) + D′(0)` plus the integral of `(1 − t) D″(t)` over `[0, 1]`; if `D(0) ≤ a`,
`D(0) + D′(0) ≤ a` and the integral of `(1 − t) D″` over the rising tilts with `a < Q < B` is at
most `I`, with `a + I < B`, then `D(1) ≤ a + I`. Root 1407 holds one section more (`CCWK5`): the
Kantorovich norm, for the chordal distance of SU(2), of the difference of the densities
`1 + s x_u` and `1` against the Haar measure is `|s| / 4`; its two statements that carried
`64/(105 π)` as a row constant carry `1/4`. Root 1293 has one sentence of its header comment
changed.

* 1492 to 1500, the comparison between two scales. At tilt zero the curvature of the read tilt is
  `b² · A″(b; N)` for every hotter setting (`readCurv_zero`), and two different fine squares are
  not correlated with each other or with the block field (root 1492). For four continuous class
  functions and a continuous `F` of the coarse configurations, the integral over the fine box of
  `f00(U_d) f10(U_{d+e_a}) f01(U_{d+e_b}) f11(U_{d+e_a+e_b}) F(B(U))` is the integral over the
  coarse box of `((f10 * f00) * (f11 * f01))(V_X) F(V)`, `*` the convolution of the normalised
  Haar measure (`integral_four_hol_mul_comp_pathBlockConf`, root 1493). The same holds for the
  fine squares of every coarse square at once; so with the weight `exp (τ s)` on the fine squares
  of the coarse planes and the coarse weight at `b` read on the two fine boxes of the side `2N`,
  their comparison is at every `τ` the comparison `swapDefect4D G (convLog s τ b) 1 N` of the
  coarse boxes, where `convLog s τ b = log ((e * e) * (e * e)) + b s` and `e = exp (τ s)` (root
  1495). For a continuous unitary representation of dimension `d` with its character as the
  reading, `β > 0` and an even side `N ≥ 4`, where `A(β; N) ≤ r` and `r ≤ 1/86`:
  `|A″(β; 2N)| ≤ 589824 · N⁷ (44 N + 35) (2 d + 1)² (86 r)^((N − 4)/N)`
  (`abs_defectCurvature_le_of_le`, root 1497; the bound from above at every side `N ≥ 4` is root
  1494). Under Wilson's weight on a fine torus of the doubled sides the mean of the sum over the
  fine squares of the coarse planes is a quarter of the mean of the sum over all the squares
  (`ymExpect4D_coarsePlaneSum`); the move of the whole setting onto those squares has slope zero
  at Wilson's weight, and the comparison along it is `A(β; 2N)` at one end and
  `swapDefect4D G (convLog s (4 β) 0) 1 N` at the other (roots 1498 to 1500).
* 1501 to 1506, the cold schedule. A cold schedule of two loops exists if and only if, on the late
  rungs of some base side, an integral of `e^(−r t) (46 Z_full − 45 Z_half²)` over an interval
  within a vanishing distance of the two-loop setting is nonnegative
  (`cold_iff_signed_intervals`), and if and only if the least value over a finite grid of offsets
  of `|offset| + max 0 (doubledEstimate − 1/60)` tends to zero (`cold_iff_sparse_grid`). Every
  inhabitant of `ClayCompleteYangMills4D` has a least positive point of its energy spectrum, at or
  above its threshold (`finite_positive_mass`). For a simply connected group with a faithful
  carrier, the three structures of the finish line follow from the cold schedule in any of its
  three forms together with the four scalar statements and the tower statement asked at every cold
  schedule on the tori `K(m) = m` (root 1506).
* 1507, 1508, 1521 to 1534, 1537 to 1542, 1546 to 1553, 1566 to 1583, the cold window of SU(2).
  `SU2ColdWindowUpTo b` says that some `N₁` has `A(β; N) ≤ 1/80` at every side `N ≥ N₁` and every
  `β` with `0 ≤ β ≤ b`, for SU(2) with the character of its two-dimensional carrier as the
  reading. It is proved, with no hypothesis, at `b = 13/100` (root 1534), `142/1000` (root 1542),
  `15/100` (root 1553), `157/1000` (root 1576) and `187/1000`
  (`su2ColdWindowUpTo_187_thousandths`, root 1583), the last from the one-link Kantorovich
  statement `TiltKR (2549/10000) (561/500)` (`tiltKR_holds_wide`) and the Kantorovich row of the
  decimated weight in a fixed gauge of the kept links (roots 1577 to 1582). For a carrier of SU(2)
  whose constant is the Killing ratio `4` of the group, the one-loop slope `11 · 4 / (24 π²)` is
  at most `187/1000` (`faithfulOneLoopSlope_le_window`); so a box is cold at a coupling at or
  above that slope, and a side has its last cold coupling at or above it
  (`su2_cold_box_above_oneLoopSlope`, `su2_anchor_at_oneLoopSlope`).
* 1509 to 1519, 1563, 1564, 1585, the Gaussian tower of block steps, for matrices of jets (`Jet2`:
  the orders zero, one and two of the amplitude of a background). For a square `H`, maps `P`, `Pd`
  and ring elements with `a b = 1`, where `H` and `K = H + a Pd P` have invertible determinants,
  `(a · 1 − a² P K⁻¹ Pd) (b · 1 + P H⁻¹ Pd) = 1` in every commutative ring
  (`schur_mul_propagator`). For complex matrices, with `K = H + a P† P` invertible,
  `S = a · 1 − a² P K⁻¹ P†` and `v = a K⁻¹ P† w`: `Re (w† S w) = Re (v† H v) + a ‖w − P v‖²`
  (`reForm_coarseOp`), and where `c ‖v‖² ≤ Re (v† H v)` and `‖P v‖² ≤ p ‖v‖²` at every `v`, with
  `a, c, p > 0`: `a c / (c + a p) · ‖w‖² ≤ Re (w† S w)` (`reForm_coarseOp_ge`, root 1509). The
  increment of the propagator at the top between two depths of the tower is
  `C_J · stepDefect J · Cd_J`, with `stepDefect J = b_J⁻¹ · 1 + Q_J (G (J+1))⁻¹ Qd_J − (G J)⁻¹`
  (`inv_descend_succ_sub`, root 1517). A `LevelNorm` is a family of bounds of the complex matrices
  between the levels: nonnegative, subadditive, submultiplicative, and at the top level at least
  the norm of every entry. With positive sharpnesses, the map back the conjugate transpose of the
  map at zero amplitude and operators of positive real form at zero amplitude: if the weighted
  bounds of the two maps of every level have a product at most `r < 1` and the weighted bound of
  the one-step defect is at most one number at every level, the second-order coefficient
  `logDetJet2` of the operator at the top converges as the depth grows (`tendsto_logDetJet2_top`,
  root 1518). The same holds where the bound of the defect at the level `J` is `B g^J` with
  `r g < 1` (`tendsto_logDetJet2_top_growing`, root 1563), and from five bounds taken through the
  propagators `K`, `K′` at zero amplitude of the two levels: of `1 − K G`, of `1 − G′ K′`, of
  `K (c Q Qd − 1)`, of `K (G Q − c Q G′) K′` and of the map back
  (`tendsto_logDetJet2_top_of_free_bounds`, root 1564). The operator norm between the Euclidean
  spaces of two levels is a `LevelNorm` (`opLevelNorm`, root 1585).
* 1535, 1536, 1544, 1545, 1558 to 1562, 1584, the centred block map of SU(2). The block centre of
  a cell is read from its transports (`blockCentre`, root 1535). With `H` the block centre, for
  every continuous gauge-invariant fine weight `W` and every coarse field `V`,
  `∫ K(U, H U · V) W(U) dU = stepStapledWeight W V`, with no hypothesis on the map
  (`integral_centred_stapledBlockKer_su2`, root 1536). The rows of the centred stapled reading at
  the identity are the sums over the 384 transports of a cell; the reading and its adjoint have
  the squared norm at most `17/36` on every periodic box with even sides, and the floor of its
  rung is `min(1, a/8, 6/37)`, uniform in the box (roots 1544, 1545). Where every link of the fine
  field deviates from the unit by at most `m` in the Frobenius norm, the mean of the 192 centred
  paths of a coarse link is the unit plus the centred reading of the deviations, up to `181 m²`
  (`centredPathMean_lin`, `centredPathMean_rows`, roots 1558, 1559). On the antiperiodic one-loop
  instrument of root 1247 the centred map is a matrix of jets (`centredP`, root 1560); at zero
  amplitude it multiplies the squared length by at most `8 · 17/36` at every side
  (`sum_normSq_centredP_c0_le`, root 1561), and for `a ≥ 0` and a side `M ≥ 2` the operator that
  the telescope of its block step inverts has the floor `min(1, a, 6/37)`
  (`floor_rungOp_centredP`, root 1562); normalised by `1/√8`, the product of its operator norm and
  of the norm of its adjoint is at most `17/36` (`opNorm_normalised_centredP_mul_adjoint_le`, root
  1585). With the variable sharpness `D` of root 1556, at a side `M ≥ 2` and `a > 0`, the
  operators `R = H + P† D P` and `S = D − D P R⁻¹ P† D` of the step have forms of positive real
  part at zero amplitude, and the second-order coefficients of the eight determinants add to those
  of `R` and `S` plus the correction of the radii (`centred_vector_step`, root 1584).
* 1520, 1554 to 1557, 1565, 1586 to 1588, the stapled kernel of SU(2) and the Wilson block. At
  every fine field the logarithm of the stapled kernel of SU(2) is
  `peak a − a · (path deficit) + w · D + E`, with `D` the dispersion of the 192 paths,
  `w = a · su2CharRatio1 (2 a)` and `0 ≤ E ≤ w · D²`, with no lower cut-off on the modulus of the
  mean path (root 1520). With `r` the modulus of the mean path of a coarse link (`pathRadius`),
  `a` times the mean of the angular deficit of the link under the stapled block kernel is
  `3/2 − residual (a r)`; on a fine box of the doubled sides, coarse sides at least 2, `β > 0` and
  `a ≥ 2`, the mean under Wilson's weight of its distance from `3/2 − 3/(16 a)` is at most
  `2/a² + 9437184/β²` (`angular_compensation`, `wilson_angular_mean`, root 1565). For a signed
  change `q` of the sharpness on the coarse links, the variance of the angular energy under the
  tilted kernel is the sum over the links `ℓ` of `(2 q_ℓ r_ℓ)² χ(2 (a − t q_ℓ) r_ℓ)`,
  `χ = (I₂ I₀ − I₁²) / I₀²` (`angular_variance_law`), and it is at most `9/(4 b²)` times the sum
  of the `q_ℓ²` where `b > 0` and `b ≤ a − t q_ℓ` at every link (`variance_bound`, root 1586). For
  Wilson's expectation `T` on a box of equal sides, a measurable set `S` and a measurable `f` with
  `|f| ≤ 1`, the restricted mean `T(1_S f) / T(1_S)` has modulus at most 1 and differs from `T f`
  by at most twice `T` of the indicator of the complement of `S`; the same holds for the
  conditional expectation of a ball at every configuration (`restricted_mean_estimate`,
  `restricted_ball_estimate`, root 1587). For a faithful carrier and `ε > 0`, eventually in `m`:
  at every `β` at or above the slope times `m`, every `c ≥ 0`, every `ε₀` and every radius
  `R ≥ 1`, the Wilson expectation of the annulus weight differs from its moment under the law
  restricted to the sparse event, at the strength `c R⁴`, by at most `(2 + 4 c R⁴) (2M)⁴ e^(−R⁴)`,
  which is at most `(2 + 8 c) (2M)⁴ e^(−R⁴/2)` (`normalized_sparse_excision`, `radius_envelope`,
  root 1588).

The roots entered after those, to 2026-12-21 (1589 to 1968). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. For each root,
`timeline/ROOTS.tsv` gives the commit of the library that entered it and the time of that commit.
The bullets below cite statements of some of these roots. In them `F₂` is the two-dimensional
carrier of SU(2). The shell signal at a radius `r` is `r⁴` times the conditional mean, given the
links outside the ball of radius `r`, of the centred cube field, under the law restricted to an
event. The row of a schedule `b` at the index `j` (`running`) is, at the rung `k`, `b (j − k)²`
times the restricted mean square of the shell signal at the radius `2^k`, at the coupling `b j`.

* 1607, the annulus clause of SU(2) from finitely many orders. `largeOrders` asks, at a radius `R`
  with `2 β < c_R⁻¹ R⁴`, the bound `dyadicBound` of the dyadic orders `p ≤ R⁴` with one constant
  `B`, for the sparse event, the spanning event and the cube field. From `largeOrders` at every
  radius `R ≥ 1` with `R · a ≤ δ_uv / 16`, `a` the spacing, eventually along a faithful two-loop
  schedule, there are `C, A ≥ 1` such that, eventually, at every such radius the Wilson mean of
  the indicator of the spanning event times `exp ((c_R C)⁻¹ R⁴ |X|)` is at most `A`, with `X` the
  centred conditional mean of the cube field on the annulus (`su2_spanning_estimate`).
* 1690, the exponential control of the deficits of SU(2) under stapled integration. A weight `W`
  is `Controlled` at the rate `b` when it is continuous and positive and, for every finite set `P`
  of squares, the integral of `W · exp (b · charge P)` is at most `price ^ card P` times the
  integral of `W`; `charge P` is the sum over `P` of the deficits `2 − χ`. Wilson's weight at
  `t ≥ 0`, on a box whose sides are divisible by four and at least `t`, is controlled at every
  `b ≤ t / 48` (`bare_control`). One stapled integration at the sharpness `a` carries the control
  at a rate `r` of the fine weight to the rate `b ≥ 0` of the blocked weight where `172800 b ≤ a`
  and `132825600 b ≤ r` (`Controlled.step`), and `k` integrations do so with these conditions at
  each (`iterate_control`).
* 1693, 1700, 1702, 1706, the row of the shell signal. `loss u k` is the positive part of
  `(u (k + 1) − u k) / u k`. For a schedule of positive couplings, eventually in `j`: where the
  slope times `j` is at most `b j`, at every radius `R` with `2 b j < c_R⁻¹ R⁴` and every `n` with
  `2 ^ n ≤ R`, the row of the sparse event at the rung `n` is at most
  `2 exp (Σ) (32 / e² + (2 M)⁴) + 32 (2 M)⁴ b (j − n)² e^(−4 b j)`, with `Σ` the sum over `k < n`
  of the losses of the row of the unrestricted law (`su2_run_full`). `BoundedSum` names one bound
  of the sum of the losses of the row of the sparse event at every late index, every radius `R` of
  a positive window with `2 b j < c_R⁻¹ R⁴` and every `n` with `2 ^ n ≤ R`. For a schedule with
  `slope · (i + 1) ≤ b i ≤ A (i + 1)`, where the physical correlation of one separated pair stays
  away from zero at the late indices (`PairFloor`), `BoundedSum` does not hold both for the
  schedule and for the schedule with its odd couplings lifted (`incompatible`).
* 1708, 1820, 1857, the field retained by one stapled integration of SU(2). `coarse M a β I` is
  the supremum of the score of the centred cube field over the continuous tests of the retained
  field that depend only on the links at a distance above `I + 2` from the origin; at every
  sharpness it is at most the full energy at every fine radius `r ≤ 2 I + 1` (`coarse_le_full`).
  For `0 < a ≤ 1 / (10¹⁷ d²)`, `d` the dimension of the carrier, and every `ρ`, there is `κ > 0`
  such that, eventually in `β`, for every even `M` with `β ≤ 2 M` and at most `e^(ρ β)` sites in
  the box of side `M`, at every radius `r` with `log β ≤ κ √r`: the full energy at `2 r` is at
  most `coarse` at the cut radius plus `390 / r²` times the full energy at `r` plus
  `1624 e^(−514 β)` (`exterior_prediction`). For the same `a` and `ρ` there is `κ > 0` such that,
  eventually in `u`, with `u² = s`, `s⁸⁰ ≤ β` and `log β ≤ κ u`, for the same boxes, at every
  radius `r ≥ s` with `16 r ≤ 2 M`: the full energy at `r` and `firstPosterior`, the pair mean
  under the retained weight of the shells at the radii `1` and `r`, differ by at most
  `16 e^(−2 u)` times the larger of that energy and `e^(−512 β)` (`uniform_first_prediction`).
* 1860, 1879, the sum of the losses on a window. For a faithful two-loop schedule `b` whose
  correction tends to zero there are `C` and `D` such that, at every index `j`, every radius `R`
  and every `n`, `l` with `(2 ^ n)³⁰⁰ ≤ b j`, the sum over `k < n + l` of the losses of the row is
  at most `C + D l` (root 1860). There is `K` such that, where `(2 ^ n)²⁴ ≤ b j`, the sum over
  `k < n` is at most `K` (`uniform_sum`, root 1879), the product of the factors `1 + loss` over
  these rungs is at most one number, and the row at the rung `k + 1` is at most `1 + loss` times
  the row at the rung `k` (`uniform_product`).
* 1958, the stapled step of the comparison. For a continuous reading, every sharpness, `β, b ≥ 0`
  and every side `L`: `A(β; 2 L) = A(b; L) + tiltSlope 0 + ∫ (1 − τ) tiltCurvature τ dτ`, the
  integral over `[0, 1]` (`swapDefect4D_eq_tiltSlope_zero_add_integral_tiltCurvature`).
* 1961, 1963, 1965, the orders of the shell signal. For a compact group, a continuous reading, a
  measurable event, a measurable `f` with `|f| ≤ 1`, radii `q ≤ r` with `r ≥ 1` and units with
  `0 ≤ w r ≤ w q`: at the orders `p = 1` and `p = 2`, `(w r)^p` times the restricted mean of the
  `p`-th power of the modulus of the projection at `r` of the shell signal at `q` is at most
  `(w q · √(signalEnergy q))^p` (`weighted_transport_at_order_one`,
  `weighted_transport_at_order_two`). `ordersInUnit` asks, at the dyadic orders `p` with
  `c p ≤ r⁴`, that `u^p` times the restricted mean of the `p`-th power of the modulus of the shell
  signal at `r` be at most `(A p)^p`. For the carrier `F₂`, a schedule bounded below by a positive
  number, `c ≥ 1` and `A ≥ 0`, `ordersInUnit` at the inner radius `2^n` in the unit `b (j − n)`
  gives `largeOrders` at every `R` with `2^n ≤ R < 2 · 2^n` (`su2_largeOrders_of_ordersInUnit`,
  root 1965).

The roots entered after those, to 2026-12-22 (1969 to 1977). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. For each root,
`timeline/ROOTS.tsv` gives the commit of the library that entered it and the time of that commit.
The bullets below cite statements of these roots. In them `w` is a weight of the planes on a
spatial slice, Wilson's weight is `exp (β χ)`, and the slice `4³` is the slice of the three sides
`2 * 2`. `halfOf w` is the square root of the product of `w` over the spatial squares;
`layerOf w V W` is the mean over the time-like links of the product of `w` over the time-like
squares between the slices `V` and `W`; `kernelOf w V W` is
`halfOf w V * halfOf w W * layerOf w V W`; `kernelForm w f` is the double integral of
`f V * kernelOf w V W * f W`; `kernelTrace w` is the integral of `kernelOf w V V`; `halfTotal w`
is the integral of the square of `halfOf w`. Below `q` stands for `halfTotal w` and `t` for
`kernelForm w (halfOf w)`. The first rung of SU(2) from a start `x₀` with `0 < x₀ ≤ 241/2000` is
the conclusion: the coupling `x₁ = carrierTwoLoopStep x₀` has a cold box, and there is a base side
`M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `x₀` reads at most `1/700` and
`A(x₁; 2M) ≤ A(x₀; M) + 1/700`.

* 1969, the bound of the layer and the trace, on Wilson's weight with no truncation.
  `LayerBound w ρ` says that every continuous `f` of the slice with the integral of `f * halfOf w`
  equal to zero has `kernelForm w f` at most `ρ` times the integral of `f * f`;
  `exactTopTraceBound w ρ` is `ρ (kernelTrace w − t / q) (q / t)²`. For `ρ ≥ 0`, `LayerBound w ρ`
  and `exactTopTraceBound w ρ < exp (1/90) − 1` on the slice `4³` at Wilson's weight of the
  coupling `x₁` give the first rung of SU(2) (`su2_first_rung_of_exact_layer_bound`).
* 1970, three totals of the slice. `kernelSq w` is the double integral of the square of
  `kernelOf w V W`, and `threeTotals w` is `kernelSq w (q / t)²`. On the slice `4³` at Wilson's
  weight of the coupling `x₁`, `threeTotals w < exp (1/90)` gives the first rung of SU(2)
  (`su2_first_rung_of_three_totals`).
* 1971, the level of the layer at the constant function. `vacLevel w` is the product over the
  links of the slice of the Haar integral of the weight of the time-like plane of the link, and
  for a continuous weight the integral of `layerOf w V W` over `W` is `vacLevel w` at every `V`
  (`integral_layerOf_right`). For a compact Hausdorff second countable group, a continuous unitary
  representation and `β ≥ 0`, `kernelForm w f ≥ 0` at Wilson's weight for every continuous `f`
  (`kernelForm_wilsonP_nonneg`); for a continuous positive weight with that property,
  `vacLevel w q² ≤ t` (`vacLevel_mul_sq_le_kernelForm_half`). On the slice `4³` at Wilson's weight
  of the coupling `x₁`, `kernelSq w q² − t² < (exp (1/90) − 1) (vacLevel w q²)²` gives the first
  rung of SU(2) (`su2_first_rung_of_variance`).
* 1973, the start `1/10`. For the carrier of SU(2),
  `32956/100000 ≤ carrierTwoLoopStep (1/10) ≤ 32957/100000`
  (`su2_carrierTwoLoopStep_tenth_bounds`). The first rung from the start `1/10` follows from
  `threeTotals w < exp (1/90)`, and from the inequality of root 1971, at Wilson's weight for every
  `β` of that interval (`su2_first_rung_from_tenth_of_three_totals`,
  `su2_first_rung_from_tenth_of_variance`).
* 1976, the trial wave projected out. `halfImageSq w` is the integral over `V` of the square of
  the integral over `W` of `kernelOf w V W * halfOf w W`, and `projectedTotals w` is
  `kernelSq w (q / t)² − 2 halfImageSq w q / t² + 1`. For `β ≥ 0`, at every truncation of Wilson's
  weight, the trial bound of root 1967 at the zero mode is `projectedTotals` of the truncated
  weight (`trialBound_zeroModeVec_eq`). If on the slice `4³`, at Wilson's weight for every `β`
  with `32956/100000 ≤ β ≤ 32957/100000`,
  `kernelSq w q² − 2 halfImageSq w q + t² < (exp (1/90) − 1) (vacLevel w q²)²`, then the first
  rung of SU(2) from the start `1/10` holds (`su2_first_rung_from_tenth_of_centred`).
* 1972, 1974, the links of the slice. On a slice of even sides the links have a colouring with
  four colours in which the four links of every square differ
  (`linkColour_injective_on_plaquette`). `MutuallyFree T` says that no square holds two links of
  `T`; on such a slice every finite set `S` of links holds a subset `T` of that kind with
  `|S| ≤ 4 |T|` (`exists_mutuallyFree_subset`). For a compact group, a continuous unitary
  representation `R` of dimension `d > 0` with the scalar commutant, a continuous real class
  function `w` with a Haar integral that is not zero, an element `S` and matrices `A`, `B`: the
  integral of `w (x S)` times an entry of `A R(x) B`, over the integral of `w (x S)`, is
  `tiltLevel R w` times that entry of `A R(S⁻¹) B`, where `tiltLevel R w` is the integral of `w`
  times the character of `R` over `d` times the integral of `w` (`tilted_link_mean`).
* 1975, 1977, the remainder of a local tilt. `tiltedMean μ A V` is the mean of `A` under the law
  `exp V dμ` over its total, and `tiltCoeff μ A V k` is the Taylor coefficient of the order `k` at
  zero of the ratio of the integrals of `A exp (z V)` and of `exp (z V)`. For a probability
  measure `μ`, measurable `A` and `V` with `|A| ≤ a` and `|V| ≤ b`, `2 ≤ R`, `R b ≤ 1/4` and every
  `K`, `tiltedMean μ A V` and the sum of `tiltCoeff μ A V k` over `k < K` differ by at most
  `6 a / R ^ K` (`tiltedMean_sub_coeffs_le`); if `tiltedMean μ A W` is within `δ` of
  `tiltedMean μ A V`, it is within `δ + 6 a / R ^ K` of that sum (`shielded_expansion`). On a box
  of sides `[lo, hi]` with `lo < hi` in any dimension `D`, for continuous `Q`, `V`, `φ` with
  `|φ| ≤ a` and `|V| ≤ b` on the box and the same `R` and `K`, `boxProbExpect D lo hi (Q − V) φ`
  and the sum of `boxCoeff D lo hi Q φ V k` over `k < K` differ by at most `6 a / R ^ K`
  (`boxProbExpect_sub_coeffs_le`).

The roots entered after those, later on 2026-12-22 (1978 to 2019). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. For each root,
`timeline/ROOTS.tsv` gives the commit of the library that entered it and the time of that commit.
The bullets below cite statements of these roots, in the notation of the bullets on the roots 1969
to 1977. The weight of the slice is `spatW G w V`, the product of `w` over the spatial squares at
their holonomies; an integral against the weight of the slice is the integral of a function of the
field times that weight under `sliceHaar3D G M`, the Haar measure of the links of the slice. A
function `Φ` of the field is free of a link `e` when `Φ (Function.update V e x) = Φ V` for every
field `V` and every `x`. `χ` is the character of the defining representation of SU(2), Wilson's
weight of SU(2) is `wilsonP χ β`, and the window is `32956/100000 ≤ β ≤ 32957/100000`, the
interval of root 1973.

* 1978, 1979, the weight of the slice one link at a time, for a compact group with a second
  countable Hausdorff topology, a slice of even sides and continuous positive weights of the
  planes. `condLink G w e X V` is the mean of `X` over the link `e` under the weight of the slice,
  the other links given. For continuous `X` and `Φ` with `Φ` free of `e`, the integral of `X Φ`
  against the weight of the slice is the integral of `condLink G w e X` times `Φ` against it
  (`integral_condLink`). Take a set `T` of links with `MutuallyFree T`, a list of slots at
  different links `e₁, …, e_r` of `T`, each with a continuous matrix function `ρ_i` of the group
  and a continuous matrix function `W_i` of the field that is free of the links of `T`, a
  continuous matrix function `A` and a continuous `Φ`, both free of the links of `T`. Then the
  integral of the trace of `A ρ₁(V e₁) W₁ ⋯ ρ_r(V e_r) W_r` times `Φ` against the weight of the
  slice does not change when every `ρ_i (V e_i)` is replaced by its mean over the link `e_i`
  (`integral_wordProd_eq_integral_meanProd`). If `A` and every `W_i` are unitary and every one of
  these means is `c U` with `U` unitary and `‖c‖ ≤ u`, the norm of that integral is at most
  `u ^ r * d` times the integral of `‖Φ‖` against the weight, `d` the dimension of the matrices
  (`norm_integral_wordProd_le_pow`).
* 1983, 1992, two counts of squares. At most four squares hold a link of a slice
  (`card_starSet_le`). On a slice with every side at least three, a square that holds two
  different links of a square `p` is `p` (`eq_of_two_common_links`).
* 1997, 2011, the weight of the slice at a square, for a compact group with a second countable
  Hausdorff topology. `condList G w l X V` is the mean of `X` over the links of the list `l` under
  the weight of the slice, the other links given. For continuous positive weights of the planes
  and continuous real `X`, `Φ` with `Φ` free of the links of `l`, the integral of `X Φ` against
  the weight of the slice is the integral of `condList G w l X` times `Φ` against it
  (`integral_condList`). On a slice with every side at least three and for every square `p`, the
  weight of the slice is the product of three factors: the weights of the squares that hold no
  link of `p`, the weight of `p` at its holonomy, and for each of the four links of `p` the
  weights of the other squares at that link, its outer factor (`spatW_eq_square_form`). For a
  positive weight the mean over the four links of `p` of a function `ψ` of the holonomy of `p` is
  then the ratio of two integrals over the four links against the four outer factors: of `ψ` times
  the weight of `p`, and of the weight of `p` (`condList_sq_eq`). Root 2011 states the same ratio
  for the links of `p` at a list of its places, the other links of `p` given (`condList_some_eq`).
* 1981, 1985, the mean of a link of SU(2). On a slice of even sides at Wilson's weight with
  `β ≥ 0`, for every link `e` and every field there are a number `κ` with `0 ≤ κ ≤ β n`, `n` the
  number of squares that hold `e`, and a member `u` of SU(2) such that the mean over `e` of the
  matrix of the link, the other links given, is `su2Level κ` times the matrix of `u⁻¹`
  (`su2_linkMean_eq`). `su2Level κ` is half the ratio of the Haar integrals of `χ exp (κ χ)` and
  of `exp (κ χ)` (`su2Level_eq`), and `‖su2Level κ‖ ≤ ‖su2Level K‖` for `0 ≤ κ ≤ K`
  (`su2Level_norm_le`).
* 1989, 1999, the characters of SU(2) and the moments of `χ`. `spinChar m` is the character of the
  representation `spinRep m` of the spin `m / 2` (`spinRep_char`). At every member,
  `χ * spinChar (m + 1) = spinChar (m + 2) + spinChar m` (`charPlaq_mul_spinChar`). The Haar
  integral of `spinChar m * spinChar n` is one for `m = n` and zero for `m ≠ n`
  (`integral_spinChar_mul_self`, `integral_spinChar_mul_of_ne`), and the Haar integral of
  `χ ^ n * spinChar m` is `ballot n m`, the entry of the ballot triangle
  (`integral_charPlaq_pow_mul_spinChar`). With `tiltB m κ` the Haar integral of
  `exp (κ χ) * spinChar m` and `tiltPoly K m κ` the sum over `n < K` of `κ ^ n / n! * ballot n m`:
  `|tiltB m κ − tiltPoly K m κ| ≤ 2 (2 |κ|) ^ K / K!` when `2 |κ| ≤ (K + 1) / 2`
  (`abs_tiltB_sub_le`). `spinLevel m κ` is `tiltB m κ` over `m + 1` times the Haar integral of
  `exp (κ χ)` (`spinLevel_eq`).
* 2000, 2005, 2012, a square of SU(2), on a slice of even sides with every side at least three. At
  Wilson's weight with `β ≥ 0`, for every square `p` and every field there are four numbers `κ i`
  with `0 ≤ κ i ≤ 3 β` and a member `v` such that, for every `m`, the integral over the four links
  of `p` of `spinChar m` at the holonomy of `p` against the four outer factors is the product over
  `i` of `spinLevel m (κ i) * tiltZ χ (κ i)` times `spinChar m v` (`su2_sqE_spinChar`). On the
  window, for every square `p` and every field, the mean of `χ` at the holonomy of `p` over the
  four links of `p`, the other links given, lies between `2575/10000` and `3872/10000`, and the
  mean of its square between `10301/10000` and `10747/10000` (`su2_square_mean_bounds`). On the
  window, for a continuous real `Φ` free of the four links of `p`, with `χ_p` for `χ` at the
  holonomy of `p`, the integral of `(χ_p − 32235/100000) Φ` against the weight of the slice is at
  most `6485/100000` times the integral of `|Φ|` against it, in absolute value
  (`su2_integral_square_sub_le`). Over three different links of `p` the two means lie in
  `[1631/10000, 4687/10000]` and `[9929/10000, 11070/10000]`, and over two in
  `[−937/10000, 6504/10000]` and `[8554/10000, 12074/10000]` (`su2_three_links_mean_bounds`,
  `su2_two_links_mean_bounds`). The constant `6485/100000` becomes `15925/100000` when `Φ` is free
  of the links of `p` but one, and `41605/100000` when `Φ` is free of the links of `p` but two
  (`su2_integral_square_sub_le_of_free_off_one`, `su2_integral_square_sub_le_of_free_off_two`).
* 2016, a walk of SU(2) in the character of every spin. For a list `g` of links with directions,
  `walkVal g V` is the product along `g` of the values of the links, a link against its direction
  entering by its inverse. On a slice of even sides at Wilson's weight with `β ≥ 0`, let the links
  of `g` be different, `T` a set of links of `g` with `MutuallyFree T`, `Φ` a continuous real
  function free of the links of `T`, and `u` a bound of `|spinLevel m κ|` for `0 ≤ κ ≤ 4 β`. Then
  the integral of `spinChar m (walkVal g V)` times `Φ` against the weight of the slice is at most
  `u ^ card T * (m + 1)` times the integral of `|Φ|` against it, in absolute value
  (`su2_abs_integral_spinChar_walk_le`). On the window, for `Φ ≥ 0`, the integral of
  `χ (walkVal g V) ^ 2` times `Φ` is at most `1 + 3 (2035/10000) ^ card T` times the integral of
  `Φ` (`su2_integral_walk_sq_le_window`).
* 1998, 2007, 2010, 2014, a factor for every link of a word of SU(2), at Wilson's weight. A word
  is a list of letters; a letter is a link in a slot, in the defining representation or in its
  conjugate transpose, or a matrix function `F` of the field that is continuous, of the shape
  `QShape` of the real combinations of members of SU(2), and with `qn (F V) ≤ 1`.
  `WordBound β T K` says: for every word whose slots hold the links of the finite set `T`, each
  once, and whose matrix functions are free of those links, and for every continuous `Φ` free of
  the links of `T`, the norm of the integral of the trace of the word times `Φ` against the weight
  of the slice is at most `K` times the integral of `‖Φ‖` against it. On a slice of even sides,
  let `0 ≤ c`, `0 < η` and `|Re su2Level (β r) − c r| ≤ η` for `0 ≤ r ≤ 4`; then for a link `e` of
  `T`, a bound `K q` of the words over `T` less the links of `q`, for every square `q` at `e`, and
  a bound `K₀` of the words over `T` less the links of all the squares at `e`, give
  `WordBound β T (c ∑ K q + η K₀)` (`wordBound_step`). On the window that enclosure holds with
  `c = 139/1000` and `η = 33/1000` (`su2Level_near_line`), and `‖su2Level (4 β)‖ ≤ 5251/10000` for
  `0 ≤ β ≤ 32957/100000` (`su2Level_four_norm_le`). On the window, on a slice of even sides with
  every side at least three: if, for an order of the links, every link `e` of a set `U` has at
  most one other link of `U` not before `e` on the squares at `e`, then
  `WordBound β T (2 (27/40) ^ card T)` for every subset `T` of `U` (`su2_wordBound_chain`). For 2
  by 2 complex matrices `A`, `B` with `QShape B`, the product of the traces of `A` and of `B` is
  the sum of the traces of `A B` and of `A Bᴴ` (`trace_mul_trace_of_qShape`). With it
  `WordBound β T K` gives, for a walk `g` and a list `G` of walks in which every link of `T`
  occurs once, and a continuous `Φ` free of the links of `T`: the norm of the integral of the
  product of the traces of the walks times `Φ` against the weight of the slice is at most
  `2 ^ length G * K` times the integral of `‖Φ‖` against it, the trace of a walk being the trace
  of the product of the matrices of its links, a link against its direction entering by the
  conjugate transpose (`norm_integral_family_le`). On a slice of even sides, for
  `0 ≤ β ≤ 32957/100000`: a bound `K₀` of the words over `T` less the links of the squares at a
  link `e` of `T` gives `WordBound β T ((5251/10000) K₀)` (`su2_wordBound_level_step`);
  `MutuallyFree T` gives `WordBound β T (2 (5251/10000) ^ card T)` (`su2_wordBound_free`); and for
  every finite set `T` of links there is a natural `n` with `card T ≤ 4 n` and
  `WordBound β T (2 (5251/10000) ^ n)` (`su2_wordBound_quarter`). A bound of the words over a
  subset of `T` is a bound of the words over `T` (`wordBound_of_subset`).
* 1994, 2015, the first rung of SU(2). If on the slice `4³`, at Wilson's weight for every `β` of
  the window, `kernelSq w q² − 2 halfImageSq w q + t² < (1/50) (vacLevel w q²)²`, then the first
  rung of SU(2) from the start `1/10` holds (`su2_first_rung_from_tenth_of_centred_fiftieth`):
  `1/50` stands in the place of `exp (1/90) − 1` of root 1976. For a compact Hausdorff second
  countable group, every slice and every weight `w ≥ 0` of the planes, the left side of that
  inequality is `cenForm` of the layer `layerOf w` with itself under the weight of the slice
  (`centred_eq_cenForm`). Here, on a compact space with a finite measure, `cenForm μ ρ ℓ₁ ℓ₂` is
  `Q² ∫∫ ρ ρ ℓ₁ ℓ₂ − 2 Q ∫ ρ a₁ a₂ + b₁ b₂`, with `Q` the integral of `ρ`, `a_i x` the integral of
  `ℓ_i x y * ρ y` over `y` and `b_i` the integral of `ρ a_i`; for a continuous `ρ ≥ 0` and a
  continuous symmetric kernel `ℓ`, `cenForm μ ρ ℓ ℓ ≥ 0` (`cenForm_self_nonneg`). If the weights
  of the planes are continuous and not negative and
  `layerOf w V W = C (∑ a_i F_i V F_i W + Δ V W)` for a finite family of continuous `F_i` and a
  continuous symmetric `Δ`, the left side is at most
  `C² (sqrt (∑ a_i a_j (q G_ij − g_i g_j)²) + q sqrt D)²`, where `G_ij = ∫ F_i F_j` and
  `g_i = ∫ F_i` are integrals against the weight of the slice and `D` is the double integral of
  `Δ²` against the weight of the slice in both fields (`centred_le_of_expansion`).
* 2017, 2018, second moments and covariances under the weight of the slice. For a compact group
  with a second countable Hausdorff topology, a weight `w` of the planes, a list of continuous
  real functions `X i` of the field with sets `S i` of links and numbers `c i ≥ 0`: if for every
  `i` the integral of `(X i)² Ψ` against the weight of the slice is at most `c i` times the
  integral of `Ψ` against it, for every continuous `Ψ ≥ 0` free of the links of `S i`, and every
  later `X j` of the list is free of the links of `S i`, then for a continuous `Φ ≥ 0` free of the
  links of every `S i` the integral of the product of the `(X i)²` times `Φ` is at most the
  product of the `c i` times the integral of `Φ` (`integral_prod_sq_le`). For SU(2) on the window,
  on a slice of even sides: take a list of walks, each with different links and with a set `T_p`
  of its links such that `MutuallyFree T_p`, no link of the set of a walk lying on a later walk,
  and a continuous `Φ ≥ 0` free of the links of these sets; then the integral of the product of
  the squares of the real parts of the traces of the walks times `Φ` is at most the product over
  the walks of `1 + 3 (2035/10000) ^ card T_p` times the integral of `Φ`
  (`su2_integral_family_sq_le_window`). For continuous weights of the planes and continuous real
  `X`, `F`, `H`, with `q` the integral of the weight of the slice and `⟨f⟩` the integral of `f`
  against it: if `|⟨(X − c) Ψ⟩| ≤ ω ⟨|Ψ|⟩` at `Ψ = F (q H − ⟨H⟩)`, then
  `|q ⟨X F H⟩ − ⟨X F⟩ ⟨H⟩| ≤ ω ⟨|F (q H − ⟨H⟩)|⟩ + |c| |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|` (`abs_cov_peel`). For
  SU(2) on the window, on a slice of even sides with every side at least three, with `X` the
  character `χ_p` of a square `p` and continuous `F`, `H` free of the four links of `p`, the
  conclusion holds with `ω = 6485/100000` and `c = 32235/100000` (`su2_abs_cov_square_le`).
* 1980, 1984, 2002, three statements with no lattice in them. For a probability measure `μ`,
  measurable `A`, `V` with `|A| ≤ a` and `|V| ≤ b`, `0 < R`, `R b ≤ 1/4`, `0 < s` and `2 s ≤ R`:
  if `tiltedMean μ A (s V)` and `tiltedMean μ A (−s V)` are within `ε` of the integral of `A`,
  then `|tiltCoeff μ A V 1| ≤ (ε + 6 a (s/R)³) / s` and
  `|tiltCoeff μ A V 2| ≤ (ε + 6 a (s/R)³) / s²` (`coeff_one_two_le_of_fading`). For a finite set
  `S`, a distance `d` on `S` with natural values, `0 ≤ B`, `0 ≤ N`, `0 ≤ θ < 1`, numbers `c q`
  with `|c q| ≤ B θ ^ d q`, and at most `N (k + 1) ^ p` points of `S` at each distance `k`:
  `|∑ c q| ≤ B N shellConst p θ`, where `shellConst p θ` is the sum of the series of
  `(k + 1) ^ p θ ^ k` (`abs_sum_le_of_shell_decay`). For a real function `f`, `0 ≤ t`, reals `K`,
  `C` and `0 < τ₀`: if `|f (s + τ) + f (s − τ) − 2 f s| ≤ K τ² + C τ³` for every `s` and every
  `0 < τ ≤ τ₀` with `|s| + τ ≤ t`, then `|f t + f (−t) − 2 f 0| ≤ K t²`
  (`abs_second_difference_le_of_local`).
* 1982, the excess energy of a box law. For `0 < κ`, `lo < hi`, a function `w` on `ℝ^(n+1)` that
  is differentiable at every point with a continuous derivative `w'`, every centre `c` and every
  number `m`: under the box law of `κ w` on the box of sides `[lo, hi]`, the mean of `w − m` is
  `((n + 1) − faceDefect lo hi κ w c) / (2 κ)` minus half the mean of `virialDefect w w' c m`
  (`integral_boxLaw_excess_energy`).
* 1986 to 1988, 1990, 1991, 1993, 1995, 1996, the covariance of a pickup with a distant term.
  `boxCov D lo hi Q φ V` is the covariance `E[φ V] − E[φ] E[V]` of the box means under the
  potential `Q`, and `boxBracket D lo hi Q φ V` is
  `E[φ V²] − 2 E[φ V] E[V] − E[φ] E[V²] + 2 E[φ] E[V]²`; the bracket is the covariance of `φ` with
  `V²` minus twice the mean of `V` times the covariance of `φ` with `V` (`boxBracket_eq_cov_sq`).
  On a box with `lo < hi`, for continuous `Q`, `φ`, `U₊`, `U₋`, `U₂` with `|φ| ≤ a` and
  `|U₊|, |U₋| ≤ b` on the box, `U₊ + U₋ = t U₂`, `0 ≤ t`, `2 ≤ R` and `R t b ≤ 1/4`: if the
  covariance of `φ` with `U₂` is at most `c₂` in absolute value, those with `U₊` and `U₋` at most
  `c₁` and those with their squares at most `c₃`, then the box mean of `φ` under `Q − t U₊` plus
  its box mean under `Q − t U₋` minus twice its box mean under `Q` is at most
  `t² (c₂ + c₃ + 2 b c₁) + 12 a / R³` in absolute value
  (`boxProbExpect_second_difference_of_cov_le`). For every compact connected simple Lie group
  there is a radius `r₀ > 0` such that, under the chart density of the ball of radius
  `j + (n + 1) + 1 + r_core` around a coarse site of a doubled torus, at an exterior and a coarse
  field that meet the hypotheses the statement lists (the sharpness `0 < a_ker ≤ 1 / (10¹⁷ d²)`,
  `0 < β`, the chart radius and the two radii of the collar under their caps, the plaquettes of
  the collar within `2 r_plaq` of the unit and the stapled paths of the active coarse links within
  `2 r_align` of the coarse field): a continuous pickup `Ψ_F` that reads the core ball, is
  `L_F`-Lipschitz in the chart coordinates of the core and is bounded by `b`, and a continuous
  pickup `Ψ_G` that reads the `j + 1` outermost shells and is `L_H`-Lipschitz in their chart
  coordinates, have `|boxCov chart Ψ_G Ψ_F| ≤ c` and `|boxBracket chart Ψ_G Ψ_F| ≤ 4 b c`, with
  `c = (L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ`, `κ = kappaStapledChart L a_ker β` and
  `ℓ_c = annulusCleanCrossConst L (a_ker β) β`
  (`concentricFatBall_cov_and_bracket_outer_core_le`). `chainSlopeConst κ ℓ 1 n` is
  `(ℓ / κ) θ ^ n` with `θ = sqrt (ℓ² / (ℓ² + κ²))` (`chainSlopeConst_one_eq`).
* 2001 to 2004, 2006, 2008, 2009, 2013, 2019, the second variation in a coarse link, with no size
  of the ball in the bound. If two coarse fields agree off one coarse link `ℓ₀`, the chart
  densities of a region at the two fields differ by the difference of the link actions of `ℓ₀` at
  its two values, read on the chart field (`regStapledChartNegLogDensity_change_at_link`). For
  unitary matrices `E s` with `E (s + τ) = E s * exp (τ X)` for all `s`, `τ`, and for `0 < τ` with
  `τ ‖X‖ ≤ 1/2`, there are matrices `A₊`, `A₋`, `A₂` with `E (s + τ) − E s = τ A₊`,
  `E (s − τ) − E s = τ A₋`, `A₊ + A₋ = τ A₂`, `‖A₊‖ ≤ 2 ‖X‖`, `‖A₋‖ ≤ 2 ‖X‖` and `‖A₂‖ ≤ 4 ‖X‖²`,
  in the Frobenius norm (`exp_curve_divided_differences`). For every compact connected simple Lie
  group there is a radius `r₀ > 0` such that, on the chart of the ball of a radius `M` around a
  coarse site `z₀` of a doubled torus, under the hypotheses on the exterior of the bullet before,
  held along a curve of coarse fields that moves the link `(z₀, μ)` alone with the matrix of that
  link `v₀ exp (s X)`, with `0 ≤ t` and `t ‖X‖ ≤ 1/2`: take a finite family of continuous bounded
  pickups, the pickup `i` reading the `jj i + 1` outermost shells with
  `M = jj i + (nn i + 1) + 1 + 1` and Lipschitz in the chart coordinates of those shells with a
  constant at most `Λ`, and at most `Nn (k + 1) ^ p` pickups with `nn i = k` for every `k`. Then
  the box mean of the sum of the pickups under the chart density at `t` plus its box mean at `−t`
  minus twice its box mean at `0` is at most
  `C_X ℓ_c (ℓ_c / κ) / κ * Λ / κ * Nn * shellConst p θ * t²` in absolute value, with
  `C_X = 60 |a| ‖X‖² + 240 d² |a|² ‖X‖²`, `a = a_ker β`, and `κ`, `ℓ_c`, `θ` as in the bullet
  before (`concentricBall_second_variation_along_oneParam_region_le`). The bound holds no radius
  of the ball, no number of pickups and no supremum of a pickup. The plaquette function of a fine
  plaquette at the chart field of an outer block is Lipschitz in the chart coordinates of the
  block with the constant `6 sqrt d`, on a box of radius `r` with
  `sqrt (blockFibreLieDim L) * r ≤ 1/16` (`plaquette_outerBlock_chart_lipschitz`), and the bound
  above holds with `Λ = 6 sqrt d` for the sum of the deficits `d − Re tr U_p` over a finite set of
  fine plaquettes, each with its three corner sites that carry its links in blocks at a distance
  between `M − jj p` and `M` from `z₀`
  (`concentricBall_second_variation_of_plaquetteDeficits_le`). At most `96 (2 R + 1) ^ 4` fine
  plaquettes have their base site in a block within the distance `R` of a coarse site
  (`card_plaquettes_blockDist_le`), and the bound holds with `Nn = 629856`, `p = 4` and
  `Λ = 6 sqrt d` for the sum of the deficits over all the fine plaquettes whose base site lies in
  a block at a distance between `4` and `M − 1` from `z₀`, a set that carries no hypothesis
  (`concentricBall_second_variation_of_farPlaquettes_le`).

The roots entered after those, on 2026-12-22 and on 2026-12-23 and on 2026-12-24 and on 2026-12-25
(2020 to 2593), from 2026-12-22 06:05:49 to 2026-12-25 11:43:32 at the offset −05:00 from UTC.
Each module's header states its statements with every hypothesis they take, and the table below
lists the modules. For each root, `timeline/ROOTS.tsv` gives the commit of the library that
entered it and the time of that commit; the second list below gives that time and the subject of
the module for each of these 574 roots. The first bullets cite statements of these roots on the
first rung of SU(2), in the notation of the bullets on the roots 1978 to 2019: the slice is
`fun _ : Fin 3 ↦ 2 * 2`, the weight of the slice is `spatW SU2Group (wilsonP χ β) V`, `q` is its
integral over the slice, and the window is `32956/100000 ≤ β ≤ 32957/100000`. The bullets after
them cite statements of later roots on the link force of SU(2) in four dimensions: there `N` is a
periodic box, `Ex β N` is `ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N`, the mean under
Wilson's weight at the coupling `β`, and `χ` is `charPlaq SU2Group su2FundRep`. The bullets before
the last, from the one on the roots 2371 and 2374 on, cite statements on the second input of the
end theorem of root 1594.

* 2059, 2077, the first rung from the trace of one step. If for every `β` of the window the
  integral over the slice of the weight of the slice times the layer on the diagonal,
  `layerOf SU2Group (fun _ ↦ 2 * 2) (wilsonP χ β) V V`, is at most `1354/1000` times `vacLevel`
  times `halfTotal`, the first rung of SU(2) from the start `1/10` holds
  (`su2_first_rung_from_tenth_of_trace8_number`).
* 2075, the trace of one step in two parts. On every slice the layer on the diagonal is its vacuum
  level times the sum of `halfLayer t V`, the part of the spins zero and one half with
  `t = spinLevel 1 β`, and `hiLayer β V`, the part with a spin from one on a link
  (`layerOf_diag_eq`); `hiLayer β V` is the sum over the sets `B` of links that are not empty of
  the terms `hiTerm β V B` (`hiLayer_eq_sum`).
* 2080, the part of the spins zero and one half. On the slice of side four at the window the
  integral of `halfLayer (spinLevel 1 β) V` against the weight of the slice is at most
  `131656/100000` times `q` (`halfLayer_side_four_window_le8`).
* 2084, 2089, 2094, the part with a spin from one. If for every `β` of the window the integral of
  `hiLayer β V` against the weight of the slice is at most `377/10000` times `q`, the first rung
  holds (`su2_first_rung_from_tenth_of_hiLayer_number`); the same holds with `hiLayerJ β V`, the
  part cut at the spin three, and `373/10000` (`su2_first_rung_from_tenth_of_hiLayerJ_number`). On
  every slice and for every injective rank `ρ` of the links, the integral of `hiLayerJ β V`
  against the weight is `cJ β 2` times the sum over the links `e` of the integrals of
  `oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V`, plus the sum over the links of the
  integrals of `oneJ β e V`, plus the sum over the pairs `ρ e < ρ e'` of the integrals of
  `pairJ ρ β e e' V` (`integral_hiLayerJ_split`).
* 2070, 2076, 2079, 2081, 2083, 2097, the layer with the spin one at one link. `oneLayer t e T V`
  is the integral over the gauge members of the sites of the square of the bond of the link `e`
  less one, times the product over the links `f` of `T` of one plus `2 t` times the bond of `f`;
  `oneLayerAll t e V` is `oneLayer` with `T` all the links but `e`. On every slice its integral
  against the weight is at most `4/9 t⁴` times a sum of three products of two series over the
  numbers of the walks with no backtracking through `e`, times a ceiling of the integral of the
  part of the spins zero and one half (`sq_sub_one_two_ends_le`, `wmean_oneLayer_le_counts`). On
  the slice of side four at the window, for every link `e`, the integral of
  `oneLayerAll (spinLevel 1 β) e V` against the weight is at most `11211/10000000` times `q`
  (`oneLayer_side_four_window_le`), and the integral of the sum over the 192 links `e` of
  `3 * spinLevel 2 β * oneLayerAll (spinLevel 1 β) e V` is at most `1139/100000` times `q`
  (`lead_side_four_window_le`).
* 2101, the first rung from the leading sum and the sums after it. On the slice of side four, for
  an injective rank `ρ` of the links: if for every `β` of the window the sum over the links `e` of
  the integrals of `oneJ β e V`, plus the sum over the pairs `ρ e < ρ e'` of the integrals of
  `pairJ ρ β e e' V`, against the weight of the slice, is at most `191/10000` times the sum of the
  integrals of `halfLayer (spinLevel 1 β) V` and of `hiLayerJ β V` against that weight, the first
  rung of SU(2) from the start `1/10` holds (`su2_first_rung_from_tenth_of_rest`). The module
  imports the roots 2094 and 2097: the split, and the ceiling `1139/100000` of its first sum
  (`lead_family_eq`, `lead_side_four_window_le`).
* 2125, the spin of a link at both its ends. A family of bonds with two different sites at every
  index has an index for the link; the other indices at the two ends of the link carry factors
  `s i · X`, and none of them has an end at both ends. With `sP k` the polynomial of the spin
  `k/2` at the link, and `n`, `n'` the numbers of those indices at the far end and at the base,
  `(n + m + 4)(n' + m + 4)` times the integral over the gauge members with `sP (m + 2)` at the
  link, plus `(n − m)(n' − m)` times the integral with `sP m`, is four times the sum over an index
  `i` at the far end and an index `j` at the base of `s i · s j` times the integral with
  `sP (m + 1)` at the link and a bond from the other site of `i` to the other site of `j` through
  the link (`spin_both`). If moreover the `s i` at one end are not negative and every index but
  the link carries a sum of the polynomials of the spins with coefficients that are not negative,
  then with fewer than `k` indices at that end the integral with `sP k` is zero (`spin_vanish`,
  `spin_vanish_base`). For a family of factors `2 t i · X` with `t i ≥ 0` that does not hold the
  link, under the conditions `Peelable` (two different sites at every index, no index with an end
  at both ends of the link, and for `i` at the far end and `j` at the base an index `θ i j` off
  the family and other than the link, with the coefficient `1/2`, that carries the bond through
  the link from the other site of `i` to the other site of `j`, those two sites different) and for
  a pairing `θ` that is injective on all pairs of indices, the integral with the character of the
  spin `k/2` at the link is at most `(2^k/(k+1)!)²` times the sum over `k` successive choices of
  an index at each end of the product of their coefficients `t` times the integral of the family
  left with the `k` bonds through the link (`spinF_le_peel`).
* 2328, the fourth cumulant of the link force. For a link `e` of a box `N` with `2 ≤ N μ` at every
  `μ`: `stapleSum e U` is the sum of `χ` over the six plaquettes on `e`, `linkForce e U` is minus
  `stapleSum e` at `U` with the link `e` multiplied by `su2DiagRot (π / 2)`, `stapleMean β e` and
  `stapleVariance β e` are the mean and the variance of `stapleSum e U` under `Ex β N`, and
  `forceCumulant4 β e` is the mean of `linkForce e U ^ 4` less three times the square of the mean
  of `linkForce e U ^ 2`. At every real `β`,
  `β ^ 3 * forceCumulant4 β e = 3 * β * stapleVariance β e - 3 * stapleMean β e`
  (`force_fourth_cumulant`). If also `N e.2 = 2 * m` with `2 ≤ m`, and `0 < β`, then
  `-36 ≤ β ^ 3 * forceCumulant4 β e` and `β ^ 3 * forceCumulant4 β e ≤ -36 + forceConstant / β`
  (`force_fourth_cumulant_bounds`), with `forceConstant` equal to
  `108 * momentTwo + 18 * momentOne`, `momentOne` to `3 / Real.exp 1 * (9 / 4)` and `momentTwo` to
  `(4 / Real.exp 1) ^ 2 * 4`.
* 2348, the link force with three plaquette energies. On the cubic box of side `M` (`N` is
  `cube4 M`): `mark β q U` is `β` times the defect `2 - χ` of the plaquette `q` less the mean of
  that, `cum4 β p q t u` is the fourth cumulant of four such centred energies, and
  `forceCum4 β e q t u` is the connected four-point function of `β * linkForce e U ^ 2` less its
  mean with `mark β q`, `mark β t` and `mark β u`: the mean of the product of the four, less the
  three products of the mean of two of them with the mean of the other two. For `2 ≤ M`, every
  real `β`, a link `e` and three plaquettes `q`, `t`, `u` outside `linkStaplePlaquettes N e`:
  `β * forceCum4 β e q t u = -∑ p ∈ linkStaplePlaquettes N e, cum4 β p q t u`
  (`beta_mul_forceCum4`). For `M = 2 * m` with `2 ≤ m`, `2 ≤ T`, `16 * T ^ 36 ≤ M` and
  `(T : ℝ) ^ 300 ≤ β`, a site `z`, a direction `μ₀`, a lattice position `y` with
  `infNormZ4 y + 1 ≤ 2 * (4 * T)` and three faces `a₂`, `a₃`, `a₄` with positions in
  `boxZ4 (2 * (4 * T))` whose plaquettes `liftFace z a₂`, `liftFace z a₃`, `liftFace z a₄` are
  outside `linkStaplePlaquettes N (atSite z y, μ₀)`: `T` times the square of the sum of
  `β * forceCum4 β (atSite z y, μ₀) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄)` and of
  `quad (starFace y μ₀ a) a₂ a₃ a₄` summed over `a : {ν : Fin 4 // ν ≠ μ₀} × Bool`, the six faces
  of the link, is at most `9216 * quadPrice` (`star_quad_window`).
* 2371 and 2374, the end theorem with annulus moment bounds. `CoverAnnulusOrdersLayer2AHyp` is the
  second input `CoverSpanningCutSetLayer2AHyp` of the end theorem with annulus moment bounds in
  the place of its exponential moment clause. `complete_of_cold_schedule_and_annulus_orders` takes
  one cold schedule `ColdSchedule` of a simply connected group with a faithful carrier, that
  bundle along the two-loop schedule of the cold schedule, and the tower statement
  `FreeBaseTowerClassLayer3BAtScheduleLimitHyp`, and concludes that the three structures
  `GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` are
  inhabited. The three inputs are hypotheses of it.
* 2354, 2391 and 2408, the two-point clause of the second input from one statement on two levels.
  `torusPair` is the two-point function of the rescaled cube field at the cells of a pair of
  points at a level of the schedule. `TwoPointCarry` reads: there are windows `t j`, monotone and
  unbounded with `(t j) ^ 300 ≤ β j` from a level on, and errors `η j` that tend to zero, such
  that from a level `j` on, at all but finitely many levels `m`, at every pair of points whose
  cells at the spacing of the level `j` are between `t j` and `8 * t j - 1` apart, `torusPair` at
  the level `m` differs from `torusPair` at the level `j` by at most `η j` times the absolute
  value of the latter. The law of the pair at the scale of the lattice is a theorem for SU(2):
  `su2_cube_pair_law` (root 2354) gives the covariance of two cube fields at a lattice
  displacement `x` in a window, times the square of the coupling and the eighth power of the
  length of `x`, within any `ε` of `1 / (16 * π ^ 4)`. For SU(2) in the fundamental
  representation, along couplings with `log (1 / a m) / β m` tending to the reciprocal of the
  one-loop slope, `su2_two_point_clause_of_carry` (root 2391) concludes the two-point clause of
  `CoverSpanningCutSetLayer2AHyp`, with the constant of the clause, from `TwoPointCarry`. For
  every compact group and every faithful carrier, `two_point_clause_of_law_and_carry` (root 2408)
  concludes the clause from `TwoPointLawAndCarry`: the law at the scale of the lattice with the
  constant `N / (12 π⁴ d²)` and the carry. `TwoPointCarry` is a hypothesis of these statements; no
  statement of the folder concludes it.
* 2416 and 2418, the four-point conjunct from a carry, and the end theorem of every group on the
  law of the pair and the carry. `FourPointCarry` (root 2416) is stated in the words of
  `TwoPointCarry` for the four-point function of the cube field: windows `t j`, monotone and
  unbounded with `(t j) ^ 10200 ≤ β j` from a level on, errors `η j` that tend to zero, and four
  points whose six pairwise cell gaps at the level `j` are between `t j` and `8 * t j - 1`. For
  SU(2) in the fundamental representation it gives the four-point conjunct of
  `CoverSpanningCutSetLayer2AHyp` (`su2_hUrs_of_carry`), and the bundle
  `CoverTwoAndFourPointCarryLayer2AHyp`, with the two carries in the places of the two-point
  clause and of the four-point conjunct, gives `CoverSpanningCutSetLayer2AHyp`
  (`su2_coverSpanningCutSetLayer2AHyp_of_two_carries`). `complete_of_cold_schedule_law_and_carry`
  (root 2418) takes, for a simply connected compact simple Lie group whose datum has a faithful
  carrier, one cold schedule `ColdSchedule`, the bundle `CoverTwoPointLawAndCarryLayer2AHyp` of
  root 2408 along the two-loop schedule of the cold schedule (the second input with the law of the
  two-point function at a window of lattice distances and its carry in the place of the two-point
  clause), and the tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp`, and concludes
  that the three structures `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
  `ClayCompleteFaithfulYangMills4D` are inhabited;
  `complete_of_cold_schedule_annulus_orders_law_and_carry` is the same with annulus moment bounds
  in the place of the exponential moment clause. The inputs are hypotheses of these statements,
  and so are the two carries.
* 2433, 2435 and 2439, the end theorem of SU(2) on the two carries, the carry from a step over one
  rung, and the carry over a fixed number of rungs within the reach of the law.
  `su2_complete_of_cold_schedule_and_two_carries` (root 2433) takes one cold schedule
  `ColdSchedule` of the carrier of SU(2), the bundle `CoverTwoAndFourPointCarryLayer2AHyp` of root
  2416 along its two-loop schedule and the tower statement
  `FreeBaseTowerClassLayer3BAtScheduleLimitHyp`, and concludes that the three structures
  `GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` are
  inhabited for SU(2); the inputs are hypotheses of it. `twoPointCarry_of_rungSteps` (root 2435)
  concludes `TwoPointCarry` from `TwoPointRungSteps`: at every rung above a level and at every
  pair of points of the window of that level, `torusPair` at the next rung differs from
  `torusPair` at the rung by at most an error times the absolute value of the latter, with errors
  whose sums above the level tend to zero as the level grows;
  `twoPointCarry_of_scaling_violation_steps_twoLoop` takes the errors
  `C / (β m * sqrt (β m)) + B * (1 / 2) ^ (m - j) / (t j) ^ 2` along a two-loop schedule whose
  first coupling is at least twice the one-loop slope and whose corrections are at least minus
  that slope. The step is a hypothesis of these statements. `no_carry_of_law_at_every_distance`
  (root 2435) is a control: a law of the pair with one constant at every lattice distance, at
  couplings that tend to infinity, excludes the carry. `su2_carry_over_rungs_within_reach` (root
  2439) takes no hypothesis on Wilson's law: for SU(2), every fixed `k` and every `ε > 0`, there
  is a threshold such that from a level `j` on, at every pair of points whose cells at the level
  `j` are at least the threshold apart and which is within the reach of the law of root 2354 at
  the levels `j` and `j + k` (`PairInReach`: the 300th power of the largest coordinate of the gap
  of the cells is at most the coupling of the level, and 16 times its 36th power is at most the
  side of the torus), `torusPair` at the level `j + k` differs from `torusPair` at the level `j`
  by at most `ε` times the absolute value of the latter, along couplings that are positive from a
  level on with `β j / β (j + k)` tending to one. `TwoPointCarry` asks that comparison at all
  later levels; at the levels beyond the reach it is a hypothesis.
* 2443, 2444, 2453 and 2454, cold boxes at unbounded couplings from chains of the hierarchy.
  `unboundedCold_of_coldChains` (root 2443) concludes `UnboundedCold` of the swap defect from cold
  chains `ColdChainAt` at unbounded settings: a free number of zooms of the hierarchy (`levelSet`,
  `levelFun`, `levelDefect`), a lower bound of the curvature along the move at the levels of the
  chain, on the boxes of the chain and nowhere else, and a cold level at its end; the bound of the
  curvature is a hypothesis. `completeTheory_of_coldChains_and_sandwich` (root 2444) is piece 16
  of the master assembly with its first hypothesis from such chains; the chains and the sandwich
  are hypotheses of it. `abs_conv4_sub_one_le` (root 2453) takes no hypothesis on Wilson's law:
  for a continuous function of Haar mean one on a compact group, the convolution of two copies of
  its convolution square is within the square of the integral of the square of its difference from
  one of the constant one; `abs_swapDefect4D_convLog_le` and `coldChainAt_of_zoomSq` read the cold
  end of a chain from that number. Root 2453 gives no cold box of SU(2) by itself.
  `unboundedCold_of_coldFactorChains` (root 2454) takes chains with a factor for each level
  (`ColdFactorChainAt`), from a shift along the move that is at least minus a constant times the
  comparison; the bound of the shift is a hypothesis.
* 2442, 2451 and 2452, the second premise of SU(2) from the split of the excess variance, the
  carry of the two-point function and six limits with the stress field. `momentClause_of_split`
  (root 2442) gives the moment clause of the second premise from a lower bound of the excess
  conditional variance of the core box at one reference outside field of each rung, a comparison
  of the tilted conditional variances at two outside fields on the spanning event, and a bound of
  the interior oscillation; the three are hypotheses. `exists_fourPointClause_of_stress_limits`
  (root 2451) gives the four-point conjunct from six limits along the rungs: the four reflected
  pairings of two smeared cube fields, the reflected pairing of the smeared stress field and the
  third cumulant of the reflected pair with it, with one strict inequality between the limits; the
  limits are hypotheses. `su2_axis_stress_third` (root 2451) is a statement at the scale of the
  lattice with no hypothesis on Wilson's law: on its window, for three positions of the time axis
  at which `stressKernel` times the fourth power of the product of the three differences is at
  least `stressFloor`, the cube of the coupling times the third cumulant of the cube fields at two
  of the positions and the stress field at the third is at least `stressFloor` over twice that
  fourth power. `su2_complete_of_cold_schedule_split_carry_and_stress_limits` (root 2452) takes
  one cold schedule of the carrier of SU(2), the bundle
  `CoverSplitVarianceCarryAndStressLimitsLayer2AHyp` at that schedule and the tower statement, and
  concludes that the three structures `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
  `ClayCompleteFaithfulYangMills4D` are inhabited for SU(2); the six members of the bundle, the
  cold schedule and the tower statement are hypotheses of it.
* 2460, 2462, 2463, 2464, 2471 and 2472, the two-point clause of SU(2) and four of the six limits
  from one step of the two-point function. `TwoPointStepsBeyondReach` (root 2460) asks the step of
  the two-point function `torusPair` of the cube field over one rung, with errors whose sums from
  a level tend to zero, at the rungs where the pair is not within the reach of the law of the pair
  (`PairInReach`) and at no other rung; within the reach the comparison of two levels a free
  number of rungs apart is proved (`two_levels_within_reach`).
  `su2_twoPointCarry_of_steps_beyond_reach_twoLoop` (root 2460) concludes the carry
  `TwoPointCarry` of root 2391 from it. `su2_twoPoint_tendsto_of_steps_beyond_reach` and
  `su2_twoPoint_limit_law_of_steps_beyond_reach` (root 2462): under the steps the two-point
  function has a limit over all the rungs at every pair of the windows, with no subsequence taken,
  and the limit obeys the law of the pair.
  `su2_twoPointCarry_of_scaling_violation_steps_beyond_reach_twoLoop` (root 2464) concludes the
  carry from one inequality with two constants at the rungs beyond the reach.
  `su2_rungPairing_tendsto_of_steps_beyond_reach` (root 2471): under the steps, the reflected
  pairing `rungPairing` of the smeared cube fields of two symbols of small support at positive
  times has a limit along the rungs (`rungPairing_eq_integral`,
  `tendsto_integral_mul_of_bounded_on_support`), so `StressThreePointLimits` of root 2452 follows
  from the steps and `StressTwoLimitsAtSmallSupports`, the two limits of the stress field with one
  inequality (`su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop`). The end theorems
  `su2_complete_of_cold_schedule_steps_and_four_point_carry`,
  `su2_complete_of_cold_schedule_split_steps_and_stress_limits` (root 2463) and
  `su2_complete_of_cold_schedule_split_steps_and_two_stress_limits` (root 2472) take one cold
  schedule of the carrier of SU(2), a bundle of the second input with the steps as its member on
  the two-point function, and the tower statement. The steps, the other members of the bundles,
  the cold schedule and the tower statement are hypotheses: no statement of the folder concludes
  them.
* 2485, 2497, 2529, 2535, 2538, 2581 and 2584, the second mirror and the rotation invariance at
  two points. `second_mirror` (root 2485): for every compact group, every continuous unitary
  representation, every `β ≥ 0` and all sides, in the box crossed through time and length the mean
  of `F(θU) · F(U)` is not negative for every continuous `F` that looks only at the side where the
  time is ahead of the length (`θ` exchanges time and length). `endless_world`,
  `no_direction_is_time`, `endless_second_mirror` (root 2485): with `β ≥ 0` and one box whose
  comparison `A(β; 2n)` is at most `1/10`, the means of every bounded continuous function of the
  links of a cube have a limit along the boxes doubled again and again, the same limit along the
  crossed boxes and after every exchange of the four directions, and the limit of the means of
  `Φ(θW) · Φ(W)` is not negative for `Φ` on the side where the time is ahead.
  `second_mirror_along_cold_schedule`, `tendsto_schedule_loss` (root 2497): along a cold schedule
  (`ColdSchedule`), at a rung `m ≥ 1` whose torus is `K(m) ≥ m` doublings larger than its cold
  box, the mean of `F(θU) · F(U)` is at least `−(18/5) B² √((2/19) (19/160)^(2^K(m)))` for
  continuous `F` of size at most `B` on that side in a corner below a quarter of the side, and
  that loss times the `m`-th power of any number tends to zero. `levels_of_mirrorPositive` (root
  2529): a real function of a time and a length that is positive in the mirror of the time, even
  in the length, continuous at positive times and bounded on the axis away from the time zero is
  the integral of `e^{−ωt + iqx}` against an s-finite measure on energies `ω ≥ 0` and momenta `q`.
  `o4_invariant_of_two_mirrors` (root 2538): a real function of one separation of the
  four-dimensional space that is continuous away from the origin, unchanged by the permutations
  and the changes of sign of the axes, positive in the mirror of the time and in the mirror that
  exchanges the time and the first length, and at most `C (1 + |v|⁻⁸)` (`TwoMirrorPositive`), is
  unchanged by every element of `O(4)`. `two_point_clause_of_annulus_orders_and_coarse_law` (root
  2581): along a cold schedule with `m ≤ K m`, from the moment bounds of the annulus and the law
  of the two-point functions near the axis (the first and the third clause of
  `CoverAnnulusOrdersLayer2AHyp`), every limit of the two-point functions of the rungs along a
  subsequence is unchanged by `O(4)` (`InvariantLimits` at two points), and with the common
  modulus of the two-point functions on the shells (`ShellModulus`) the kernel clause of the
  midpoint statement holds at two points. `complete_of_cold_schedule_and_productBound_from_three`
  (root 2584): for a simply connected group with a faithful defining representation,
  `GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` are
  inhabited from one cold schedule with `m ≤ K m`, the bundle
  `CoverProductBoundFromThreeLayer2AHyp` (the moment bounds, the law of the two-point function,
  the lower bound of the four-point function, the product bound of the correlators from three
  points on with one exponent `4 ≤ s < 5`, the common modulus from two points on) and the tower
  statement `FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp`. The cold schedule, the bundle
  and the tower statement are hypotheses.
* 2496, 2498, 2506, 2518, 2519, 2525, 2526, 2532, 2533, 2540, 2541, 2549, 2551, 2552, 2558, 2559,
  2565 and 2585, the four-point conjunct of SU(2) from the scale of the lattice to the rungs.
  `su2_lattice_excess` (root 2518): for Wilson's weight of SU(2) in the fundamental representation
  there is `T₀` such that for `t ≥ T₀` and `T ≥ t`, on an even side `2m` with `m ≥ 2` that is at
  least `16 T³⁶`, at `β ≥ T³⁰⁰`, with
  `3 tripleCost 1 6 1 1 ((2t − 1) t (3t − 1))⁴ ≤ 4 stressFloor T³`, at every site: `β²` times the
  covariance of the stress cubes at the positions `1 − t` and `t` of the axis of time is positive,
  and that number times (`cubePairConst² / (3t − 1)¹⁶` plus the two products of `β²` times the
  covariances of the cube fields at the positions `1 − t`, `t`, `1 − 2t`, `2t`) is at most the
  square of `β³` times the third cumulant of the cube fields at `1 − t`, `1 − 2t` with the stress
  cube at `t`: the inequality of the conjunct at a fixed number of lattice steps.
  `wCum3_through_ladder` (root 2498): for every compact group, every continuous plaquette
  function, every coupling, every ladder of block steps and three continuous functions of the
  finest field, the third cumulant under Wilson's mean is the third cumulant of the three pinned
  blocks under the coarsest weight plus the coarsest mean of the conditional third cumulant plus
  three covariances of a conditional covariance with a pinned block.
  `su2_coverAnnulusOrdersLayer2AHyp_of_twoPointSteps_with_stress_axis_steps_twoLoop` (root 2585):
  for SU(2) in the fundamental representation (`c_R = 4`, dimension 3) along a faithful schedule
  of two loops with first coupling at least twice the slope of one loop and corrections at least
  minus that slope that tend to zero, the moment bounds of the annulus mean, the midpoint clause
  and `TwoPointStepsWithStressAxisSteps` give the second premise `CoverAnnulusOrdersLayer2AHyp`;
  `TwoPointStepsWithStressAxisSteps` asks window sizes `t j`, monotone and unbounded, with
  `(t j)¹⁵⁰⁰ ≤ β j` from a level on, errors `e j m ≥ 0` with partial sums at most `σ j → 0`, from
  a level on the step of the two-point function `torusPair` over one rung at the pairs of the
  window that are beyond the reach of its law, and at infinitely many levels the steps over one
  rung, up to factors `λ j m > 0`, of the pairing of the smeared stress field of the cell of the
  axis at the time `t j − 1` and of the third cumulant of the reflected pair at the times
  `t j − 1`, `2 t j − 1` with it; the four pairings of the cube field of roots 2559 and 2565
  follow from the two-point function (`pairingCarried_axis_of_torusPair`,
  `stressExcessSmearedAxisCarry_of_carryWithStress`).
* 2494, 2501, 2504, 2517, 2521, 2522, 2523, 2530, 2542, 2577, 2580 and 2582, the laws of three
  composite fields of SU(2) at the scale of the lattice, and the tensor law of the stress row at
  the second order. For Wilson's weight of SU(2) with the character of the fundamental
  representation on a cubic torus of the even side `M = 2m` with `m ≥ 2`: for every `ε > 0` there
  is `T₀` such that for every `t ≥ T₀` with `16 t³⁶ ≤ M` and `t³⁰⁰ ≤ β`, every site `z` and every
  displacement `x` with `t ≤ |x|_∞ ≤ 8t − 1`, the number `|x|⁸ β²` times the covariance of the
  fields at `z` and `z + x` is within `ε` of `−1/(4π⁴)` for the pseudoscalar field
  `plaqDualPseudoscalarField` (`su2_pseudoscalar_pair_law`, root 2523), within `ε` of
  `offLimit x = 3 (|x|⁴ − 2 |x|² (x₀² + x₁²) + 8 x₀² x₁²) / (8π⁴ |x|⁴)` for the component `(0, 1)`
  of the stress field `plaqStressTensorField` (`su2_offdiag_pair_law`, root 2523), and within `ε`
  of `diffLimit x = 3 (256 (x₀² x₃² + x₁² x₂²) − 32 ((x₀² + x₃²)² + (x₁² + x₂²)²)) / (π⁴ |x|⁴)`
  for the difference `ivfsWeylCurvDiff` of the curvature components `(0 1 2 3)` and `(0 2 3 1)`
  (`su2_curvDiff_pair_law`, root 2542). Under the same conditions on `M`, `m`, `t`, `β`, `z` and
  `x`, each with a `T₀` of its own, that number is at most `−1/(8π⁴)` for the pseudoscalar field
  (`su2_pseudoscalar_pair_neg`, root 2523), and for `x` in the cone `15 |x|² ≤ 16 x₀²` it is at
  most `−3/(32π⁴)` for the stress component (`su2_offdiag_pair_cone`, root 2523) and at most
  `−48/π⁴` for the difference (`su2_curvDiff_pair_cone`, root 2542). Roots 2494, 2501, 2504, 2517,
  2521 and 2522 hold the chain behind the three laws: the bilinear curvature of SU(2) as the dot
  product of the Pauli readings of its two plaquettes, the Wick estimate for four signed currents
  of two colours in an axial chart, the corner bilinears of the unit cube as pairs of signed
  currents, the pair of two corner bilinears in one chart with the lattice projection, the pair of
  two words of corner bilinears with its kernel, and its scale on the power window.
  `su2_pseudoscalar_floor_of_carry` and `su2_offdiag_floor_of_carry` (root 2530): for a group
  datum of SU(2) and a faithful carrier of it whose two plaquette functions are the character of
  the fundamental representation, along the spacings and the sides of a two-loop schedule of a
  positive length with any couplings, if the pair of the field at the rungs has the carry
  `PairCarry` with a factor `θ > 0` (for the stress pair at the gaps in the cone
  `15 |n|² ≤ 16 n₀²`), there are a time-positive test function and a number `c > 0` such that at
  all large rungs `m` the number `c` is at most minus the pair of the rung `m` at every pair of
  points of the support of the reflected pair of the test function. `plaqStressTensorFieldCov`
  (root 2577) is `stressDiagSign μ ν` times `plaqStressTensorField`, the lattice stress field with
  the sign of its four diagonal components changed; root 2582 holds, for a carrier of the gauge
  group on a cubic torus of a positive side and a continuous observable `O`, that raising the
  weight of the planes through the axis `0` and lowering that of the others moves the expectation
  of `O` by minus `2 s 1` times the expectation of the sum over the torus of the component `0 0`
  of that field times `O`, `s` the plaquette function of the carrier
  (`hasDerivAt_anisoWilsonExpect4D_cube4_stressCov00`). `rowSecondOrder_turn_entry_iff` (root
  2580): for all real `z_d`, `z_o` and every real function `q` of a matrix, with
  `rowSecondOrder z_d z_o q A` the matrix whose diagonal entries are `z_d` times those of
  `secondOrderAsDefined A` plus `q A` and whose other entries are `z_o` times those of
  `secondOrderAsDefined A` (the limit over `t²` of `plaqStressTensorField` of SU(2) at the
  constant fields of one colour with the potential `t A` as `t` tends to zero, on a torus of a
  side at least `2`: `tendsto_plaqStressTensorField_matrix`, root 2579), the entry `(1, 2)` of
  `rowSecondOrder z_d z_o q (turn34 * pot13 * turn34ᵀ)` equals the entry `(1, 2)` of
  `turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ` if and only if `z_o = −z_d`, where `turn34`
  is the rotation by the angle with the cosine `3/5` in the plane of the axes `1` and `2` and
  `pot13` the matrix with the one entry `1` at `(1, 3)`. `exists_turn_rowSecondOrder_ne_of_pos`
  (root 2580): for `0 < z_d`, `0 < z_o` and every `q` there are matrices `R` and `A` with
  `Rᵀ * R = 1`, `R * Rᵀ = 1` and
  `rowSecondOrder z_d z_o q (R * A * Rᵀ) ≠ R * rowSecondOrder z_d z_o q A * Rᵀ`.
  `rowSecondOrder_neg_turns` (root 2580): for every real `z`, every `q` with
  `q (R * A * Rᵀ) = q A` at all `A` and all `R` with `Rᵀ * R = 1` and `R * Rᵀ = 1`, and every such
  `R` and every `A`, `rowSecondOrder (−z) z q (R * A * Rᵀ) = R * rowSecondOrder (−z) z q A * Rᵀ`.
* The first rung at this commit. `su2_first_rung_from_tenth` (root 2404) takes no hypothesis. It
  states: the coupling `carrierTwoLoopStep F (1 / 10)` of the two-loop step from `1/10`, for the
  carrier `F` of SU(2), is a cold coupling (`ColdCoupling`), and there is a positive `M₁` such
  that for every `M ≥ M₁` the swap defect at `1/10` on the side `M` is at most `1/700` and the
  swap defect at that step on the side `2 * M` is at most the swap defect at `1/10` on the side
  `M` plus `1/700`. Its probe was run on 2026-12-23 and names the three standard axioms alone
  (propext, Classical.choice, Quot.sound); its forged claim was refused by the kernel on
  2026-12-24.

The day and the time of entry (offset −05:00) and the subject of each root from 2020 to 2593:

* 2020, 2026-12-22 06:05:49: the second moment of a walk of SU(2) that may repeat the links off
  its free set.
* 2021, 2026-12-22 06:19:00: the second difference of a box mean in a frame that moves with the
  parameter.
* 2022, 2026-12-22 06:29:02: the first variation of a function with second differences bounded by
  a form.
* 2023, 2026-12-22 07:14:31: the Haar moments of products of linear forms on SU(2) up to the sixth
  order.
* 2024, 2026-12-22 07:19:32: the covariance of a product with a walk of SU(2) through free links
  on the slice, and the lower end of the second moment of a walk.
* 2025, 2026-12-22 07:22:21: second differences of the matrix exponential and of plaquette words.
* 2026, 2026-12-22 07:26:14: the square mean of a kernel of positive type is at most the square of
  the mean of its diagonal.
* 2027, 2026-12-22 07:29:46: the characters of the closed walks are eigenfunctions of the layer of
  SU(2).
* 2028, 2026-12-22 07:40:25: second differences of a plaquette term of the chart field at one and
  at two backgrounds.
* 2029, 2026-12-22 07:50:26: closed walks with no backtracking on the torus of side four.
* 2030, 2026-12-22 07:57:57: the Haar integral of a product of characters on SU(2), with an open
  or a closed bond, by its first factor.
* 2031, 2026-12-22 08:01:54: mixed differences bounded by the geometric mean of the forms, and
  terms with no linear part.
* 2032, 2026-12-22 08:04:58: the characters of closed walks are orthonormal, and the layer less
  their terms is of positive type.
* 2033, 2026-12-22 08:11:32: a bond of SU(2) followed through the gauge members of the sites of
  the slice, one site at a time.
* 2034, 2026-12-22 08:19:42: closed trails of a length are at most the closed walks with no
  backtracking over twice the length.
* 2035, 2026-12-22 08:25:45: second differences of the Wilson action of the chart field at one and
  at two backgrounds.
* 2036, 2026-12-22 08:34:52: the spin one half part of the trace of one step of the layer of SU(2)
  under the law of the slice.
* 2037, 2026-12-22 08:40:24: jets of finite differences in a ring with a multiplier bound and a
  norm, and their products.
* 2038, 2026-12-22 08:49:40: entries of the sum of squares from the covariance rules of SU(2) on
  the slice.
* 2039, 2026-12-22 08:52:44: the multiplier bound one on the unitary matrices, and the jets of a
  link at several backgrounds.
* 2040, 2026-12-22 08:57:12: the exponent of the spin one half part of the trace as a sum over
  rooted closed trails, and its bound by the numbers of closed walks.
* 2041, 2026-12-22 09:02:48: the first rung of SU(2) at the bar 49/2000, by eight stages of the
  chain of root 1994.
* 2042, 2026-12-22 09:06:14: the second difference over three backgrounds of a plaquette term of
  the chart field.
* 2043, 2026-12-22 09:09:36: walks from a site by a list of moves, and their codes on the torus of
  side four.
* 2044, 2026-12-22 09:33:43: the exponent of the spin one half part of the trace with a family of
  closed trails at the covered lengths.
* 2045, 2026-12-22 09:38:00: the cycles of the lengths four and six on the torus of side four, as
  walks with their free links.
* 2046, 2026-12-22 09:46:14: jets of the stapled path and its differences at one, two and three
  backgrounds.
* 2047, 2026-12-22 09:50:58: ceilings of the entries of the pairs of the cycles of the lengths
  four and six.
* 2048, 2026-12-22 09:58:27: the error of the share of a rung in a moving frame, from covariances
  on the box.
* 2049, 2026-12-22 10:07:25: the number of the exponent of the spin one half part of the trace on
  the slice of side four, at the window of the first rung.
* 2050, 2026-12-22 10:11:28: every closed trail of four steps on the torus of side four is a
  square or a line, every one of six steps is a cycle of the family, and the ceilings of their
  second moments.
* 2051, 2026-12-22 10:15:14: the error of the share with changes of mean zero, and covariances of
  sums of local terms on a box.
* 2052, 2026-12-22 10:30:43: the spin one half part of the trace of one step on the slice of side
  four, at the window of the first rung, is at most a number.
* 2053, 2026-12-22 10:54:52: the sum over the pairs of the cycles of the lengths four and six, by
  the translations of the torus.
* 2054, 2026-12-22 11:02:20: the dial derivative of the free energy of a box, and its second
  difference over three energies is affine in the dial.
* 2055, 2026-12-22 11:04:40: the floor of the weighted second moments of the cycles of the lengths
  four and six.
* 2056, 2026-12-22 11:24:29: the Haar integral of a product of characters on SU(2) by its first
  factor, at every number of factors.
* 2057, 2026-12-22 11:36:12: the share of a rung in the dial for three families of potentials on
  one box.
* 2058, 2026-12-22 11:47:51: a family of bonds of SU(2) followed through the gauge members of the
  sites of the slice, at every number of ends at a site.
* 2059, 2026-12-22 11:51:30: the centred condition of the first rung from the trace of one step,
  the pairs and the floor of an index set.
* 2060, 2026-12-22 11:53:41: the dilation of a box, and the law in the dial of the free energies
  with no derivative.
* 2061, 2026-12-22 11:58:16: the cycles of the length eight on the torus of side four, as walks
  with their free links.
* 2062, 2026-12-22 12:07:43: the ceilings of the entries of the pairs with a cycle of the length
  eight.
* 2063, 2026-12-22 12:38:58: powers of one character against a product at a site of SU(2), by the
  number of fused factors.
* 2064, 2026-12-22 12:41:29: a chain of small dilations, and the law in the dial from the chart
  laws alone.
* 2065, 2026-12-22 13:18:22: the sum over the pairs of a cycle of the length eight and a cycle of
  the lengths four and six.
* 2066, 2026-12-22 13:20:47: the law in the dial on the boxes of the fluctuations for three
  families of potentials, with a majorant.
* 2067, 2026-12-22 13:33:54: the cycles of the lengths four, six and eight have different sets of
  links.
* 2068, 2026-12-22 13:51:16: the sum over the pairs of two cycles of the length eight, by the
  cycles through a link.
* 2069, 2026-12-22 13:55:13: the dilation defect of a function analytic on a disc, by Cauchy
  estimates.
* 2070, 2026-12-22 14:03:50: the square of a bond of SU(2) less one in a family of bonds, with its
  two ends integrated.
* 2071, 2026-12-22 14:08:27: the floor of the weighted second moments of the cycles of the lengths
  four, six and eight.
* 2072, 2026-12-22 14:11:29: the exponent of the spin one half part of the trace with families
  that cover a part of a length.
* 2073, 2026-12-22 14:14:43: the sum over the pairs of the cycles of the lengths four, six and
  eight.
* 2074, 2026-12-22 14:18:18: the dilation defect of an integrated potential is the fibre mean of
  the joint defect.
* 2075, 2026-12-22 14:30:50: the trace of one step of the layer of SU(2), split into the spin one
  half part and the part with a spin from one on a link.
* 2076, 2026-12-22 14:39:56: two bonds of SU(2) summed over the sets of links, against the weight
  of the slice.
* 2077, 2026-12-22 14:44:11: the first rung of SU(2) from the start 1/10, from the trace of one
  step alone.
* 2078, 2026-12-22 14:45:42: the dilation defect of a differentiable term on a complex chart, and
  its change along a line.
* 2079, 2026-12-22 14:48:21: the layer with the spin one at one link, summed over the sets of the
  other links.
* 2080, 2026-12-22 14:50:39: the spin one half part of the trace of one step on the slice of side
  four, with the lines and the cycles of the length eight.
* 2081, 2026-12-22 14:55:37: the weights of the closed walks of one bond and of two bonds, by the
  numbers of the walks with no backtracking.
* 2082, 2026-12-22 14:59:04: the mean over the gauge members of a product of characters of every
  spin of bonds of SU(2) is not negative.
* 2083, 2026-12-22 15:01:55: the layer with the spin one at one link, by the numbers of the walks
  through the link.
* 2084, 2026-12-22 15:04:48: the first rung of SU(2) from the part of the trace of one step with a
  spin from one on a link.
* 2085, 2026-12-22 15:07:34: the displacement of the minimiser of a layered energy under a change
  at one end.
* 2086, 2026-12-22 15:17:44: words of constant matrices and exponentials on a complex chart, and
  their dilation defect.
* 2087, 2026-12-22 15:21:15: a character of SU(2) against polynomials of characters at a site, by
  the derivatives of the polynomials.
* 2088, 2026-12-22 15:31:49: the second difference of three points of minimum of a layered energy,
  as a system over the layers.
* 2089, 2026-12-22 15:34:20: the part of the trace of one step of SU(2) with a spin from one on a
  link, cut at the spin three.
* 2090, 2026-12-22 15:45:52: a plaquette term of the chart field is the real part of the trace of
  a word of four letters on the complexified chart, and its dilation defect.
* 2091, 2026-12-22 16:25:49: the displacement of a minimiser decays, from the joint modulus, by
  weighted tail sums.
* 2092, 2026-12-22 16:29:03: a cold sequence from a step with violations of scaling of the power
  three halves of the coupling.
* 2093, 2026-12-22 16:46:59: the derivatives of the characters of the spins of SU(2), and the cone
  of their sums with coefficients that are not negative.
* 2094, 2026-12-22 16:50:17: the layer of SU(2) cut at the spin three, split by the first two
  links in a rank.
* 2095, 2026-12-22 16:52:57: the second difference of three points of minimum decays, from the
  joint modulus.
* 2096, 2026-12-22 16:55:35: a cold sequence from any powers at finitely many rungs and losses of
  the power three halves after them.
* 2097, 2026-12-22 17:05:13: the layer with the spin one at one link on the slice of side four, at
  the window of the first rung, is at most a number.
* 2098, 2026-12-22 17:12:19: a flat chain of layers in the layer format, and the couplings of its
  neighbouring layers.
* 2099, 2026-12-22 17:15:02: the potentials of the punctured shells at two coarse fields that
  differ on the innermost shell.
* 2100, 2026-12-22 17:26:12: polynomials of the bonds of a family of SU(2), with a bond through
  the gauge members at a site.
* 2101, 2026-12-22 17:31:48: the first rung of SU(2) from the leading term and the weight of the
  terms after it in the cut layer.
* 2102, 2026-12-22 17:34:44: the point of minimum of a flat chain moves little far from a change
  of its head potential.
* 2103, 2026-12-22 17:41:50: the point of minimum of the chart potential of a clean ring group
  moves little far from its innermost shell.
* 2104, 2026-12-22 17:47:12: the link action of the kernel on the chart field as traces of words
  on the complexified chart.
* 2105, 2026-12-22 18:15:12: the second differences of the Jacobian term of the exponential chart
  are bounded by a form, and its dilation defect in a frame is of the first order.
* 2106, 2026-12-22 18:30:22: the dilation defect on a gauge ball of a complex chart, for a term
  with a dial and for a term with none.
* 2107, 2026-12-22 18:38:14: the classical frame of a family of potentials in a dial, as the limit
  of its points of minimum.
* 2108, 2026-12-22 18:47:44: the classical points of minimum of the chart of a clean ring group at
  two coarse fields.
* 2109, 2026-12-22 19:00:20: the normaliser of SU(2) at the chart field in closed form, and the
  mean over the pairs of the paths of a coarse link as traces of words.
* 2110, 2026-12-22 19:10:20: the classical points of minimum of the chart of a clean ring group,
  from the centred potentials.
* 2111, 2026-12-22 19:28:16: the radius of the paths of a coarse link and its logarithm as terms
  on a gauge ball of the complexified chart, and the centred normaliser of SU(2) with a bound that
  holds no dial.
* 2112, 2026-12-22 19:31:29: the rule of a bond of SU(2) through a sea of sums of spin characters,
  with no step back.
* 2113, 2026-12-22 19:36:32: the regional chart potential in the dial, from a law of the
  normalisers of its coarse links.
* 2114, 2026-12-22 19:55:23: the normaliser of one coarse link of SU(2) in the dial, and the part
  of peak of the order of the inverse sharpness.
* 2115, 2026-12-22 20:10:20: the chart potential of SU(2) in the dial, and its classical points of
  minimum at two coarse fields with no hypothesis on the potentials.
* 2116, 2026-12-22 20:16:03: the dilation defect of the regional chart potential as words,
  normalisers and Jacobians.
* 2117, 2026-12-22 20:22:37: the differences of a holomorphic function of a family on nodes, by
  its interpolating polynomial.
* 2118, 2026-12-22 20:26:24: the moved background of a regional chart, and a point of minimum as
  the zero of its own chart.
* 2119, 2026-12-22 20:29:12: the start of the lines of a link at a spin of SU(2), in a sea of sums
  of spin characters.
* 2120, 2026-12-22 20:36:47: a local point of minimum of a midpoint convex function on a box, its
  growth, and the bound of a point of minimum by the force at zero.
* 2121, 2026-12-22 20:42:57: the collar and the alignment of the moved background of a regional
  chart.
* 2122, 2026-12-22 20:47:26: the pair mean of the paths of a coarse link over one, two and three
  backgrounds, with the bounds of its differences.
* 2123, 2026-12-22 20:51:44: the exact frame of the classical chain at the background moved to its
  point of minimum.
* 2124, 2026-12-22 21:03:21: the force of a background on the classical chain, and the classical
  point inside the box.
* 2125, 2026-12-22 21:13:28: the recursion of the spin character of a link of SU(2) at both its
  ends, in a family of bonds.
* 2126, 2026-12-22 21:19:00: the radius of the paths of a coarse link and its logarithm over one,
  two and three backgrounds.
* 2127, 2026-12-22 21:23:34: a stencil of coarse fields at an exact frame, and the frames of its
  classical points.
* 2128, 2026-12-22 21:55:55: the lower orders of the differences of the radius of the paths of a
  coarse link over two and three backgrounds.
* 2129, 2026-12-22 22:27:25: one bond of SU(2) with further bonds, summed over the sets of links,
  against the weight of the slice.
* 2130, 2026-12-22 22:48:12: one bond with further bonds through a link, by the numbers of the
  walks with no backtracking.
* 2131, 2026-12-22 23:24:03: the spin of a link of SU(2), summed over the sets of the other links,
  by the bonds through it.
* 2132, 2026-12-22 23:27:17: midpoint convexity of the regional chart potential of the stapled
  block step at a sharpness of the order one, from the closed form of the normaliser.
* 2133, 2026-12-22 23:31:39: the flat chain of the chart of a clean ring group at a sharpness of
  the order one, and its response to a term of the outermost shell.
* 2134, 2026-12-23 00:06:36: the covariance and the second-order bracket under the chart law of a
  clean ring group at a sharpness of the order one.
* 2135, 2026-12-23 00:11:31: the box covariance of a core pickup and an outer pickup on the clean
  ball, at a sharpness of the order one.
* 2136, 2026-12-23 00:13:57: three bonds through a link of SU(2), by the series of the walks with
  no backtracking summed over the links at its two ends.
* 2137, 2026-12-23 00:15:30: the mixed third cumulant and the second difference of an outer pickup
  on the clean ball, at a sharpness of the order one.
* 2138, 2026-12-23 00:17:28: the second difference in a coarse link of the mean of an outer pickup
  on the clean ball, at a sharpness of the order one.
* 2139, 2026-12-23 00:18:56: the second difference along a curve of coarse fields on the clean
  ball, with no remainder, at a sharpness of the order one.
* 2140, 2026-12-23 00:20:49: the second difference in a coarse link of the mean of a sum of local
  terms on the clean ball, at a sharpness of the order one.
* 2141, 2026-12-23 00:22:18: the supremum of the centred dilation defect of the regional chart
  potential on the boxes of a dial, at an exact frame.
* 2142, 2026-12-23 00:23:48: the second difference of the mean of a sum over a region holds no
  size of the ball, at a sharpness of the order one.
* 2143, 2026-12-23 00:25:04: the second variation along a one-parameter subgroup at a coarse link
  of a sum over a region, at a sharpness of the order one.
* 2144, 2026-12-23 00:26:36: the second variation at a coarse link of the mean of the plaquette
  deficits of a region, at a sharpness of the order one.
* 2145, 2026-12-23 00:28:53: the second variation at a coarse link of the deficits of the
  plaquettes far from the link, at a sharpness of the order one.
* 2146, 2026-12-23 00:37:20: the points of minimum of the chart of a clean ring group at two
  coarse fields, at a sharpness of the order one.
* 2147, 2026-12-23 00:38:41: the sum over the links of the layers with one link at a spin from
  three halves, on the slice of side four at the window of the first rung, is at most 303 /
  1000000 of the total of the weight.
* 2148, 2026-12-23 00:41:43: the first rung of SU(2) from the sum over the pairs of links in the
  cut layer alone.
* 2149, 2026-12-23 00:43:17: the classical points of minimum of the chart of a clean ring group at
  two coarse fields, at a sharpness of the order one.
* 2150, 2026-12-23 00:46:04: the exact frames of the classical chain and of a stencil of coarse
  fields, at a sharpness of the order one.
* 2151, 2026-12-23 00:48:35: the covariance of a pickup of the inner layers and a pickup of the
  outer layers, on a flat chain by the positions of the coordinates and on the chart of a clean
  punctured ring group at a sharpness of the order one.
* 2152, 2026-12-23 00:53:01: the supremum of the defect at a frame of the classical chain, and the
  hypothesis hsup of the law in the dial for three families.
* 2153, 2026-12-23 00:54:11: the second difference of three means along a curve in a moving frame,
  with no cubic remainder.
* 2154, 2026-12-23 00:59:21: pickups of the inner shells and of the outer shells of a clean
  punctured ring group, and their covariance at a sharpness of the order one.
* 2155, 2026-12-23 01:02:40: the limit at the infinite dial of the second difference of the free
  energies of three families.
* 2156, 2026-12-23 01:08:11: the covariance of two sums of local terms over the shells holds no
  size of the region.
* 2157, 2026-12-23 01:12:23: the covariance of a sum of local terms with the square of a sum over
  the shells holds no size of the region.
* 2158, 2026-12-23 01:18:49: the regional chart coordinates of the links of the shells of a
  punctured ring group, and the covariance of two functions of the chart that read the inner and
  the outer shells, at a sharpness of the order one.
* 2159, 2026-12-23 01:27:06: the second difference of three growth points of a layered energy,
  from function values.
* 2160, 2026-12-23 01:29:39: the covariance of two functions of the chart of a clean punctured
  ring group by the shells they read, at a sharpness of the order one.
* 2161, 2026-12-23 01:33:33: covariances of sums of local terms of the chart of a clean punctured
  ring group over its shells, at a sharpness of the order one.
* 2162, 2026-12-23 01:43:47: the layer forces of the second difference of a chain energy, and
  three growth points of a chain whose head potential changes.
* 2163, 2026-12-23 01:48:20: mixed second and third differences of a term on a complex chart, by
  Cauchy estimates on two complex lines.
* 2164, 2026-12-23 01:51:37: a step of a curve of chart laws of a clean punctured ring group from
  sums of local terms, and the second difference of the three means with a constant that holds no
  size of the region.
* 2165, 2026-12-23 02:03:44: the rules of a bond through the links of a slice of SU(2), against
  the weight of the slice.
* 2166, 2026-12-23 02:05:01: the mask of a chart vector by a set of links, and the two blocks of a
  coarse link.
* 2167, 2026-12-23 02:12:34: the first rung of SU(2) from the layer with the cut part at one link
  and the whole cut weight at every other link.
* 2168, 2026-12-23 02:15:08: the plaquette terms of the dilation defect as local terms of the
  chart of a punctured ring group.
* 2169, 2026-12-23 02:24:40: terms on a doubled chart and their differences over frames, by Cauchy
  estimates.
* 2170, 2026-12-23 02:32:30: the word of a plaquette at a moved frame as a word of the doubled
  chart.
* 2171, 2026-12-23 02:34:12: the mixed third difference of the classical part of the chart of a
  punctured ring group, with a constant that holds no size of the lattice.
* 2172, 2026-12-23 02:35:41: the net arrival of a bond of SU(2) at a site, with no step back at
  every step of its walk.
* 2173, 2026-12-23 02:38:48: the changes of the plaquette terms between frames as local terms of
  the chart of a ring group.
* 2174, 2026-12-23 02:43:45: the shell couplings of the classical chain of a clean ring group, and
  its change with the innermost coarse links.
* 2175, 2026-12-23 02:50:34: real bounds of a term of the doubled chart over two and three frames.
* 2176, 2026-12-23 02:56:57: the head source of the second difference of the classical frames at
  three coarse fields.
* 2177, 2026-12-23 03:05:00: the second difference of the classical frames of a clean ring group
  at three coarse fields.
* 2178, 2026-12-23 03:08:20: the link action of the kernel at a moved frame as a term of the
  doubled chart.
* 2179, 2026-12-23 03:19:17: the radius of the paths of a coarse link at a moved frame as a term
  of the doubled chart.
* 2180, 2026-12-23 03:28:56: the frames of two coarse fields are moves of one another by the
  classical point of the chart.
* 2181, 2026-12-23 03:30:15: a centre-flux sector under its fourth power when both sides of its
  plane are doubled.
* 2182, 2026-12-23 03:34:25: the terms of a coarse link that read its two blocks, their shells and
  their counts.
* 2183, 2026-12-23 03:35:58: the moves between the frames of three coarse fields and their second
  difference.
* 2184, 2026-12-23 03:43:42: Lipschitz constants on a box of the real functionals of a term and of
  a doubled term over frames.
* 2185, 2026-12-23 03:45:02: the slices of a point of the chain at the links of a shell, and the
  gauges of a move of the frame.
* 2186, 2026-12-23 03:54:25: the link action of a coarse link over one, two and three frames on
  the regional box.
* 2187, 2026-12-23 04:12:53: the flux under the defect on a box with unequal sides.
* 2188, 2026-12-23 04:14:08: the defect of a box with unequal sides from the cubes.
* 2189, 2026-12-23 04:16:49: the area law with a logarithm for a centre flux, from cold cubes.
* 2190, 2026-12-23 04:28:13: the frames of a curve of coarse fields at one innermost link, and the
  moves between them.
* 2191, 2026-12-23 04:29:32: slopes of the part of peak in the radius and in the dial, and their
  composites on a box.
* 2192, 2026-12-23 04:37:32: the area law with a logarithm for a centre flux, from one cold box.
* 2193, 2026-12-23 04:49:48: the model of a normaliser with a radius term, its logarithm and the
  part of peak, over one, two and three frames on a box.
* 2194, 2026-12-23 05:20:41: the normaliser of a coarse link of SU(2) over one, two and three
  frames on the regional box.
* 2195, 2026-12-23 05:22:13: the law in the dial of a curve of frames of a clean ring group from
  its local step data.
* 2196, 2026-12-23 05:42:34: the Jacobian terms of the dilation defect as local terms of the chart
  of a ring group.
* 2197, 2026-12-23 05:47:52: the spin one at an index of a family of SU(2), by the bonds from its
  two ends, in a sea of sums of spin characters.
* 2198, 2026-12-23 05:51:13: the telescope of the pyramid's mean down the levels, and the two
  ladder bounds from rung identities.
* 2199, 2026-12-23 05:54:50: the net arrival of a bond of SU(2) with the whole term of x, at every
  step of its walk.
* 2200, 2026-12-23 05:56:17: the local data of a step of a curve from the terms of three frames,
  and families of local terms over a sum of index types.
* 2201, 2026-12-23 06:02:14: the spin one at a link of the slice of SU(2), by the bonds through it
  from its two ends, against the weight of the slice.
* 2202, 2026-12-23 06:09:07: the spin one of a family of SU(2), by the net arrivals at its base of
  the bonds from its far site.
* 2203, 2026-12-23 06:16:05: the regional chart potential and its centred dilation defect at an
  exact frame as sums of local terms.
* 2204, 2026-12-23 06:19:50: the net arrival of a bond through the links of a slice of SU(2),
  against the weight of the slice.
* 2205, 2026-12-23 06:22:35: a curve of exact frames with moves of the first order, and the curve
  of coarse fields at one innermost link as such a curve.
* 2206, 2026-12-23 06:23:53: the split of the ladder's exponential moment along a decomposition of
  the finest function.
* 2207, 2026-12-23 06:35:38: rotation invariance of a two-point function at every separation, from
  short separations.
* 2208, 2026-12-23 06:37:09: the constants of a step of a curve of frames and their scaling in the
  step (real numbers; no lattice).
* 2209, 2026-12-23 06:54:13: the fourth cumulant of a reflected pair from its third cumulant, by
  reflection positivity.
* 2210, 2026-12-23 06:58:00: rotation invariance of a many-point function at every separation,
  from short separations.
* 2211, 2026-12-23 07:00:05: the layers of the exterior of the pyramid as rung terms of a nested
  chain of link sets.
* 2212, 2026-12-23 07:10:36: the dial identity of the means and the covariances of Wilson's
  measure, and of the cube field.
* 2213, 2026-12-23 07:14:00: the two ladder bounds from the oscillation of the pinned block and
  the level differences.
* 2214, 2026-12-23 07:24:14: the local step data of the chart potentials of SU(2) along a curve of
  exact frames.
* 2215, 2026-12-23 07:26:43: the ladder bounds from contractions of the level blocks at the rungs
  and the level differences.
* 2216, 2026-12-23 07:32:56: the law in the dial from local step data, with one radius for every
  countable index type.
* 2217, 2026-12-23 07:34:16: rotation invariance of a many-point function from separate
  analyticity in each direction.
* 2218, 2026-12-23 07:35:37: the two ladder bounds of a sum of functions of the finest lattice.
* 2219, 2026-12-23 07:39:14: the four-point clause of the cube field from a three-point floor of a
  reflected pair.
* 2220, 2026-12-23 07:44:23: o(4) invariance of a many-point function at every separation, from
  one turn at short separations.
* 2221, 2026-12-23 07:52:08: the constants of a step in the dial, and the constant of the step law
  (real numbers; no lattice and no group).
* 2222, 2026-12-23 07:54:31: the third cumulant of a reflected pair with a half of the action from
  the slope in the coupling.
* 2223, 2026-12-23 08:08:55: the law in the dial of the chart potentials of SU(2) along a curve of
  exact frames.
* 2224, 2026-12-23 08:14:32: o(4) invariance of a many-point function from the words of the
  semigroup of one direction.
* 2225, 2026-12-23 08:24:01: the first rung of SU(2) from the spin one at one link in the sea cut
  at the spin one.
* 2226, 2026-12-23 08:27:41: the stiffness in the dial of the integrated chart boxes of SU(2)
  along a curve of exact frames.
* 2227, 2026-12-23 08:37:19: the three-point floor of a reflected pair from the slope of its
  two-point function in the coupling.
* 2228, 2026-12-23 08:39:24: the law and the stiffness in the dial of SU(2) with a constant free
  of the first dial.
* 2229, 2026-12-23 08:50:16: the entropy group of a party embeds in the product of the entropy
  groups of the others.
* 2230, 2026-12-23 08:53:38: the tail of a box law outside a smaller box, and the free energies of
  the two boxes (every dimension; no derivative of the potential).
* 2231, 2026-12-23 08:58:34: the stiffness of the whole chart boxes of SU(2) in the dial along a
  curve of exact frames.
* 2232, 2026-12-23 08:59:51: a fixed point of the sharp doubling map is zero or above a floor, in
  dimensions two, three and four.
* 2233, 2026-12-23 09:01:24: o(4) invariance of a many-point function from limits of bounded
  extensions at the configurations in general position.
* 2234, 2026-12-23 09:03:08: the frames of a curve of coarse fields that moves every link of the
  innermost shell, and the moves between them.
* 2235, 2026-12-23 09:06:09: a curve of exact frames from a curve of coarse fields that moves
  every link of the innermost shell.
* 2236, 2026-12-23 09:10:20: the stiffness in the dial of the fibre integral of the stapled step
  of SU(2).
* 2237, 2026-12-23 09:12:07: doubling of the swap defect as squaring in a coordinate, and the bose
  law of the channel weight.
* 2238, 2026-12-23 09:16:58: o(4) invariance of the many-point functions of a multi-channel family
  from its words of bumps.
* 2239, 2026-12-23 09:18:43: the couplings of the punctured shells at two coarse fields that
  differ on any shell.
* 2240, 2026-12-23 09:24:12: the slope in the dial of the stiffness of the fibre integral of the
  stapled step of SU(2).
* 2241, 2026-12-23 09:27:06: the entropy of a frame summed over the places is the logarithm of its
  height.
* 2242, 2026-12-23 09:37:45: the second rung of SU(2) from the doubly centred layer on an interval
  of couplings.
* 2243, 2026-12-23 09:39:14: the slope inequality on the power window of SU(2), with no hypothesis
  on the measure.
* 2244, 2026-12-23 09:44:38: the derivative in the sharpness of the normaliser and of the kernel
  of a coarse link (every compact group, every continuous plaquette function, every pair of
  lattices, every fine field).
* 2245, 2026-12-23 09:48:00: the displacement and the second difference of the growth points of a
  chain, with forces on every layer.
* 2246, 2026-12-23 09:57:43: a free tuple of entropy groups occurs if and only if each rank is at
  most the sum of the others.
* 2247, 2026-12-23 10:01:32: the classical chain of a ring group at coarse fields that differ on
  every shell.
* 2248, 2026-12-23 10:03:05: the three-point floor of a reflected pair from the local dial of its
  second field, with no term of the action outside the profile.
* 2249, 2026-12-23 10:08:06: the frames of two coarse fields that differ on every shell, as moves
  of one another.
* 2250, 2026-12-23 10:09:27: the ratio of the levels of two spins of SU(2) does not fall when the
  coupling rises.
* 2251, 2026-12-23 10:12:54: the moves between the frames of three coarse fields that differ on
  every shell.
* 2252, 2026-12-23 10:15:14: the last conjunct of the second premise from one inequality at the
  large rungs, and from four limits.
* 2253, 2026-12-23 10:23:35: dial derivatives of the regional partition integral of the stapled
  step as fibre means, and the identity of the two dials (every compact Hausdorff second countable
  group, every continuous plaquette function, every region, every coarse field, every exterior,
  every sharpness and coupling).
* 2254, 2026-12-23 10:27:35: the net arrival of a bond through the links of a slice of SU(2) is at
  most the closing terms of its walks.
* 2255, 2026-12-23 10:29:19: the frames and the moves of a curve of coarse fields that moves every
  link of a ring group.
* 2256, 2026-12-23 10:35:26: the curve of exact frames of a curve of coarse fields that moves the
  links of a region.
* 2257, 2026-12-23 10:38:07: the centred forms of two expansions over the same functions with
  compared coefficients.
* 2258, 2026-12-23 10:42:11: the spin one at a link of the slice of SU(2) is at most 2/25 of the
  closing terms of the walks of its first strand.
* 2259, 2026-12-23 10:46:56: the layer of SU(2) with its weight cut at a spin, and its distance
  from the layer.
* 2260, 2026-12-23 10:53:01: the second difference over three exact frames of the box means of the
  plaquette sum of SU(2), in the dial.
* 2261, 2026-12-23 10:54:28: the layer of SU(2) cut at a spin as a sum over the spins of the links
  of products of functions of one slice.
* 2262, 2026-12-23 10:55:53: the mean of a factor times a family of SU(2) against a ceiling, with
  the members split along a list of links.
* 2263, 2026-12-23 11:04:26: the closing terms of the walks of a bond of SU(2) under the mean are
  at most a potential of numbers.
* 2264, 2026-12-23 11:07:39: the second difference of the classical levels of a curve of frames is
  at most the stiffness of the kernel, at every centre.
* 2265, 2026-12-23 11:11:06: the Wick law of three Wilson plaquettes of SU(2) in one axial chart,
  by a Ward identity with two energy insertions.
* 2266, 2026-12-23 11:14:23: the functions of the spin expansion of the layer of SU(2) vanish at a
  site with one link of a spin above zero.
* 2267, 2026-12-23 11:17:14: the classical stiffness of SU(2) along a curve that moves the links
  of a region is at most the stiffness of the kernel.
* 2268, 2026-12-23 11:21:21: the first rung of SU(2) from the closing terms of the walks of the
  spin one in the sea cut at the spin one.
* 2269, 2026-12-23 11:25:41: the centred quantity of the layer of SU(2) at a time coupling from a
  raised time coupling.
* 2270, 2026-12-23 11:33:28: the second difference over three frames of the conditional means of a
  plaquette sum of SU(2), on the fibre integral of the lattice.
* 2271, 2026-12-23 11:39:58: the second rung of SU(2) from the centred quantity at a raised time
  coupling on the slice of side four.
* 2272, 2026-12-23 11:43:12: the third cumulant of three Wilson cubes of SU(2), and of one
  plaquette with two cubes, on the power window.
* 2273, 2026-12-23 11:49:31: the envelope of the classical levels of two frames, and their second
  difference from both sides.
* 2274, 2026-12-23 11:56:05: the second rung of SU(2) from the centred quantity at the time
  coupling three quarters.
* 2275, 2026-12-23 12:02:02: the annulus moment bound from the ladder means of a function of the
  trajectory.
* 2276, 2026-12-23 12:24:28: the ladder's law of the top pair, and the annulus bound for a field
  corrected at the top step.
* 2277, 2026-12-23 12:31:43: the dial observables of the coarse links have mean zero under the
  block kernel, and their exponential moments are ratios of normalisers.
* 2278, 2026-12-23 12:34:08: the spin one of a family of SU(2) by the net arrivals with the
  constant fifteen, and the first rung of SU(2) from it.
* 2279, 2026-12-23 12:39:10: the free energy of the fibre integral of SU(2) between two dials at
  one exact frame.
* 2280, 2026-12-23 12:40:54: the mean of the character of a square of SU(2) on the slice, the
  links off it given, on the window of the second rung.
* 2281, 2026-12-23 12:45:03: the annulus moment bound from the terms of a decomposition of the
  dial corrected cell field.
* 2282, 2026-12-23 12:48:53: the Wick law of four Wilson plaquettes of SU(2) in one axial chart,
  by a Ward identity with three energy insertions.
* 2283, 2026-12-23 12:51:09: the slice rules of the walks and of the squares of SU(2) on the
  window of the second rung.
* 2284, 2026-12-23 13:00:39: the step of the ladder keeps the split form of the effective weight
  and adds the compliances.
* 2285, 2026-12-23 13:11:22: the closing terms of the walks of SU(2) by one split member and the
  multipliers of the family.
* 2286, 2026-12-23 13:13:39: the annulus moment bound from the level differences of the dial
  corrected cell field.
* 2287, 2026-12-23 13:15:01: the covariance of two far squares of the slice from the ranges of
  their conditional means.
* 2288, 2026-12-23 13:16:38: the converse of the embedding law of entropy groups on towers of
  cyclic groups.
* 2289, 2026-12-23 13:18:21: the kernel-null functions of the ladder, and the annulus bound for a
  field corrected at every step.
* 2290, 2026-12-23 13:24:42: the annulus moment bound from pointwise bounds of the level
  differences on the support of the cutoff.
* 2291, 2026-12-23 13:27:28: Wilson's own connected four-point function of the cube field of SU(2)
  as a sum of fourth cumulants of marks, and the law of four cubes in one axial chart.
* 2292, 2026-12-23 13:28:54: the chessboard of closed tiles for several functions on the four
  torus, at every coupling.
* 2293, 2026-12-23 13:30:49: a tuple of towers of cyclic groups occurs if and only if the count
  holds at every level, and if and only if every tower embeds in the product of the others.
* 2294, 2026-12-23 13:38:40: the top pair of a ladder point in trajectory coordinates, and the
  corrected cell field at a pair.
* 2295, 2026-12-23 13:39:58: the self-calibrating chessboard for conditional exponential moments.
* 2296, 2026-12-23 13:45:09: the conditional means of the corrected cell field over the finest
  level are one-rung means.
* 2297, 2026-12-23 13:47:03: the covariance of two squares of SU(2) that share a link, on the
  window of the second rung.
* 2298, 2026-12-23 13:48:37: the excess conditional variance bounds the centred conditional mean
  of a box.
* 2299, 2026-12-23 13:49:59: the embedding law and its converse on products of towers of several
  bases.
* 2300, 2026-12-23 13:56:01: the second difference along any move from below, with the variance,
  at every depth of the ladder.
* 2301, 2026-12-23 13:59:00: the oscillation of a conditional mean falls at every clean level of a
  class tower, with no additive term.
* 2302, 2026-12-23 14:01:00: the moment clause of the annulus mean from the excess conditional
  variance of one box.
* 2303, 2026-12-23 14:03:03: the covariance of two squares from the ranges of their means over
  some of their links.
* 2304, 2026-12-23 14:04:24: finitely many finite abelian groups are the entropy groups of a
  subgroup of their product if and only if each embeds in the product of the others.
* 2305, 2026-12-23 14:14:02: the excess variance of a quadratic observable of a Gaussian vector is
  bounded by the Casimir shift.
* 2306, 2026-12-23 14:15:24: the stapled reading meets the contraction of the split form step
  modulo gradients.
* 2307, 2026-12-23 14:20:51: the tilt of Wilson's law by the cell field is a Wilson law with a
  coupling on every plaquette.
* 2308, 2026-12-23 14:22:34: the law of four cubes of SU(2) on the power window, and the fourth
  cumulant of the cube field at one site along every faithful two-loop schedule.
* 2309, 2026-12-23 14:24:01: the interiors of the tiles, the translates, and the susceptibility
  form of the excess variance.
* 2310, 2026-12-23 14:34:39: the midpoint defect of the link kernel from the variance of the link
  measure at the mean action.
* 2311, 2026-12-23 14:36:09: the three channels read from the tiles, and the couplings of the
  all-tile tilt.
* 2312, 2026-12-23 14:39:15: the variance of the character of a square of SU(2) on the slice, on
  the window of the second rung.
* 2313, 2026-12-23 14:41:57: the closing terms of the walks with marked links by the series of the
  plain walks.
* 2314, 2026-12-23 14:43:35: several annulus means from the joint excess variance of their boxes.
* 2315, 2026-12-23 15:04:23: screened contraction of a conditional mean from the weights of runs
  of unclean screens, with no hypothesis at every point on the weight of an unclean screen.
* 2316, 2026-12-23 15:09:49: the numbers of the walks between two steps of the torus of side four,
  by the class of the steps, to the length fifty.
* 2317, 2026-12-23 15:21:45: the mean of the excess variance is minus the variance of the
  conditional means.
* 2318, 2026-12-23 15:23:27: the heat kernel of the integer line, its differences and their
  Gaussian bounds.
* 2319, 2026-12-23 15:27:46: the walks of a bond of SU(2) in the sea cut at the spin one, with
  marked links, by their phases.
* 2320, 2026-12-23 15:32:29: the kernel term of a coarse link at three fine fields and three
  coarse values.
* 2321, 2026-12-23 15:34:52: the pointwise certificate of the screened contraction of a
  conditional mean, and its passage to any mean.
* 2322, 2026-12-23 15:37:37: the mean of the character of a square of SU(2) over one of its links
  is exact, its variance on the window of the second rung, and the pairs of squares at a right
  angle.
* 2323, 2026-12-23 15:44:51: the numbers of the phases of the marked links from tables, and the
  density of x at a link of the sea.
* 2324, 2026-12-23 15:46:18: separated products of smeared fields from the excess variance of
  their tiles.
* 2325, 2026-12-23 15:47:45: reflection positivity of the tilted law at the faces of the tiles and
  its largest variance.
* 2326, 2026-12-23 15:54:06: the one-rung mean reads the tree gauge of its collar, and the cutoff
  of a stride group leaves an inner one-rung mean.
* 2327, 2026-12-23 15:57:08: the Green function of the lattice z^4 as the time integral of its
  heat kernel.
* 2328, 2026-12-23 15:59:15: the fourth cumulant of the link force of SU(2) at every coupling, and
  its coefficient in the inverse coupling.
* 2329, 2026-12-23 16:01:21: the spin three halves at a link of SU(2) by the bonds through it from
  its two ends.
* 2330, 2026-12-23 16:04:02: the centre flip of the slice, and the characters of the winding lines
  against the squares.
* 2331, 2026-12-23 16:08:49: one step of the ladder in the split form with errors proportional to
  the norms.
* 2332, 2026-12-23 16:11:08: the closing terms of the walks of the spin one by two strands, with
  the numbers of the phases as one recursion.
* 2333, 2026-12-23 16:21:52: the series of the walks between the marked steps of the slice of side
  four, by paths and classes.
* 2334, 2026-12-23 16:24:29: the entries of the lattice projection onto closed two-forms of z^4 as
  second differences of the Green function.
* 2335, 2026-12-23 16:33:28: a Gaussian field from its action, pinned at a boundary, and the
  copies of an observable.
* 2336, 2026-12-23 16:34:47: the variance of the character of a winding line of SU(2) and the
  pairs of lines of one direction, on the window of the second rung.
* 2337, 2026-12-23 16:38:47: the kernel terms and the three-part potential of a region at three
  pairs.
* 2338, 2026-12-23 16:43:31: the Casimir shift of a tilted field from the trace of the harmonic
  part on the core.
* 2339, 2026-12-23 16:44:52: the second differences of the Green function of z^4 against the
  continuum kernel.
* 2340, 2026-12-23 16:48:19: the second rung of SU(2) from a finite sum of squares of covariances
  and the rest of the layer, with no raised time coupling.
* 2341, 2026-12-23 16:50:26: the net arrival of a bond of SU(2) with the constant of the term of
  the second derivative taken off the member that goes on.
* 2342, 2026-12-23 16:53:58: the excess variance of the free lattice field is bounded below at
  every side of the box.
* 2343, 2026-12-23 17:02:04: the densities of the phases, and the two strands of the spin one with
  rational tables.
* 2344, 2026-12-23 17:04:31: the limit of the second differences of the Green function of z^4 at
  large distance.
* 2345, 2026-12-23 17:06:02: the potential along the tree right lift at a clean fine field.
* 2346, 2026-12-23 17:09:06: a potential of a closed lattice two-form on a cube with norm of the
  order of the side.
* 2347, 2026-12-23 17:10:29: the cutoff of a lattice potential and the sum of the squares of its
  curl.
* 2348, 2026-12-23 17:15:13: the link force in the four-point function with three plaquette
  energies, and its coefficient of the inverse coupling at a fixed lattice distance.
* 2349, 2026-12-23 17:19:04: the one-rung shield at every outside with no hypothesis at the centre
  ball and with the screens chosen by the coarse field.
* 2350, 2026-12-23 17:24:23: the limit of the pair kernel of two cube fields at large distance.
* 2351, 2026-12-23 17:26:33: the values of the two strands of the spin one on the slice of side
  four, in the rational numbers.
* 2352, 2026-12-23 17:28:42: extension of a closed lattice two-form from a cube to a curl in the
  double cube.
* 2353, 2026-12-23 17:44:56: the variance of the core of the free lattice field rises with the
  boundary field on the core.
* 2354, 2026-12-23 17:52:56: the two-point function of the SU(2) cube field at the scale of the
  lattice, with its constant.
* 2355, 2026-12-23 17:59:00: the sum over the two links of the values of the two strands of the
  spin one, evaluated by the kernel.
* 2356, 2026-12-23 18:08:58: the sum over the pairs of the 240 closed walks of four links of the
  slice of side four, and the second rung of SU(2) from the rest of the layer alone.
* 2357, 2026-12-23 18:15:25: the ball mean of a field against the block-kernel mean of its
  one-rung means.
* 2358, 2026-12-23 18:19:37: the regional chart potential at three coarse fields.
* 2359, 2026-12-23 18:51:56: the first rung of SU(2) from the spins above one alone.
* 2360, 2026-12-23 18:56:12: the product of two means from a pointwise bound of the product and
  the range of one factor.
* 2361, 2026-12-23 19:03:38: on the slice of side four the squares not far from a square are at
  most 61, and the sum over the pairs of the 240 closed walks of four links is at most 85/10000
  q^4.
* 2362, 2026-12-23 19:05:07: the two-point clause of SU(2) at the scale of the lattice, with the
  constant of the clause.
* 2363, 2026-12-23 19:07:30: one-rung means of a centre field at every coarse field and every
  outside, by the smooth screens of the coarse field.
* 2364, 2026-12-23 19:11:01: time follows from space; what an edge hides; what a box remembers is
  what it hides.
* 2365, 2026-12-23 19:12:37: the reading of a box between the entropies of its levels at its
  height and at twice its height.
* 2366, 2026-12-23 19:14:09: the two-sheet reading of one side of a cut whose frame is free, from
  the ways of its flux.
* 2367, 2026-12-23 19:17:18: the covariant plaquette curl and the reference wire against their
  linear forms at a background near the unit.
* 2368, 2026-12-23 19:19:37: the joint midpoint inequality of the regional chart potential in the
  form of the reference wire.
* 2369, 2026-12-23 19:22:43: potentials of the walks of a bond with the branch on the torus of
  side four, checked by the kernel.
* 2370, 2026-12-23 19:24:36: the net arrival of a bond of SU(2) lowered by the bond with x at its
  link.
* 2371, 2026-12-23 19:26:15: annulus moment bounds in the place of the exponential moment clause
  of the second premise.
* 2372, 2026-12-23 19:33:54: moments of the annulus mean of a field less the kernel mean of a
  function of the block field.
* 2373, 2026-12-23 20:12:39: the spins above one of SU(2) from the densities of the spins at a
  link of the two seas, and the first rung.
* 2374, 2026-12-23 20:43:16: the complete theory from annulus moment bounds in the place of the
  exponential moment clause.
* 2375, 2026-12-23 20:55:28: the weight of the coarse fields with few smooth screens under the law
  of one block step.
* 2376, 2026-12-23 21:08:35: the potentials of the tables on the links of the slice of side four,
  and the system of the walks.
* 2377, 2026-12-23 21:10:30: the defect of the regional chart potential in the coarse displacement
  alone, from the form of the wire near the unit, and the midpoint law of the box integral.
* 2378, 2026-12-23 21:13:20: the seven coefficients of a sum of the spin characters of SU(2), and
  the data of the lowered net arrival as functions of them.
* 2379, 2026-12-23 21:16:41: the lowered net arrival of a bond of SU(2) by the sum over its walks
  with the branch.
* 2380, 2026-12-23 21:35:23: the moments of the annulus mean of the cell field below the
  crossover, for every carrier.
* 2381, 2026-12-23 21:38:13: the product of two means with a range on a good set and a wider range
  off it.
* 2382, 2026-12-23 21:40:30: descriptors of the states of the marked link under the lowered step
  of a bond of SU(2).
* 2383, 2026-12-23 21:42:13: the curl equation of the Wilson chart field to second order, with a
  cubic remainder.
* 2384, 2026-12-23 21:45:59: the sum over the walks with the branch of a bond of SU(2) by a
  potential of numbers.
* 2385, 2026-12-23 21:52:34: every spin at a link of SU(2), by the bonds through it from its two
  ends, with the lowered net arrivals at its base.
* 2386, 2026-12-23 22:03:12: the defect of the regional chart potential in the split form with the
  weight of the fine curl.
* 2387, 2026-12-23 22:07:44: the moments of the difference of two annulus means from a comparison
  of their ball means.
* 2388, 2026-12-23 22:09:22: the chain of the weight of SU(2) cut at the spin three under the
  lowered step, on the window of the first rung.
* 2389, 2026-12-23 22:22:08: the value of the split form from below by the value at any lift less
  its gradient term.
* 2390, 2026-12-23 22:25:18: the vectors of the descriptors of the states of the marked link under
  the lowered step.
* 2391, 2026-12-23 22:28:08: the two-point clause of SU(2) from the carry of its two-point
  function.
* 2392, 2026-12-23 22:30:12: the second difference of the regional free energy from below by the
  box law at one exterior.
* 2393, 2026-12-23 22:31:56: the spin one at a link of SU(2) by the lowered net arrivals at its
  base, with the constant fifteen less three theta.
* 2394, 2026-12-23 22:35:56: potentials of the walks for the spins up to three at the marked link,
  checked by the kernel.
* 2395, 2026-12-23 22:43:02: steps through the marked link with a branch, and the sums of the
  starts, on the slice of side four.
* 2396, 2026-12-23 22:45:35: the density of the spin one half at a link of a sea of SU(2) by the
  potential of the walks with the branch.
* 2397, 2026-12-23 22:48:37: the density of the spin one half at a link of the slice of side four,
  from the tables of the potentials.
* 2398, 2026-12-23 22:52:02: potentials of the states of the marked link, and the sum over the
  walks with the branch.
* 2399, 2026-12-23 22:54:29: densities of the spins at a link of a sea of SU(2), from the starts
  and the potentials of the states.
* 2400, 2026-12-23 22:57:08: the chain of the vectors with multipliers, and the two seas on the
  window of the first rung.
* 2401, 2026-12-23 23:01:52: ball means of two integrals over a block field, compared at every
  value of that field.
* 2402, 2026-12-23 23:05:17: the joint midpoint inequality of the two-level regional chart
  potential in both coordinates.
* 2403, 2026-12-23 23:08:05: the kernel sums of a chart triple of coarse fields in the norms of
  the displacement.
* 2404, 2026-12-23 23:13:06: the first rung of SU(2) from one tenth, by the densities of the spins
  at a link of the two seas, with no hypothesis.
* 2405, 2026-12-23 23:17:22: the classes of the pairs of squares of the slice of side four, and
  the sum over the pairs of the 240 closed walks of four links at most 61/10000 q^4.
* 2406, 2026-12-23 23:27:53: the large-field bound for sets of plaquettes of the first block
  field.
* 2407, 2026-12-23 23:30:46: the top step of the plaquette cell field in the moments of its
  annulus mean, for every group.
* 2408, 2026-12-24 00:25:46: the short-distance law of a two-point function from its law at the
  scale of the lattice and its carry, and the two-point clause of the second input for every
  group.
* 2409, 2026-12-24 00:43:44: the mean over the ball and the first block field given the second
  block field, and the ball means.
* 2410, 2026-12-24 00:53:04: the ladder of the ball means through the composite kernels of the
  block steps.
* 2411, 2026-12-24 01:06:19: the first difference of the change of the Wilson action of the chart
  between two backgrounds.
* 2412, 2026-12-24 01:08:49: the regional partition integral is unchanged by a gauge change of the
  coarse field inside the region.
* 2413, 2026-12-24 01:10:15: the linear part of the outer difference of a product of triples of
  unitary matrices.
* 2414, 2026-12-24 01:22:16: the midpoint inequality of a box marginal from its second variation,
  with the fibre variance.
* 2415, 2026-12-24 01:31:26: the first difference in the chart of the second difference of the
  Wilson action over three backgrounds.
* 2416, 2026-12-24 02:11:12: the four-point clause of SU(2) from the carry of its four-point
  function beyond the scale of the lattice, and the floor of every group from one level and its
  carry.
* 2417, 2026-12-24 02:22:38: the second difference of the regional free energy from below by the
  split value at any lift.
* 2418, 2026-12-24 02:24:28: the end theorems of every group from the law of the pair and the
  carry.
* 2419, 2026-12-24 02:26:07: the half difference of the means of the paths of a coarse link
  against its linear form.
* 2420, 2026-12-24 02:29:34: two layers over a Haar middle slice are the layer of the convolved
  weights.
* 2421, 2026-12-24 02:33:02: the two ends of the move compared by a factor, from the curvature
  relative to the defect.
* 2422, 2026-12-24 02:43:17: the reading of free light falls at every doubling of the box, from
  the side eight on, at every coupling, and its boxes are never cold.
* 2423, 2026-12-24 02:44:58: first differences on the chart of a region of the Wilson action at
  two and three backgrounds.
* 2424, 2026-12-24 02:46:44: the shift and the curvature of the chart free energy of a region
  along a right move of the coarse field.
* 2425, 2026-12-24 02:49:31: the chart link of the axial chart as the ordered product of the
  squares of its ladder, and the chart potential as the sum of the chart fields of the ladder up
  to a term of the second order.
* 2426, 2026-12-24 02:54:15: a checkerboard curvature of zero dyadic means against the curl form
  of a two-mode field.
* 2427, 2026-12-24 02:57:43: the four colours of the links of the even torus in four dimensions,
  the product form of a weight of the squares on a set of mutually free links, and the mean over
  one link.
* 2428, 2026-12-24 03:00:01: the mean of a word of mutually free links under Wilson's weight in
  four dimensions, and a rate of the one-link mean for every compact group.
* 2429, 2026-12-24 03:03:16: the midpoint convexity of the chart potential of the first block
  level alone on a region.
* 2430, 2026-12-24 03:05:59: the centred form of an expansion from its near pairs and the
  variances of the conditional means.
* 2431, 2026-12-24 03:15:51: the midpoint inequality of the chart free energy of a region along a
  right move of the coarse field, from the floor of its stiffness.
* 2432, 2026-12-24 03:18:50: the second premise of SU(2) from the excess variance of one box and
  the two carries.
* 2433, 2026-12-24 03:20:19: the end theorem of SU(2) on the carries of its two-point and
  four-point functions.
* 2434, 2026-12-24 03:26:33: the sharp midpoint inequality of the kernel term of a coarse link, by
  the slope of the peak.
* 2435, 2026-12-24 03:28:01: the carry of the two-point function from its steps over one rung with
  violations of scaling, and a control.
* 2436, 2026-12-24 03:31:40: the pairs with no common link of an expansion over the slice are paid
  by the conditional means.
* 2437, 2026-12-24 03:34:36: the defect of the regional chart potential in the split form through
  the stapled average.
* 2438, 2026-12-24 03:36:14: the alignment of the paths of a regional chart with a coarse value
  moved along a subgroup, and the midpoint inequality along a right move from the hypotheses of a
  chart.
* 2439, 2026-12-24 03:37:50: the carry of the two-point function of SU(2) over any fixed number of
  rungs, within the reach of its law, with no hypothesis on Wilson's law.
* 2440, 2026-12-24 03:42:18: the squares of the closed tile with their weights, and their sum over
  the tiles is the sum over all squares.
* 2441, 2026-12-24 03:43:33: the law of Wilson tilted by its time squares is the product of the
  laws of the slices.
* 2442, 2026-12-24 03:46:31: the split of the excess variance of a box at a reference outside
  field, with its Casimir term, and the moment clause from one statement at one outside field and
  a comparison of two conditional variances.
* 2443, 2026-12-24 03:58:48: cold boxes at unbounded couplings from the hierarchy, with a free
  number of zooms.
* 2444, 2026-12-24 04:01:10: the complete theory from cold chains of the hierarchy at unbounded
  couplings and the sandwich.
* 2445, 2026-12-24 04:03:25: the second difference of the regional free energy from below by the
  form of the block step.
* 2446, 2026-12-24 04:05:08: the sum of the copies of a function of the closed tile has the
  largest variance for one tile under the law of the slice.
* 2447, 2026-12-24 04:06:38: the largest variance of the copies of a function of a tile, in the
  covariance form of the slice of SU(2).
* 2448, 2026-12-24 04:08:04: the copies of a walk of the closed tile of the slice are the walks of
  its mirror images.
* 2449, 2026-12-24 04:10:33: the floor of the stiffness of a right move with the loss of the
  second order at unitary paths.
* 2450, 2026-12-24 04:12:24: the regional chart potential at three coarse fields with the constant
  of the kernel.
* 2451, 2026-12-24 04:18:27: the stress field t_00 as the third function of a reflected pair, and
  the third cumulant of two cubes and a stress cube of SU(2) on the time axis.
* 2452, 2026-12-24 04:21:48: the second premise and the end theorem of SU(2) from the split of the
  excess variance, the two-point carry and the six limits of the three-point floor with the stress
  field.
* 2453, 2026-12-24 04:26:22: one zoom of the hierarchy in the square mean, and the cold end of a
  chain on every side.
* 2454, 2026-12-24 04:37:00: chains of the hierarchy by factors, and the bridge of one move from
  its shift.
* 2455, 2026-12-24 04:45:20: the moments of the annulus mean, in fixed orders, from the pinned
  block and the level differences of a ladder.
* 2456, 2026-12-24 04:48:12: the levels of free links under the integral, the exact identity of
  one link, and the mean square of the mean of a walk of SU(2) from the mean of a square of the
  slice.
* 2457, 2026-12-24 05:29:13: the mean over the gauge members of a closed chain of characters of
  SU(2), contracted one site at a time.
* 2458, 2026-12-24 05:32:40: the sectors of the closed walks of four links in the spin expansion
  of the layer of SU(2).
* 2459, 2026-12-24 05:45:41: the fifteen doubles of a box, and the doubling law with the bar one
  tenth.
* 2460, 2026-12-24 05:47:48: the carry of the two-point function of SU(2) from its steps over one
  rung at the rungs beyond the reach of its law.
* 2461, 2026-12-24 05:51:43: the end of the hierarchy from a level of square mean at most one
  eighth.
* 2462, 2026-12-24 05:56:26: the limit of the two-point function of SU(2) along the rungs, from
  its steps over one rung beyond the reach of its law.
* 2463, 2026-12-24 05:59:54: the end theorems of SU(2) with the steps of its two-point function
  beyond the reach of its law in the place of the carry.
* 2464, 2026-12-24 06:03:29: the carry of the two-point function of SU(2) from one inequality at
  the rungs beyond the reach of its law.
* 2465, 2026-12-24 06:15:39: the top level difference of a ladder, in fixed orders, from the
  smooth screens of the level below the finest.
* 2466, 2026-12-24 06:26:28: the split form through the stapled average from below by the coarse
  parallel form.
* 2467, 2026-12-24 06:28:15: the level difference of a ladder at every level, in fixed orders,
  from a screened comparison of two conditional means.
* 2468, 2026-12-24 06:32:20: the moments of the annulus mean of the plaquette cell field, in fixed
  orders, with the top rung of the ladder from its smooth screens.
* 2469, 2026-12-24 06:35:36: the average over all sixteen offsets contracts the link norm modulo a
  coarse gradient, and the hypothesis hK2 of the ladder step for it with the contraction one
  quarter.
* 2470, 2026-12-24 06:38:15: the mean over three sides of a square of SU(2) of its character with
  any member at the fourth side is at most 0.76 on the window of the second rung.
* 2471, 2026-12-24 06:41:34: the limits of the reflected pairings of the smeared cube fields of
  SU(2) from the steps of its two-point function beyond the reach of its law.
* 2472, 2026-12-24 06:44:50: the end theorem of SU(2) with the steps of its two-point function and
  two limits of its stress field.
* 2473, 2026-12-24 06:48:26: the layer of SU(2) cut at a spin, less the terms of the closed walks
  of four links, is the sum over the other choices of spins.
* 2474, 2026-12-24 07:01:38: the two hypotheses of the ladder step of root 2284 for the
  sixteen-offset readings at every level.
* 2475, 2026-12-24 07:14:32: the second rung of SU(2) from the sum over the pairs of the other
  choices of spins of the layer.
* 2476, 2026-12-24 07:16:49: the second rung of SU(2) from the near pairs of the other choices of
  spins and their conditional means.
* 2477, 2026-12-24 07:22:33: the two hypotheses of the ladder step of root 2284 for the stapled
  readings at every level, from the contraction of the stapled average modulo gradients.
* 2478, 2026-12-24 07:42:09: the mean over three sides of a square of SU(2) of its character with
  a member at the fourth side is a level at most 0.38 times the character at a member, on the
  window of the second rung.
* 2479, 2026-12-24 07:53:33: the law of the fifteen for the waves of a box, and the crossing
  number of light.
* 2480, 2026-12-24 08:14:04: the pin of a ladder level from two-sided ratios across clean screens,
  in the ladder's own letters.
* 2481, 2026-12-24 08:24:31: the mean over six links of the walk round two squares of SU(2) with
  far sides has a size at most 0.2888 at every outside field, on the window of the second rung,
  over any list with no repetition that holds the six links.
* 2482, 2026-12-24 08:28:09: the stapled average of the block step (root 485) is the stapled
  reading of root 1516; its contraction 17/36 modulo gradients on real and on Euclidean link
  fields; the two hypotheses of the ladder of root 2284 for the stapled readings at every level
  with no hypothesis on the reading.
* 2483, 2026-12-24 08:29:50: the moments of the annulus mean, in fixed orders, from bounds of the
  ladder's terms outside events.
* 2484, 2026-12-24 08:32:02: the Gaussian part of the exponent of a ladder from below by the
  parallel form of its top level, in the stapled readings of the kernel, with the coefficient of
  the curl form kept up to one additive term and no number of levels in the constants.
* 2485, 2026-12-24 09:02:54: the second mirror of the crossed box, and the endless world of one
  cold box.
* 2486, 2026-12-24 09:44:12: the form of j block steps of root 872 from below by the parallel form
  of its level, and by one multiple of the curl form, at every depth j, with no number of steps in
  the constants.
* 2487, 2026-12-24 09:46:48: the end of the hierarchy of every compact connected group is the
  constant weight, and its boxes of every side are cold there, from every setting, with no
  hypothesis on the law.
* 2488, 2026-12-24 09:48:32: the moments of the annulus mean with the top level supplied, from the
  moments of the ladder's terms below it.
* 2489, 2026-12-24 09:51:04: the end theorems of SU(2) with the moment bounds of the annulus mean,
  the steps of the two-point function and each four-point form.
* 2490, 2026-12-24 10:02:17: the end theorem of SU(2) on the bundle of root 2472 from the entered
  forms of the first premise that ask less than a cold schedule.
* 2491, 2026-12-24 10:12:11: the sector of a closed walk of any length through different sites in
  the spin expansion of the layer of SU(2).
* 2492, 2026-12-24 10:16:06: a cold two-loop schedule of SU(2) from each entered form of the first
  premise that asks less, as a statement of its own, and the end theorem of SU(2) on the bundle of
  root 2489 from those forms.
* 2493, 2026-12-24 10:23:21: the midpoint clause is the invariance of the correlators at a
  logarithmic resolution, at every number of points by itself.
* 2494, 2026-12-24 10:26:37: the bilinear curvature of SU(2) as the dot product of the Pauli
  readings of its two plaquettes.
* 2495, 2026-12-24 10:29:14: the end statement of every simply connected group with the moment
  bounds of the annulus mean, the law and the carry of the two-point function and the excess at
  the large rungs.
* 2496, 2026-12-24 10:32:56: the pair of two stress cubes of SU(2) at the scale of the lattice,
  with its kernel, its sign and its constant.
* 2497, 2026-12-24 10:38:05: the second mirror of the cube of a cold box, and along a cold
  schedule.
* 2498, 2026-12-24 10:42:48: the third cumulant through a ladder of rungs, an exact identity.
* 2499, 2026-12-24 10:48:12: the dual of the form of j block steps is exact at every depth.
* 2500, 2026-12-24 10:55:40: o(4) covariance of a finite family of many-point functions from one
  turn at short separations, with the matrices of any continuous representation.
* 2501, 2026-12-24 10:59:53: the Wick estimate for four signed Wilson currents of two colours in
  an axial chart.
* 2502, 2026-12-24 11:07:52: the cold sequence with summable two-loop steps from summable relative
  rates of the slope along the stapled tilt at the rungs of the two-loop orbit, and a cold
  two-loop schedule and the end theorem of SU(2) from them.
* 2503, 2026-12-24 11:10:12: the pairing of a current with the potential of another under the form
  of j block steps (kappa times the covariance of two observables of the Gaussian part of a level)
  is the pairing of the curls of the two finest potentials plus one local term for each step, and
  at a separation free of the depth the local terms vanish.
* 2504, 2026-12-24 11:12:33: the corner bilinears of the unit cube of SU(2) as pairs of signed
  currents in the axial chart.
* 2505, 2026-12-24 11:14:23: the joint weight of the bad cells of a block step from any fine
  weight.
* 2506, 2026-12-24 11:18:17: the kernel of a stress cube and two cubes in a cone round the axis,
  and the third cumulant of two cube fields and a stress cube of SU(2) there.
* 2507, 2026-12-24 11:20:17: the midpoint clause at one number of points is the invariance of the
  limits of the correlators under o(4).
* 2508, 2026-12-24 11:22:26: each zoom of the box stands alone.
* 2509, 2026-12-24 11:32:24: the open step, one zoom at a time.
* 2510, 2026-12-24 11:37:04: the end theorem of every simply connected group and a cold two-loop
  schedule of SU(2), from each zoom of the hierarchy alone.
* 2511, 2026-12-24 11:45:42: the moments of the annulus mean from weighted pairings of the field
  with functions of the outside.
* 2512, 2026-12-24 12:02:03: the turns of the plane from two mirrors, for functions of any number
  of points, when each insertion costs fewer than four powers of its spread.
* 2513, 2026-12-24 12:04:05: the evolutions along the two light rays of a datum whose spectrum
  lies in the cone.
* 2514, 2026-12-24 12:19:40: the cone of the spectrum of a vector that a second mirror reads.
* 2515, 2026-12-24 12:21:11: a function of labelled places of the plane with two mirrors turns by
  every angle.
* 2516, 2026-12-24 14:03:20: the form of j block steps satisfies the parallelogram law at every
  depth, and a potential solves the equation of the form.
* 2517, 2026-12-24 14:09:24: the pair of two corner bilinears of SU(2) in one chart and the
  lattice projection.
* 2518, 2026-12-24 14:14:03: the excess of the third cumulant of two cubes and a stress cube of
  SU(2) over its pairs, at the scale of the lattice, with no hypothesis.
* 2519, 2026-12-24 14:25:09: the rung numbers of the excess with the stress field as sums over the
  cells, and the component t00 of the stress field under the reflection of the time.
* 2520, 2026-12-24 14:27:08: the two-sided ratio of the means of a nonnegative pickup at two
  exteriors for layers with exponentially decaying couplings.
* 2521, 2026-12-24 14:30:57: the pair of two words of corner bilinears of SU(2) in one chart, with
  its kernel; the pseudoscalar field and the component (0, 1) of the stress field as words.
* 2522, 2026-12-24 14:33:21: the scale of the pair of two words of corner bilinears of SU(2) on
  the power window.
* 2523, 2026-12-24 14:40:34: the laws of the pseudoscalar field and of the component (0, 1) of the
  stress field of SU(2) at the scale of the lattice, with their constants and their signs.
* 2524, 2026-12-24 14:43:54: the form of j block steps is at least the curl form with the
  coefficient one, less terms in the squared norm of the maxwell current, at every depth.
* 2525, 2026-12-24 14:48:22: the excess of a third cumulant over its pairs for weighted sums over
  cells.
* 2526, 2026-12-24 14:51:46: tubes round the axis and the bounds of the cell pairs and triples
  over them.
* 2527, 2026-12-24 14:53:52: a chain of smeared insertions gains half the transverse dimension for
  each.
* 2528, 2026-12-24 15:01:10: the chart form of a conditional mean over a region for any positive
  fine weight.
* 2529, 2026-12-24 15:12:01: the levels of a function of a time and a length from its positivity
  in the mirror of the time, and the round function from two positivities.
* 2530, 2026-12-24 15:14:36: the floors of the reflected pairs of the pseudoscalar and stress
  fields of SU(2) from a carry.
* 2531, 2026-12-24 15:17:42: the form of j block steps on a profile of one coordinate is at least
  its squared increments with the coefficient one, less a multiple of its squared second
  increments that is free of the depth.
* 2532, 2026-12-24 15:21:45: the excess at the large rungs with the stress field from the laws of
  the cells of the rungs.
* 2533, 2026-12-24 15:25:21: the excess for weighted sums over three thin tubes of SU(2), at the
  scale of the lattice, with no hypothesis.
* 2534, 2026-12-24 15:27:24: the covariance of the stapled block kernel under the permutations of
  the axes.
* 2535, 2026-12-24 15:30:23: positive sums of a kernel summed along paths against a weight.
* 2536, 2026-12-24 15:33:29: the ratio of the chart means of an annulus at two exteriors for any
  positive fine weight.
* 2537, 2026-12-24 15:36:32: the stapled average of a profile of one coordinate is the profile of
  its pair sums plus a gradient, and the form of j + 1 block steps on the profile of the pair sums
  is at most the form of j block steps on the profile.
* 2538, 2026-12-24 15:41:47: the invariance under o(4) of a function of one separation from its
  positivity in two mirrors.
* 2539, 2026-12-24 15:45:16: the limits of the correlators of the cube field have two mirrors and
  the symmetries of the lattice, for words of any length.
* 2540, 2026-12-24 15:56:26: the laws of the cells of the large rungs from one level and the
  carries of its cell numbers.
* 2541, 2026-12-24 16:06:55: the bounds of the six numbers of single cells of SU(2) on the axis,
  and the comparison under carries.
* 2542, 2026-12-24 16:13:33: the law of the difference of two curvature components of SU(2) at the
  scale of the lattice.
* 2543, 2026-12-24 16:18:50: the form of j block steps on a real profile of one coordinate is at
  most its squared increments plus a sixth of its squared second and third increments, at every
  depth; with the lower side the classical stiffness of the tower on profiles is one from both
  sides.
* 2544, 2026-12-24 16:21:57: the reflection asymptotics from shift differences, with coefficients
  that may grow.
* 2545, 2026-12-24 16:33:42: the form of j block steps is unchanged by the shifts of the lattice,
  and so is its polar on single links.
* 2546, 2026-12-24 16:35:19: sum rules of the two regularity predicates of exponentially coupled
  layers.
* 2547, 2026-12-24 16:37:39: the form of j block steps on a real profile of one coordinate is at
  least its squared increments with the coefficient one plus a coefficient times its squared
  second increments, at every depth, by the chain of the potentials of its maxwell current in
  closed form.
* 2548, 2026-12-25 01:52:00: the reduction of the free base tower at the class law with growing
  curvature multipliers.
* 2549, 2026-12-25 02:01:36: the laws of the cells of the large rungs from one level with the
  carries of the pair of the stress field and of the triple up to a factor of the stress field of
  the rung.
* 2550, 2026-12-25 02:16:43: the tower statement at the class law with growing curvature
  multipliers, and its two welds.
* 2551, 2026-12-25 02:23:09: the excess at the large rungs of SU(2) from the carries of its three
  cell numbers on the axis.
* 2552, 2026-12-25 02:27:36: the end theorem of SU(2) with the annulus moments, the two-point
  steps and the carries of the stress excess on the axis.
* 2553, 2026-12-25 02:31:51: the tower with the four kinds of curvature rows, and its laws at the
  class with growth.
* 2554, 2026-12-25 02:34:43: the rows of the tower with four kinds at the two tags of the
  difference of curvature components.
* 2555, 2026-12-25 02:44:13: the end theorems of the library at the tower statement with growing
  curvature multipliers.
* 2556, 2026-12-25 03:01:50: the third floor of the tower with four kinds from the pair of the
  difference field, and its state.
* 2557, 2026-12-25 03:08:22: the first member of conjunct 43 for the four-kind tower of SU(2) from
  the carry of the pair of the difference field.
* 2558, 2026-12-25 03:16:41: the excess at the large rungs from the smeared numbers of one level
  and their carries.
* 2559, 2026-12-25 03:22:34: the excess at the large rungs of SU(2) from the carries of the
  smeared numbers on the axis, and the end theorem of SU(2) with them.
* 2560, 2026-12-25 03:25:01: the reduction of the free base tower with growing curvature
  multipliers at a base exponent.
* 2561, 2026-12-25 03:30:14: the tower statement with growing curvature multipliers at a base
  exponent.
* 2562, 2026-12-25 03:35:14: the end theorems of the library at the tower statement with growth at
  a base exponent.
* 2563, 2026-12-25 03:37:00: a family of many-point functions of the four-space with two mirrors
  and the symmetries of the lattice is invariant under o(4), at every number of points.
* 2564, 2026-12-25 03:39:21: the laws of the tower with four kinds at the class with growth at a
  base exponent.
* 2565, 2026-12-25 03:43:19: the carries of the smeared numbers on the axis from their steps over
  single rungs.
* 2566, 2026-12-25 03:45:32: conjuncts 41 and 42 for the four-kind tower of SU(2) from the two
  carries.
* 2567, 2026-12-25 03:48:48: the tower statement at a base exponent for SU(2) from three carries
  and its other conjuncts.
* 2568, 2026-12-25 04:04:11: the midpoint clause of the second premise at every number of points
  from a product bound and a common modulus of the correlators, along a cold schedule, and the end
  theorem in that form.
* 2569, 2026-12-25 04:09:07: the end theorem of SU(2) with three tower carries and the remaining
  conjuncts of the named tower in the place of the tower statement.
* 2570, 2026-12-25 04:11:14: the carries of the three tower pairs of SU(2) from their steps over
  single rungs.
* 2571, 2026-12-25 04:18:47: five statements in the place of the remaining conjuncts of the tower
  statement.
* 2572, 2026-12-25 04:22:19: the end theorem of SU(2) with steps over single rungs and the five
  statements of the tower.
* 2573, 2026-12-25 04:41:58: the pair of a centred field from the bound of its annulus conditional
  on an event.
* 2574, 2026-12-25 04:44:08: the carries of the three tower pairs of SU(2) from steps at
  infinitely many levels, and the end theorem with them.
* 2575, 2026-12-25 04:49:24: the pair of a raw channel of a tower from the bound of its annulus
  conditionals.
* 2576, 2026-12-25 05:43:40: the end theorem of SU(2) on every base tower of the class with the
  two rows the carries read.
* 2577, 2026-12-25 06:49:51: the lattice stress field with the sign of its diagonal components
  changed.
* 2578, 2026-12-25 06:55:12: floors of the reflected pairs on every base tower with a free
  off-diagonal stress factor.
* 2579, 2026-12-25 08:06:39: the lattice stress field of SU(2) on constant fields of one colour,
  and the law of a tensor at the second order.
* 2580, 2026-12-25 08:23:48: no pair of positive multipliers makes the second order of the stress
  row turn as a tensor.
* 2581, 2026-12-25 09:03:52: every limit of the two-point functions of the rungs is invariant
  under o(4), from the two mirrors, the moment bounds of the annulus and the coarse law at short
  distances.
* 2582, 2026-12-25 09:11:34: further laws of the lattice stress field with the sign of its
  diagonal changed.
* 2583, 2026-12-25 09:20:28: the quotient of two pickups of the inner block of exponentially
  coupled layers.
* 2584, 2026-12-25 09:32:42: the midpoint clause from the product bound from three points on,
  along a cold schedule, and the end theorem in that form.
* 2585, 2026-12-25 09:43:10: the four pairings of the stress excess on the axis from the carry of
  the two-point function.
* 2586, 2026-12-25 09:49:55: the quotient of two pickups of an annulus at two exteriors and two
  coarse fields, with pickups that read every shell.
* 2587, 2026-12-25 10:10:27: the pairing of a field with a function of the outside splits through
  the levels of a ladder.
* 2588, 2026-12-25 10:18:15: the exact law of the pull through j levels of a real current that
  annihilates the closed fields.
* 2589, 2026-12-25 10:45:34: the pairing of two functions of the finest field as covariances of
  one block step at the weight of each level.
* 2590, 2026-12-25 10:48:16: the crossing lift.
* 2591, 2026-12-25 10:50:17: the regional chart potential and the mean over a set of links of a
  step at any fine weight, each defined through the object on file, and the clean collar of a
  region.
* 2592, 2026-12-25 10:53:38: the covariance of the top level of a pairing across selected annuli.
* 2593, 2026-12-25 11:43:32: the Gaussian bounds of a Lipschitz pickup on the chart set of a
  region for any positive fine weight.

| root | module |
|---|---|
| 1265 | `OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D` |
| 1266 | `PlaquetteEnergySumsClusterInTheVarianceFormOnEveryLargeTorus4D` |
| 1267 | `WilsonExpectationAsANormalisedDensityOnFieldsWrittenSiteBySite4D` |
| 1268 | `ConvergenceOnADenseSetWithOneSeminormBoundIsConvergenceEverywhere` |
| 1269 | `OutsideStatementOfTheContinuumLimitOfSU2AndItsLatticeMeasure4D` |
| 1270 | `ColdBoxesAlongTheOutsideCouplingsGiveTheGapOfTheOutsideLimit4D` |
| 1271 | `SeparatedTensorsOfTheOutsideStatementAreFlatAtCollisions4D` |
| 1272 | `TheGapOfTheOutsideLimitAlongItsOwnTimeAxis4D` |
| 1273 | `TheReflectedPairingOfTheOutsideStatementIsASymmetricPositiveForm4D` |
| 1274 | `TheSchwingerFunctionsOfTheOutsideStatementGrowPolynomiallyAlongTimeTranslations4D` |
| 1275 | `TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D` |
| 1276 | `ColdBoxesAlongTheOutsideCouplingsAreColdBoxesAtUnboundedCouplings4D` |
| 1277 | `TheOsterwalderSchraderDatumOfTheOutsideLimitIsNotTheVacuumAlone4D` |
| 1278 | `ThePartialDerivativesOfTheOutsideStatementPassThroughSumsAndConvolutions4D` |
| 1279 | `TestsCarriedByDistinctPointsAreLimitsOfSumsOfSeparatedTensors4D` |
| 1280 | `IteratedLineDerivativesAlongListsAndTheirProductBound4D` |
| 1281 | `FlatTestsOfTheOutsideStatementAreLimitsOfTestsCarriedByDistinctPoints4D` |
| 1282 | `TheOutsideLimitOnEveryFlatTestIsFixedByItsLatticeMoments4D` |
| 1283 | `OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D` |
| 1284 | `UVAveragedDobrushinAndWeylAnisotropy4D` |
| 1285 | `FreeLandingColdCrossoverAndBulkCoexistenceFoil4D` |
| 1286 | `DynamicCenteredDuhamelFTC4D` |
| 1287 | `PureUVCellAveragedSymanzikIsotropyAndUrsell4D` |
| 1288 | `S3MeridianW1AndKeptDobrushinRow4D` |
| 1289 | `KeptWireFatBlockRGKernel4D` |
| 1290 | `MultiscaleWeylMidpointAndStressWardNoetherBridge4D` |
| 1291 | `BoostTRDVZeroInteriorEntropyAndSchur4D` |
| 1292 | `MetricLipschitzDobrushinAndS3Meridian4D` |
| 1293 | `KantorovichDobrushinAndS3Hessian4D` |
| 1294 | `UVBrillingerCumulantAndGoodEventAF4D` |
| 1295 | `SquareRootPlaquetteCurvatureAndTask6Fix4D` |
| 1296 | `PeriodicWalshTwistAndSUNFrustratedBarrier4D` |
| 1297 | `StapledPolymerTwoLoopTrajectoryAndTransfer4D` |
| 1298 | `CentrelessFluxVoidAndE8Group4D` |
| 1299 | `Su2HeatBathTuran` |
| 1300 | `AdaptiveResolventAndFrobeniusSphereDominance4D` |
| 1301 | `MultiChannelTensorSO4Dim6Suppression4D` |
| 1302 | `PerfectDecimationBesselConcavityAndBCStarNematic4D` |
| 1303 | `ColdStepContractReading4D` |
| 1304 | `MCLU4aAndUrsellBridge` |
| 1305 | `FluxSurfaceGasStarTableAndColdWindowStatement4D` |
| 1306 | `SingleStepCurvedSaddleAndClusterPushforward4D` |
| 1307 | `DyadicWrappingMonotonicityAndPolymerReblockStep4D` |
| 1308 | `SmallFieldPolymerReblockAndFormBWeld4D` |
| 1309 | `IteratedFineCubeScheduleAndColdBoxFloor4D` |
| 1310 | `IntrinsicOrbitLaplacianAndBanachStep4D` |
| 1311 | `CoarseSmallFieldCutoffAndPeierlsMismatch4D` |
| 1312 | `BalabanThreeZoneCutoffAndDressedAnnulus4D` |
| 1313 | `SymanzikRectDominationAndDressedCutoffRemoval4D` |
| 1314 | `NonTreeChartLocalizationAndSaddleSplit4D` |
| 1315 | `CoarseBlockBackgroundActionAndChartCutoff4D` |
| 1316 | `LocalCellPolymerPartitionAndVolumeFreeNonChart4D` |
| 1317 | `SmoothQuarterAngleBackgroundAndSaddleRelaxation4D` |
| 1318 | `CovariantQuarterSaddleActionAndNonlinearRelaxation4D` |
| 1319 | `CurvedQuarterSaddleFluctuationExpansion4D` |
| 1320 | `CurvedStapledKernelNormalizationAndGaussianSaddle4D` |
| 1321 | `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` |
| 1322 | `AdjointRPAndPfaffianTwistDeletion4D` |
| 1323 | `TwoLoopSandwichIncrementWindowAndThresholdAboveALargeStep4D` |
| 1324 | `StandingWaveOfTheBoxRelativeToTheUprightConfiguration4D` |
| 1325 | `ComparisonOfABoxReadThroughAnIsometryOfItsWaveSpace4D` |
| 1326 | `TwistRatioOfTheIsingGaugeTotalFallsWithTheDial4D` |
| 1327 | `ForwardStepAtTheLastColdCouplingsGivesColdBoxesAtUnboundedCouplings4D` |
| 1328 | `ComparisonContinuedToComplexCouplingsGivesColdBoxesAtUnboundedCouplings4D` |
| 1329 | `PartitionFunctionsFreeOfZerosNearTheRealCouplingsGiveColdBoxesAtUnboundedCouplings4D` |
| 1330 | `AbsenceOfZerosOfThePartitionFunctionsAloneGivesColdBoxesAtUnboundedCouplings4D` |
| 1331 | `ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D` |
| 1332 | `ExactCurvedWilsonHessianAndParamagneticSplit4D` |
| 1333 | `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D` |
| 1334 | `InverseSquareKnabeAndPinnedBoxBismutWard4D` |
| 1335 | `ZeroModeCommutatorSimonBartaGap4D` |
| 1336 | `LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D` |
| 1337 | `ParamagneticResolventFloorAndSpectralLogDetSplit4D` |
| 1338 | `CurrentStateToMillennium4D` |
| 1339 | `VarianceOfTheActionKeepsTheZerosOfTheBoxTotalsOffTheRealAxisAndTheDensityReadings4D` |
| 1340 | `HardPartsProved4D` |
| 1341 | `RemainingPillarsProved4D` |
| 1342 | `CurvedBlockHessianCubicControlAndLocalBoxStability4D` |
| 1343 | `GeneralSimpleLieParaSplit4D` |
| 1344 | `Section5ToIntegralBridge4D` |
| 1345 | `SquareDeficitThirdOrderAndFrames4D` |
| 1346 | `WeitzenbockSplitAndHaarJacobian4D` |
| 1347 | `BalabanBlockPropagatorCoercivity4D` |
| 1348 | `BalabanShermanMorrisonAndTomboulisDecimation4D` |
| 1349 | `LogBlock` |
| 1350 | `WilsonBlock` |
| 1351 | `WilsonRemainder` |
| 1352 | `WilsonTilt` |
| 1353 | `WilsonInduction` |
| 1354 | `WilsonAccuracy` |
| 1355 | `WilsonTrace` |
| 1356 | `SignedContact` |
| 1357 | `SignedTwoLoop` |
| 1358 | `SignedArea` |
| 1359 | `SignedUniform` |
| 1360 | `SignedDensity` |
| 1361 | `SignedWindow` |
| 1362 | `ObstructionsAAndBFrontier4D` |
| 1363 | `CurlChannelOfTheBoxAndBlockForm4D` |
| 1364 | `FinalCurrentStateToClayStandard4D` |
| 1365 | `AssemblyLimitDataOnTheComplexNumbers4D` |
| 1366 | `ColdBoxesAlongTheOrbitAtEverySize4D` |
| 1367 | `ColdOrbitOfTheWilsonComparison4D` |
| 1368 | `TwoWallsToClayStandard4D` |
| 1369 | `FinishLineUnificationAndReduction4D` |
| 1370 | `UnifiedColdRouteAtTheWilsonComparison4D` |
| 1371 | `SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D` |
| 1372 | `TwoWallsAtTheWilsonComparison4D` |
| 1373 | `TwoWallsToClayMillennium4D` |
| 1374 | `ParamagneticWholeFieldOfALieSubalgebraFrame4D` |
| 1375 | `TwoWallsToClayMillenniumAtTheWilsonComparison4D` |
| 1376 | `ComparisonStepFromTheLogarithmsOfTheTwoTotals4D` |
| 1377 | `AffineNodeDeletionAndRankFourBuildingHecke` |
| 1378 | `TwoHalvesOfATwoFormAndAxisReflection4D` |
| 1379 | `BoxFluctuation` |
| 1380 | `WilsonSixPairs` |
| 1381 | `FiniteWilsonCost` |
| 1382 | `OSSupport` |
| 1383 | `PositiveTimeMillennium4D` |
| 1384 | `SlopeAtTheBarFromTheSizesOfTheTwoTotalsOffTheDial4D` |
| 1385 | `TheTwoTotalsNearTheDialAndAFourthPowerGain4D` |
| 1386 | `WilsonChart` |
| 1387 | `WilsonCosine` |
| 1388 | `WilsonDeterminant` |
| 1389 | `UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D` |
| 1390 | `CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D` |
| 1391 | `BlockIntegralRankMTailAndLinearTransport4D` |
| 1392 | `VolumeFreeComparisonPerturbationAndBulkCancellation4D` |
| 1393 | `TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D` |
| 1394 | `CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D` |
| 1395 | `BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D` |
| 1396 | `BrydgesKennedyForestFormulaAndSmallFieldCluster4D` |
| 1397 | `TruncatedClusterPatchExponentiationAndUMSTDischarge4D` |
| 1398 | `EvenOddLogCoshJensenAndTwoLoopCumulantBound4D` |
| 1399 | `FrameOfAFaithfulCarrierAndParamagneticWholeField4D` |
| 1400 | `MultiscaleUVRGBlockPolymerEngine4D` |
| 1401 | `GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D` |
| 1402 | `GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D` |
| 1403 | `SparseWilson4D` |
| 1404 | `SU2WilsonVariance4D` |
| 1405 | `SparseWilsonResponse4D` |
| 1406 | `RepairedWall1ClayCompleteBridge4D` |
| 1407 | `CrossoverColdWindowKantorovichEngine4D` |
| 1408 | `ParamagneticAndQuarticSplitOfTheSlopeAndDivergenceOfInvariantGradients4D` |
| 1409 | `GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D` |
| 1410 | `GaussianClusterActivityFromAnyBlockAndThePinnedSum4D` |
| 1411 | `ColdOrbitFromTheMomentTestsAndTheSlopeFormOfTheTest4D` |
| 1412 | `GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D` |
| 1413 | `KampyleAdelicAmplitudes` |
| 1414 | `MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D` |
| 1415 | `ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D` |
| 1416 | `HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D` |
| 1417 | `ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D` |
| 1418 | `ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D` |
| 1419 | `GaussianBlocksCarriedToACopyOfTheCoordinates4D` |
| 1420 | `LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D` |
| 1421 | `GaussianBlocksOfADoubleCoverWithSlabsAgainstTwiceTheBase4D` |
| 1422 | `GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D` |
| 1423 | `SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D` |
| 1424 | `LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D` |
| 1425 | `SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D` |
| 1426 | `CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D` |
| 1427 | `ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D` |
| 1428 | `LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D` |
| 1429 | `SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D` |
| 1430 | `FinnerInequalityOnAProductOfProbabilitySpaces4D` |
| 1431 | `MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D` |
| 1432 | `ClosedClustersOfLocalWeightsWithConditionalMeanOne4D` |
| 1433 | `SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D` |
| 1434 | `LanglandsDualBionAsymmetry` |
| 1435 | `LusztigFourierUniversal` |
| 1436 | `StandardModelGroupInSU5` |
| 1437 | `GarlandLinkGapAndNonAbelianCone` |
| 1438 | `SlabOfCommutingProjectors` |
| 1439 | `ThreeGaugePredicatesIndependent` |
| 1440 | `ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D` |
| 1441 | `ComparisonStepFromThePolymerRemainderOfABlockKernel4D` |
| 1442 | `ComparisonStepAfterACommonBlockKernel4D` |
| 1443 | `BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D` |
| 1444 | `BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D` |
| 1445 | `FloorOfTheBlockAveragedCovariancesAndTheBlockAveragedLaplacian4D` |
| 1446 | `ComparisonStepWithCutOffsOfTheCoarseConfigurations4D` |
| 1447 | `BlockAverageOfALatticeOperatorOnPlaneWaves4D` |
| 1448 | `ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D` |
| 1449 | `ComparisonStepAtPulledBackConfigurations4D` |
| 1450 | `ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D` |
| 1451 | `EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D` |
| 1452 | `CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D` |
| 1453 | `ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D` |
| 1454 | `SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D` |
| 1455 | `ConditionalMomentThroughATowerOfPathBlockKernels4D` |
| 1456 | `StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D` |
| 1457 | `IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D` |
| 1458 | `GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D` |
| 1459 | `SchurFormOfTheBlockStepAtThePeriodicImageOfAHalfBoxField4D` |
| 1460 | `GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D` |
| 1461 | `LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D` |
| 1462 | `GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D` |
| 1463 | `StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D` |
| 1464 | `KampylePadicIntegrals` |
| 1465 | `KampyleRealPlace` |
| 1466 | `F4Spin9DoorOnThe26` |
| 1467 | `ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D` |
| 1468 | `WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D` |
| 1469 | `CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D` |
| 1470 | `MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D` |
| 1471 | `EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D` |
| 1472 | `RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D` |
| 1473 | `ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D` |
| 1474 | `SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D` |
| 1475 | `StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D` |
| 1476 | `SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D` |
| 1477 | `StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D` |
| 1478 | `ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D` |
| 1479 | `RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D` |
| 1480 | `StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D` |
| 1481 | `StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D` |
| 1482 | `WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D` |
| 1483 | `StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D` |
| 1484 | `ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D` |
| 1485 | `StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D` |
| 1486 | `DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D` |
| 1487 | `ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D` |
| 1488 | `FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D` |
| 1489 | `CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D` |
| 1490 | `StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D` |
| 1491 | `CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D` |
| 1492 | `CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D` |
| 1493 | `FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D` |
| 1494 | `CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D` |
| 1495 | `FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D` |
| 1496 | `FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D` |
| 1497 | `CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D` |
| 1498 | `QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D` |
| 1499 | `OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D` |
| 1500 | `CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D` |
| 1501 | `SignedWilsonIntervals4D` |
| 1502 | `SparseWilsonGrid4D` |
| 1503 | `FullEnergySpectrum4D` |
| 1504 | `MixedDomainFields4D` |
| 1505 | `OnePhysicalTorusSequence4D` |
| 1506 | `CompleteTheoryFromTheSparseGridMinimum4D` |
| 1507 | `SU2DecimatedInterval` |
| 1508 | `SU2Interval2413` |
| 1509 | `PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D` |
| 1510 | `FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D` |
| 1511 | `TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D` |
| 1512 | `FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D` |
| 1513 | `TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D` |
| 1514 | `PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D` |
| 1515 | `FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D` |
| 1516 | `StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D` |
| 1517 | `TopOfTheGaussianTowerSettlesAtAGeometricRate4D` |
| 1518 | `SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D` |
| 1519 | `StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D` |
| 1520 | `SU2StapledNormalizer4D` |
| 1521 | `KantorovichComparisonOfTwoGibbsWeightsOnAStar4D` |
| 1522 | `CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D` |
| 1523 | `OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D` |
| 1524 | `KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D` |
| 1525 | `ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D` |
| 1526 | `TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds` |
| 1527 | `FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution` |
| 1528 | `DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D` |
| 1529 | `ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D` |
| 1530 | `HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D` |
| 1531 | `CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D` |
| 1532 | `OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D` |
| 1533 | `NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D` |
| 1534 | `OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D` |
| 1535 | `BlockCentreOfSU2FromTheTransportsOfACell4D` |
| 1536 | `HaarIdentityOfTheCentredStapledKernel4D` |
| 1537 | `SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D` |
| 1538 | `OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D` |
| 1539 | `OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D` |
| 1540 | `NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D` |
| 1541 | `TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D` |
| 1542 | `ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D` |
| 1543 | `SparseWilsonCubeCorrelators4D` |
| 1544 | `CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D` |
| 1545 | `GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D` |
| 1546 | `LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D` |
| 1547 | `HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D` |
| 1548 | `CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D` |
| 1549 | `OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D` |
| 1550 | `NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D` |
| 1551 | `TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D` |
| 1552 | `TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D` |
| 1553 | `ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D` |
| 1554 | `SU2CentredStapleCoercivity4D` |
| 1555 | `FullPlaquetteExponentForTheWilsonAnnulus4D` |
| 1556 | `VariableSharpnessOfTheStapledJet4D` |
| 1557 | `WilsonStapleRadialResponse4D` |
| 1558 | `DerivativeOfTheCentredPathOfSU2AtTheIdentity4D` |
| 1559 | `CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D` |
| 1560 | `CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D` |
| 1561 | `InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D` |
| 1562 | `FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D` |
| 1563 | `SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D` |
| 1564 | `OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D` |
| 1565 | `AngularCompensationInTheWilsonBlock4D` |
| 1566 | `TiltedMeansUnderAVarianceBoundOfTheTiltingFunction` |
| 1567 | `LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D` |
| 1568 | `TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D` |
| 1569 | `ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D` |
| 1570 | `OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D` |
| 1571 | `NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D` |
| 1572 | `TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D` |
| 1573 | `TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D` |
| 1574 | `TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D` |
| 1575 | `TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D` |
| 1576 | `ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D` |
| 1577 | `GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates` |
| 1578 | `GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage` |
| 1579 | `CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D` |
| 1580 | `ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D` |
| 1581 | `KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D` |
| 1582 | `ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D` |
| 1583 | `ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D` |
| 1584 | `VariableSharpnessStepOfTheCentredMapOnTheInstrument4D` |
| 1585 | `OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D` |
| 1586 | `WilsonAngularVariance4D` |
| 1587 | `NormalizedSparseWilsonAnnulus4D` |
| 1588 | `AllRadiiUnderTheRestrictedWilsonLaw4D` |
| 1589 | `SourceThroughTwoWilsonBlocks4D` |
| 1590 | `MicroscopicSourceOfTheSecondWilsonStiffness4D` |
| 1591 | `SignedSourcesOfTwoWilsonBlocks4D` |
| 1592 | `RetainedWilsonResponsesWithFixedLinks4D` |
| 1593 | `AnnulusCubeSourceThroughTwoWilsonBlocks4D` |
| 1594 | `CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D` |
| 1595 | `FiniteSourceBoundsThroughTwoWilsonBlocks4D` |
| 1596 | `ThreeResponsesOfOneWilsonCubeSource4D` |
| 1597 | `TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D` |
| 1598 | `AdjointTransportOfWilsonInsertionsAtEveryDepth4D` |
| 1599 | `MixedWilsonSourcesAtEveryDepth4D` |
| 1600 | `MicroscopicStiffnessAtArbitraryWilsonDepth4D` |
| 1601 | `DyadicMomentsToExponentialTailsAndIntegrals4D` |
| 1602 | `OneFixedSparseEventForAllAnnulusStrengths4D` |
| 1603 | `NestedBallTowerForBoundedMeasurableWilsonInsertions4D` |
| 1604 | `RestrictedAnnulusMomentFromFiniteWilsonOrders4D` |
| 1605 | `RestrictedWilsonTowerAtEveryExterior4D` |
| 1606 | `StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D` |
| 1607 | `SpanningAnnulusEstimateFromFiniteRestrictedOrders4D` |
| 1608 | `DyadicTransportAndDualityForRestrictedWilsonSources4D` |
| 1609 | `FiniteMeasureResponseAndSharpWilsonSourceWindow4D` |
| 1610 | `HardRestrictionsThroughTheWilsonBlockKernels4D` |
| 1611 | `UniformJetBoundsOnTheWilsonBackgroundSteps4D` |
| 1612 | `EveryRetainedConfigurationHasPositiveWilsonBallMass4D` |
| 1613 | `TwoBlockedLogarithmsOfTheRestrictedWilsonAnnulus4D` |
| 1614 | `SchurBoundAndWeightForBothOrdersOfTheCentredReading4D` |
| 1615 | `RestrictedBallJensenForEveryWilsonMoment4D` |
| 1616 | `RowAndColumnBoundsForTheCentredWilsonWalks4D` |
| 1617 | `ProjectedMarkOnInnerWilsonBallMoments4D` |
| 1618 | `AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D` |
| 1619 | `UniformBoundsForTheStapledAndCentredJetAverages4D` |
| 1620 | `ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D` |
| 1621 | `AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D` |
| 1622 | `QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D` |
| 1623 | `OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D` |
| 1624 | `UniformOperatorBoundsOnAllWilsonAliasSums4D` |
| 1625 | `AbsoluteJetBoundsForTheWilsonPathAndCentreWeights4D` |
| 1626 | `SmoothingAndConservationOfIntegrableWilsonSources4D` |
| 1627 | `FiniteDyadicTestsForAllIntermediateWilsonRadii4D` |
| 1628 | `AllLevelsOfTheCentredWilsonFourierReading4D` |
| 1629 | `FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D` |
| 1630 | `RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D` |
| 1631 | `FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D` |
| 1632 | `AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D` |
| 1633 | `UniformRowAndColumnSumsOfTheCentredMapAndItsAdjoint4D` |
| 1634 | `JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D` |
| 1635 | `OneAndTwoDifferencesOnTheFreeVectorPropagator4D` |
| 1636 | `QuadraticDoublingRemainderForWilsonPhaseProducts4D` |
| 1637 | `AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D` |
| 1638 | `ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D` |
| 1639 | `TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D` |
| 1640 | `AProjectedTestUnderTwoSourceDependentWilsonBlockings4D` |
| 1641 | `IntegrableInsertionsAtEverySecondWilsonField4D` |
| 1642 | `ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D` |
| 1643 | `AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D` |
| 1644 | `ALinearDeficitBudgetForBothWilsonCollarRegimes4D` |
| 1645 | `TheProjectedAnnulusTestIsExteriorToEveryInteriorWilsonSlice4D` |
| 1646 | `SignedErrorUnderEveryLaterStapledWilsonIntegration4D` |
| 1647 | `TheCentredFourierMultiplierGainsTheParentDifference4D` |
| 1648 | `UniformWeightedContractionOfTheActualCentredWilsonReadings4D` |
| 1649 | `EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D` |
| 1650 | `SecondFourthAndGrowingAnnulusMomentsAfterTwoWilsonIntegrations4D` |
| 1651 | `ConditionalCovarianceAndEndpointProductOfTheBlockedWilsonResponse4D` |
| 1652 | `SixteenSignedChildrenOfEachAntiperiodicWilsonFrequency4D` |
| 1653 | `FirstAndSecondWilsonVerticesAsPhaseFunctionsOfSixVariables4D` |
| 1654 | `FreeLinkComparisonForTheExactStapledWilsonNormalizer4D` |
| 1655 | `AllSecondHarmonicsOfTheAntiperiodicWilsonInstrument4D` |
| 1656 | `TheExteriorTestCostOfReplacingAWilsonSliceByItsReference4D` |
| 1657 | `MatrixProductsOnTheGraphOfAWilsonMomentumShift4D` |
| 1658 | `MomentumTranslationsCommuteWithTheWilsonAliasProjection4D` |
| 1659 | `AFreeExponentialBudgetForEveryWilsonCellAndItsFourLinks4D` |
| 1660 | `LinearBoundForTheWilsonIntertwiningSymbolBetweenTwoFreeInverses4D` |
| 1661 | `OneWeightForTheCentredWilsonTowerAtAllDepths4D` |
| 1662 | `BlockDiagonalActionOfTheCentredWilsonReadingInFrequencySpace4D` |
| 1663 | `UniformExponentialMomentForTheActualStapledWilsonLink4D` |
| 1664 | `ScalingAndDirectSumsOfTheActualWilsonPropagatorDefects4D` |
| 1665 | `UniformFirstAndSecondDispersionEstimatesForTheWilsonVertices4D` |
| 1666 | `TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D` |
| 1667 | `BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D` |
| 1668 | `DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D` |
| 1669 | `ConvergenceOfTheCentredWilsonTowerAtSecondOrder4D` |
| 1670 | `JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D` |
| 1671 | `PeriodicComparisonOfTheCentredWilsonFluctuationAtSecondOrder4D` |
| 1672 | `JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D` |
| 1673 | `AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D` |
| 1674 | `NormalizedReplicaIdentityForTheWilsonMeasure4D` |
| 1675 | `OneLoopCurvatureMatchingOfTheCentredWilsonStep4D` |
| 1676 | `ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D` |
| 1677 | `LocalAngularCancellationForWilsonInsertions4D` |
| 1678 | `SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D` |
| 1679 | `AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D` |
| 1680 | `LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D` |
| 1681 | `VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D` |
| 1682 | `InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D` |
| 1683 | `AxialHaarCancellationInTheSignedWilsonComparison4D` |
| 1684 | `TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D` |
| 1685 | `LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D` |
| 1686 | `SecondBlockingAndUniformRemaindersOfTheWilsonCurvature4D` |
| 1687 | `PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D` |
| 1688 | `LocalRigidityOfSurvivingWilsonTransferModes4D` |
| 1689 | `OnePinnedSliceAndTheWilsonVacuumFraction4D` |
| 1690 | `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D` |
| 1691 | `FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D` |
| 1692 | `UniformGaugeProjectionOfTheFullWilsonSlab4D` |
| 1693 | `RestrictedWilsonShellEnergyAndTheRunningCoupling4D` |
| 1694 | `ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D` |
| 1695 | `ConditionalHaarEstimateForStraightWilsonTransports4D` |
| 1696 | `SeparatedWilsonInsertionsAcrossSelectedAnnuli4D` |
| 1697 | `PrescribingStraightHolonomiesInTheWilsonComparison4D` |
| 1698 | `FirstRetainedContributionToTheWilsonShellGains4D` |
| 1699 | `StraightWilsonConstraintsAsAMixedPlaquetteSpinIntegral4D` |
| 1700 | `WilsonShellEnergyFromOneSeparatedPair4D` |
| 1701 | `ExcludingTheNearFlatTailOfTheWilsonComparison4D` |
| 1702 | `OscillatingCorrectionsAndTheWilsonShellSum4D` |
| 1703 | `ACommonEnergyWindowForTheTwoWilsonBoxes4D` |
| 1704 | `RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D` |
| 1705 | `AntiConcentrationOfTheWilsonActionByDirectedLinkRotations4D` |
| 1706 | `ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D` |
| 1707 | `UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D` |
| 1708 | `ExteriorPredictionThroughTheRetainedWilsonField4D` |
| 1709 | `TotalVariationUnderTranslationOfTheWilsonAction4D` |
| 1710 | `ReflectionEstimateForMovingWilsonDirections4D` |
| 1711 | `ConsecutiveHaarVolumeDiscrepanciesInTheWilsonComparison4D` |
| 1712 | `ManyPrescribedRectangleHolonomiesAtEverySiteOfTheWilsonLaw4D` |
| 1713 | `ExponentialMomentsOfTransportedWilsonCurrents4D` |
| 1714 | `CovariantGradientGapOnTypicalSU2WilsonFields4D` |
| 1715 | `PauliCurrentsAndTheConditionalWilsonCubeEnergy4D` |
| 1716 | `ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D` |
| 1717 | `ConditionalExponentialSquareOfWilsonLinkForces4D` |
| 1718 | `TheQuadraticForceTestForDissipationInAWilsonShell4D` |
| 1719 | `SimultaneousRightTranslationsOfTheWilsonTransferLaw4D` |
| 1720 | `ConditionalWilsonIdentitiesInTransportedPauliFrames4D` |
| 1721 | `FourthPowerCostOfIndependentRotationsInTheWilsonLaw4D` |
| 1722 | `TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D` |
| 1723 | `TheSignedBianchiEstimateForConditionalWilsonCurvature4D` |
| 1724 | `StraightTransportsBetweenTwoPrescribedWilsonSlices4D` |
| 1725 | `TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D` |
| 1726 | `DiscreteHarmonicAveragingOnFourDimensionalShells` |
| 1727 | `ThermalWeightDetectedByAllStraightWilsonTransports4D` |
| 1728 | `TwoSpatialAveragesForTheWilsonShellEnergy4D` |
| 1729 | `ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D` |
| 1730 | `ACommonWilsonModeForAllExteriorTransportTests4D` |
| 1731 | `ExactContactOfTwoDiscreteHarmonicAverages4D` |
| 1732 | `SimultaneousLocalRotationResponsesOfTheWilsonTransition4D` |
| 1733 | `CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D` |
| 1734 | `UniformFourthMomentOfTransportedPauliCurrentsOnACut4D` |
| 1735 | `HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D` |
| 1736 | `TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D` |
| 1737 | `GeometricLinkRotationsAndTheWilsonTransferEnergy4D` |
| 1738 | `StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D` |
| 1739 | `CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D` |
| 1740 | `TheExteriorOfAFourDimensionalLinkBox` |
| 1741 | `AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D` |
| 1742 | `TheFourthMomentOfAWilsonShellAverageByLines4D` |
| 1743 | `BoundedBoundarySignalsOnTheWilsonTransferStrip4D` |
| 1744 | `UniformWilsonShellEnergyOnAPowerWindow4D` |
| 1745 | `WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D` |
| 1746 | `InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions` |
| 1747 | `HarmonicProjectionOfFourDimensionalLatticeCurls` |
| 1748 | `LocalConditionalProjectionsOfABoundedWilsonSignal4D` |
| 1749 | `ACompactPrimitiveForALatticeCurlWithExplicitNormBound` |
| 1750 | `AveragedBoundarySignalsInAllFourWilsonDirections4D` |
| 1751 | `FiniteCurlTestsOnTheIntegerLattice4D` |
| 1752 | `ExponentialWilsonStripsWithASlowBoundarySignal4D` |
| 1753 | `TheSignedWilsonPairAndTheLatticeProjection4D` |
| 1754 | `FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D` |
| 1755 | `TwoWilsonConfigurationsWithACommonExterior4D` |
| 1756 | `ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D` |
| 1757 | `TheIntegerMarginInTheSparseWilsonAnnulusCap4D` |
| 1758 | `RemovingInteriorCurlsFromTheConditionalWilsonPair4D` |
| 1759 | `InteriorEvaluationOfALatticeHarmonicTwoForm4D` |
| 1760 | `ShrinkingAnInteriorLatticeCurlWithoutLosingTheCentre4D` |
| 1761 | `PersistenceUnderConditionalWilsonResamplingSchedules4D` |
| 1762 | `FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D` |
| 1763 | `LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D` |
| 1764 | `MovingTheBoundaryOfTheLatticeHarmonicProjection4D` |
| 1765 | `ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D` |
| 1766 | `PlaquetteMomentsAndTheShellEnergyRunForEveryFaithfulCarrier4D` |
| 1767 | `StraightSpatialBondAsAStapledWilsonLine4D` |
| 1768 | `MarkedWilsonSecondMomentsBeyondTheFourthRootScale4D` |
| 1769 | `IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D` |
| 1770 | `AlternatingRetainedTimesOnAFullWilsonLine4D` |
| 1771 | `AnOuterCoefficientOfTheLatticeProjection4D` |
| 1772 | `ExteriorApproximationForTheWilsonResidualPower4D` |
| 1773 | `DistantTestsOfAConditionallyResampledWilsonLine4D` |
| 1774 | `ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D` |
| 1775 | `ConstantPrefactorPlaquetteBoundForEveryCarrierAndItsConsumers4D` |
| 1776 | `ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D` |
| 1777 | `LayerEnergyOfSpacedWilsonObservations4D` |
| 1778 | `SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D` |
| 1779 | `GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D` |
| 1780 | `AxialPropagationOfACubeCovarianceByWilsonReflection4D` |
| 1781 | `AveragedSpatialSignalForFullWilsonColumnLayers4D` |
| 1782 | `ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D` |
| 1783 | `ComparingSquaredGramSumsOfLatticeForms` |
| 1784 | `ConditionalIndependenceAcrossStaggeredWilsonSlices4D` |
| 1785 | `OneInteriorWilsonAverageAtEveryResamplingScale4D` |
| 1786 | `DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D` |
| 1787 | `MixedWilsonSweepsOnTheTwoLoopIntervals4D` |
| 1788 | `CubeCovarianceAndTheGlobalLatticeProjection4D` |
| 1789 | `TheLatticeHarmonicKernelInTheWilsonShellEnergy4D` |
| 1790 | `AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D` |
| 1791 | `TheWilsonShellEnergyAtTheSquareSumPrice4D` |
| 1792 | `AClippedProductOfMarginalsForTwoWilsonUpdates4D` |
| 1793 | `PropagationOfLocalReflectionsInWilsonAnnuli4D` |
| 1794 | `DeficitOfTheWilsonLawOnInterlacedSlices4D` |
| 1795 | `UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D` |
| 1796 | `FromDiffusiveWilsonRelaxationToTheEighthPowerWithoutLogLoss4D` |
| 1797 | `ThePeriodicWilsonMassOfRowsWithLargeColumnEnergy4D` |
| 1798 | `AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D` |
| 1799 | `OscillationOfTheTwoDyadicLatticeAverages4D` |
| 1800 | `LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D` |
| 1801 | `TransferGapFromAnIntegratedDeficitOfTheCutDensity4D` |
| 1802 | `OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D` |
| 1803 | `TheCommonInteriorTermsOfTwoWilsonShellEnergies4D` |
| 1804 | `RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D` |
| 1805 | `ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D` |
| 1806 | `DoubleSmoothingOfTheSignedWilsonPair4D` |
| 1807 | `ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D` |
| 1808 | `ConditionalWilsonInformationByAReplicaLogContrast4D` |
| 1809 | `TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D` |
| 1810 | `TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D` |
| 1811 | `ShrinkingWilsonCollarsOnAStretchedExponentialInterval4D` |
| 1812 | `TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D` |
| 1813 | `TheProbabilityOfSeparatedLocalWilsonResponsesOnTwoLoopBands4D` |
| 1814 | `AveragingPinnedWilsonTiltsAgainstTheOriginalInteriorLaw4D` |
| 1815 | `TwoOverlappingWilsonBallsAndTheDisplacedCubeSource4D` |
| 1816 | `ComparingEvaluationOfHarmonicTwoFormsAtDoubledRadii4D` |
| 1817 | `TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D` |
| 1818 | `RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D` |
| 1819 | `TheRegularRetainedWilsonLawOnEveryLateCutSlab4D` |
| 1820 | `OneLocalPredictionOnTheRetainedWilsonLawAtEveryRadius4D` |
| 1821 | `PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D` |
| 1822 | `SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D` |
| 1823 | `LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D` |
| 1824 | `RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D` |
| 1825 | `TransportedWilsonPlaquettesOnAnEntireSlice4D` |
| 1826 | `TheDistributionLawOfTheNearestSurvivingZerosAtAFirstFailure4D` |
| 1827 | `InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D` |
| 1828 | `ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D` |
| 1829 | `TheTotalSizeOfACompactPrimitiveForALatticeCurl` |
| 1830 | `TheDisplacedProjectionBoundFromTwoWilsonBalls4D` |
| 1831 | `AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D` |
| 1832 | `CancellationOfTheSignedWilsonDensityUnderPartialObservation4D` |
| 1833 | `LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D` |
| 1834 | `TheAxialFrameOnATransportedWilsonSlice4D` |
| 1835 | `SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D` |
| 1836 | `TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D` |
| 1837 | `StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D` |
| 1838 | `HigherMarkedWilsonOrdersBeyondTheFourthRootOfTheCoupling4D` |
| 1839 | `CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D` |
| 1840 | `NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D` |
| 1841 | `ThePositiveTimeCriterionAtTheActualWilsonComparison4D` |
| 1842 | `DisplacedWilsonPairAtThePriceOfTwoPowers4D` |
| 1843 | `BoundsOfTheCoefficientsOfTheSlopeAtEverySideAtSmallCouplingAndAtTheHotEnds4D` |
| 1844 | `RadialProjectionOfLatticeFacesFromADualSite4D` |
| 1845 | `AdditivityOfTheWilsonEffectiveActionAcrossSeparatedRegions4D` |
| 1846 | `SummableDyadicErrorForCentralHarmonicEvaluations4D` |
| 1847 | `SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D` |
| 1848 | `TransportOnAnIntegerBoxWithControlledPlaquetteErrors4D` |
| 1849 | `AbsorptionOfTheCubicWilsonErrorOnTheHarmonicAverage4D` |
| 1850 | `RelativeExcisionOfTheSparseWilsonAnnulusAtAllInnerScales4D` |
| 1851 | `LocalizingWilsonPatchDependenceToTheRetainedCollars4D` |
| 1852 | `AWeightedCentralProjectionInTheConditionalWilsonCube4D` |
| 1853 | `TheIntegratedWilsonHeatFromOneInitialCubeControlsAllDyadicRadii4D` |
| 1854 | `SummedExcisionErrorForTheWilsonShellLosses4D` |
| 1855 | `AUniformStrideForTheWilsonCovarianceAtTheFortiethRoot4D` |
| 1856 | `TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D` |
| 1857 | `OnePosteriorComparisonAcrossTheWholeWilsonRow4D` |
| 1858 | `UniformBoundForTheSumOfWilsonShellLossesOnAPowerWindow4D` |
| 1859 | `OppositeMotionsOnEverySpatialSliceOfTheWilsonCircle4D` |
| 1860 | `TheUniformSumAlongTheSparseTwoLoopWilsonSchedule4D` |
| 1861 | `TheLimitingHarmonicSeriesOfWilsonShellLosses4D` |
| 1862 | `SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D` |
| 1863 | `AnnulusMomentsOfThePairedWilsonElectricFieldAtEveryRadius4D` |
| 1864 | `TheHarmonicDiagonalInTheMeanWilsonResidualPower4D` |
| 1865 | `AWeightedExteriorComparisonForTheCentralWilsonResidual4D` |
| 1866 | `QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D` |
| 1867 | `FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D` |
| 1868 | `TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D` |
| 1869 | `ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D` |
| 1870 | `CovariantGradientOfTheCoarseCurvatureFromThePlaquetteDeficitsAndTheBlockIntegralBounds4D` |
| 1871 | `FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D` |
| 1872 | `TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D` |
| 1873 | `TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D` |
| 1874 | `ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D` |
| 1875 | `WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D` |
| 1876 | `MarkedWilsonMomentsFromTheThreeDimensionalSliceEstimate4D` |
| 1877 | `OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D` |
| 1878 | `SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D` |
| 1879 | `UniformWilsonLossesUpToTheTwentyFourthRoot4D` |
| 1880 | `SplitOfTheDeterminantOfTheBlockHessianIntoTracesASumOverSetsOfSitesAndARemainder4D` |
| 1881 | `AnOctahedralEnergyBoundForTheSixWilsonStaples4D` |
| 1882 | `DriftFieldOfTheStepWitnessAtTheMatchedOneLoopCouplingOfSU2AlongTheDoublingSchedule4D` |
| 1883 | `TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D` |
| 1884 | `TheLocalPlaquetteCostOfACollapsingWilsonStar4D` |
| 1885 | `TheDistinctPlaquettesAroundTheSixWilsonStaples4D` |
| 1886 | `TheWilsonActionAroundALinkWithSmallStapleRadius4D` |
| 1887 | `TheFullWilsonDeficitInABoxByFourChessboardEstimates4D` |
| 1888 | `DecayOfTheKernelOfTheDeterminantSplitForABandedCoercivePair4D` |
| 1889 | `SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D` |
| 1890 | `TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D` |
| 1891 | `TheExponentialCostOfTheOppositeWilsonPoleAtEveryRadius4D` |
| 1892 | `PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D` |
| 1893 | `HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D` |
| 1894 | `RangeAndUpperBoundOfTheBlockHessianAtEveryBackgroundAndItsDeterminantSplit4D` |
| 1895 | `TheFullPeriodicWilsonRatioWithAPolynomialChangeOfInteraction4D` |
| 1896 | `CubicRemainderOfTheDeterminantOfTheBlockHessianAlongACurveOfBackgrounds4D` |
| 1897 | `UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D` |
| 1898 | `SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D` |
| 1899 | `AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D` |
| 1900 | `UniformCubicDegreeForTheSignedResponseAtAllWilsonCrossings4D` |
| 1901 | `FactorizationOfTheDeterminantOfTheBlockHessianIntoTheFineAndTheRetainedDeterminants4D` |
| 1902 | `TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D` |
| 1903 | `FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D` |
| 1904 | `TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D` |
| 1905 | `CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D` |
| 1906 | `FirstEntryOfTheBlockTowerIntoTheExitWindowFromADriftKnownToAnEighthOfTheSlope4D` |
| 1907 | `HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D` |
| 1908 | `CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D` |
| 1909 | `DisjunctiveColdWeldWithTheDriftOfTheStepAskedToAnEighthOfTheSlope4D` |
| 1910 | `TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D` |
| 1911 | `WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D` |
| 1912 | `SecondGreenSumAndSpreadOfTheCenteredWilsonCurrent4D` |
| 1913 | `ReconstructingTheWilsonSpinFromItsRadialSourceAtTwoLoopCouplings4D` |
| 1914 | `SecondOrderCoefficientOfTheDeterminantOfTheBlockHessianAlongACurveOfBackgrounds4D` |
| 1915 | `TheCovariantCurlEquationForTheActualWilsonPlaquette4D` |
| 1916 | `ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D` |
| 1917 | `AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D` |
| 1918 | `FirstEntryOfTheBlockTowerIntoTheExitWindowFromTheFallOfTheCouplingInOneStep4D` |
| 1919 | `TheExactWilsonResponseAtEveryCovariantHeatTime4D` |
| 1920 | `AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D` |
| 1921 | `SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D` |
| 1922 | `TheFirstTransportCorrectionDampsTheUnnormalizedWilsonSlope4D` |
| 1923 | `TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D` |
| 1924 | `TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D` |
| 1925 | `CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D` |
| 1926 | `TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D` |
| 1927 | `TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D` |
| 1928 | `TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D` |
| 1929 | `NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D` |
| 1930 | `DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D` |
| 1931 | `TheSpeedForcedByTheCappedAreaOfTheWilsonCrossings4D` |
| 1932 | `AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D` |
| 1933 | `LogSquaredControlOfTheInteractingMagneticGreenSum4D` |
| 1934 | `SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D` |
| 1935 | `PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D` |
| 1936 | `EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D` |
| 1937 | `OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D` |
| 1938 | `VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D` |
| 1939 | `AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D` |
| 1940 | `TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D` |
| 1941 | `SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D` |
| 1942 | `CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D` |
| 1943 | `TheFourLocalInteractionTermsOfTheWilsonCubeAgainstItsExterior4D` |
| 1944 | `TheConditionalWilsonCubeAndTheNonlinearResponseOnEveryOuterAnnulus4D` |
| 1945 | `AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D` |
| 1946 | `PointwiseControlOfTheTerminalWilsonTermAtEveryExteriorConfiguration4D` |
| 1947 | `TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D` |
| 1948 | `TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D` |
| 1949 | `UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D` |
| 1950 | `SecondOrderCoefficientOfTheLogDeterminantOfASymmetricFamilyAndTheSignsOfItsThreeTraces4D` |
| 1951 | `OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D` |
| 1952 | `CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D` |
| 1953 | `TheFullWilsonTransportResponseAtLogarithmicCostInTheHeatTime4D` |
| 1954 | `ResistancesOfTheFinePlaquettesInTheStapledBlockStepAndTheTraceOfItsSchurForm4D` |
| 1955 | `TheActualDampingSurplusInTheSignedWilsonCrossingCharges4D` |
| 1956 | `CosineOfThePlaquetteAnglesInTheDeterminantOfTheStapledBlockStep4D` |
| 1957 | `FirstEntryOfTheBlockTowerIntoTheExitWindowWithTheFirstStepsFallingByMoreThanTheSlope4D` |
| 1958 | `WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D` |
| 1959 | `FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D` |
| 1960 | `AnchorOfTheTargetFromAFallOfTheReadingAtOneCouplingAndTheConverseOfTheFall4D` |
| 1961 | `OrdersOfTheShellSignalFromItsSecondOrdersAndATransportOfTheOrderBetweenTwoRadii4D` |
| 1962 | `FallOfTheTiltAtEqualCouplingsOnColdBoxesAndTheMatchingAlongTheTwoLoopOrbit4D` |
| 1963 | `OrdersOfTheShellSignalFromTheRowAndATransportInTheUnitsOfTheRow4D` |
| 1964 | `FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D` |
| 1965 | `TransportInTheUnitsOfTheRowFromTheOrdersAtOneRadiusAndAFloor4D` |
| 1966 | `FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D` |
| 1967 | `TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D` |
| 1968 | `TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D` |
| 1969 | `ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D` |
| 1970 | `ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D` |
| 1971 | `VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D` |
| 1972 | `FourColouringOfTheLinksOfTheSliceAndMutuallyFreeLinks4D` |
| 1973 | `FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D` |
| 1974 | `MeanOfATiltedLinkInEveryIrreducibleRepresentation4D` |
| 1975 | `VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D` |
| 1976 | `TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D` |
| 1977 | `BoxMeanExpansionWithARemainderFreeOfTheDimension4D` |
| 1978 | `ProductFormOfTheSliceWeightOnMutuallyFreeLinksAndTheMeanOverOneLink4D` |
| 1979 | `MeanOfAWordOfMutuallyFreeLinksUnderTheLawOfTheSliceOneLinkAtATime4D` |
| 1980 | `DecayOfTheSecondResponseOfAMeanToADistantTerm4D` |
| 1981 | `MeanOfALinkOfSU2OnTheSliceAtWilsonsWeightIsALevelTimesAMember4D` |
| 1982 | `ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D` |
| 1983 | `AtMostFourSquaresHoldALinkOfTheSlice4D` |
| 1984 | `SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D` |
| 1985 | `LevelOfSU2RisesWithTheTiltAndTheBoundOfAWordAtTheLevelOfFourCouplings4D` |
| 1986 | `ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D` |
| 1987 | `ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D` |
| 1988 | `ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D` |
| 1989 | `CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D` |
| 1990 | `CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D` |
| 1991 | `SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D` |
| 1992 | `NoOtherSquareHoldsTwoLinksOfASquareOfTheSlice4D` |
| 1993 | `SecondDifferenceOfAPickupUnderAChangeOfTheOuterPotentialOnAFlatChain4D` |
| 1994 | `RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D` |
| 1995 | `SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D` |
| 1996 | `MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D` |
| 1997 | `MeanOverTheFourLinksOfASquareOfTheSliceTheLinksOffItGiven4D` |
| 1998 | `FactorForEveryLinkOfAWordOfSU2OneLinkAtATimeOverAnySetOfLinks4D` |
| 1999 | `MomentsOfTheCharacterOfSU2AreBallotNumbersAndTheLevelsOfATilt4D` |
| 2000 | `ChainRuleForTheSpinCharactersOfASquareOfSU2OnTheSlice4D` |
| 2001 | `SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D` |
| 2002 | `SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D` |
| 2003 | `SecondDifferenceAlongACurveOfCoarseFieldsOnTheCleanBallWithNoRemainder4D` |
| 2004 | `SecondDifferenceInACoarseLinkOfTheMeanOfASumOfLocalTermsOnTheCleanBall4D` |
| 2005 | `MeanOfTheCharacterOfASquareOfSU2OnTheSliceGivenTheLinksOffIt4D` |
| 2006 | `SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D` |
| 2007 | `LevelOfSU2NearALineOnTheWholeIntervalAndAFactorForEveryLinkOfAChain4D` |
| 2008 | `DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D` |
| 2009 | `SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D` |
| 2010 | `BoundOfAProductOfTracesOfWordsOfSU2OverAFamilyOfTrails4D` |
| 2011 | `MeanOfAFunctionOfTheHolonomyOfASquareOverSomeOfItsLinksTheOthersGiven4D` |
| 2012 | `MeanOfTheCharacterOfASquareOfSU2OverThreeAndOverTwoOfItsLinks4D` |
| 2013 | `SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D` |
| 2014 | `LineOrLevelAtEveryLinkOfAWordOfSU2AndAFactorForEveryFiniteSetOfLinks4D` |
| 2015 | `CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D` |
| 2016 | `BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D` |
| 2017 | `SecondMomentOfAFamilyOfWalksAndSquaresOfSU2OnTheSlice4D` |
| 2018 | `CovarianceOfAProductWithASquareOfSU2PeeledOnTheSlice4D` |
| 2019 | `SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D` |
| 2020 | `SecondMomentOfAWalkOfSU2ThatMayRepeatTheLinksOffItsFreeSet4D` |
| 2021 | `SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D` |
| 2022 | `FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D` |
| 2023 | `HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D` |
| 2024 | `CovarianceOfAProductWithAWalkOfSU2ThroughFreeLinksOnTheSlice4D` |
| 2025 | `SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D` |
| 2026 | `SquareMeanOfAKernelOfPositiveTypeIsAtMostTheSquareOfTheMeanOfItsDiagonal4D` |
| 2027 | `CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D` |
| 2028 | `SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D` |
| 2029 | `ClosedWalksWithNoBacktrackingOnTheTorusOfSideFour4D` |
| 2030 | `HaarIntegralOfAProductOfCharactersOnSU2WithAnOpenOrAClosedBondByItsFirstFactor4D` |
| 2031 | `MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D` |
| 2032 | `CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D` |
| 2033 | `BondOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceOneSiteAtATime4D` |
| 2034 | `ClosedTrailsOfALengthAreAtMostTheClosedWalksOverTwiceTheLength4D` |
| 2035 | `SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D` |
| 2036 | `SpinOneHalfPartOfTheTraceOfOneStepOfTheLayerOfSU2UnderTheLawOfTheSlice4D` |
| 2037 | `JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D` |
| 2038 | `EntriesOfTheSumOfSquaresFromTheCovarianceRulesOfSU2OnTheSlice4D` |
| 2039 | `MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D` |
| 2040 | `ExponentOfTheSpinOneHalfTraceAsASumOverRootedClosedTrailsAndTheNumbersOfClosedWalks4D` |
| 2041 | `FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D` |
| 2042 | `SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D` |
| 2043 | `WalksFromASiteByMovesAndTheirCodesOnTheTorusOfSideFour4D` |
| 2044 | `ExponentOfTheSpinOneHalfTraceWithAFamilyOfClosedTrailsAtTheCoveredLengths4D` |
| 2045 | `CyclesOfTheLengthsFourAndSixOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D` |
| 2046 | `JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D` |
| 2047 | `CeilingsOfTheEntriesOfThePairsOfTheCyclesOfTheLengthsFourAndSix4D` |
| 2048 | `ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D` |
| 2049 | `NumberOfTheExponentOfTheSpinOneHalfTraceOnTheSliceOfSideFourAtTheWindowOfTheFirstRung4D` |
| 2050 | `EveryClosedTrailOfFourStepsOnTheTorusOfSideFourIsASquareOrALine4D` |
| 2051 | `ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D` |
| 2052 | `SpinOneHalfPartOfTheTraceOfOneStepOnTheSliceOfSideFourAtTheWindowIsAtMostANumber4D` |
| 2053 | `SumOverThePairsOfTheCyclesOfTheLengthsFourAndSixByTheTranslationsOfTheTorus4D` |
| 2054 | `DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D` |
| 2055 | `FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourAndSix4D` |
| 2056 | `HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D` |
| 2057 | `ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D` |
| 2058 | `FamilyOfBondsOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceAtEveryNumberOfEnds4D` |
| 2059 | `CentredConditionOfTheFirstRungFromTheTraceOfOneStepThePairsAndTheFloorOfAnIndexSet4D` |
| 2060 | `DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D` |
| 2061 | `CyclesOfTheLengthEightOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D` |
| 2062 | `CeilingsOfTheEntriesOfThePairsWithACycleOfTheLengthEight4D` |
| 2063 | `PowersOfOneCharacterAgainstAProductAtASiteOfSU2ByTheNumberOfFusedFactors4D` |
| 2064 | `ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D` |
| 2065 | `SumOverThePairsOfACycleOfTheLengthEightAndAMemberOfTheLengthsFourAndSix4D` |
| 2066 | `LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D` |
| 2067 | `CyclesOfTheLengthsFourSixAndEightHaveDifferentSetsOfLinks4D` |
| 2068 | `SumOverThePairsOfTwoCyclesOfTheLengthEightByTheCyclesThroughALink4D` |
| 2069 | `DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D` |
| 2070 | `SquareOfABondLessOneInAFamilyOfBondsOfSU2WithItsTwoEndsIntegrated4D` |
| 2071 | `FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourSixAndEight4D` |
| 2072 | `ExponentOfTheSpinOneHalfTraceWithFamiliesThatCoverAPartOfALength4D` |
| 2073 | `SumOverThePairsOfTheCyclesOfTheLengthsFourSixAndEight4D` |
| 2074 | `DilationDefectOfAnIntegratedPotentialAsTheFibreMeanOfTheJointDefect4D` |
| 2075 | `TraceOfOneStepOfTheLayerOfSU2SplitIntoTheSpinOneHalfPartAndThePartWithASpinFromOne4D` |
| 2076 | `TwoBondsOfSU2SummedOverTheSetsOfLinksAgainstTheWeightOfTheSlice4D` |
| 2077 | `FirstRungOfSU2FromTheTraceOfOneStepWithTheCyclesOfTheLengthsFourSixAndEight4D` |
| 2078 | `DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D` |
| 2079 | `LayerWithTheSpinOneAtOneLinkSummedOverTheSetsOfTheOtherLinks4D` |
| 2080 | `SpinOneHalfPartOfTheTraceOnTheSliceOfSideFourWithTheLinesAndTheCyclesOfTheLengthEight4D` |
| 2081 | `WeightsOfTheClosedWalksOfOneAndOfTwoBondsByTheNumbersOfTheWalksWithNoBacktracking4D` |
| 2082 | `MeanOverTheGaugeMembersOfAProductOfCharactersOfEverySpinOfBondsOfSU2IsNotNegative4D` |
| 2083 | `LayerWithTheSpinOneAtOneLinkByTheNumbersOfTheWalksThroughTheLink4D` |
| 2084 | `FirstRungOfSU2FromThePartOfTheTraceOfOneStepWithASpinFromOneOnALink4D` |
| 2085 | `DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D` |
| 2086 | `WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D` |
| 2087 | `CharacterOfSU2AgainstPolynomialsOfCharactersAtASiteByTheDerivativesOfThePolynomials4D` |
| 2088 | `SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D` |
| 2089 | `PartOfTheTraceOfOneStepOfSU2WithASpinFromOneCutAtTheSpinThree4D` |
| 2090 | `PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D` |
| 2091 | `DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D` |
| 2092 | `ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D` |
| 2093 | `DerivativesOfTheSpinCharactersOfSU2AndTheConeOfTheirSumsWithCoefficientsNotNegative4D` |
| 2094 | `LayerOfSU2CutAtTheSpinThreeSplitByTheFirstTwoLinksInARank4D` |
| 2095 | `SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D` |
| 2096 | `ColdSequenceFromAnyPowersAtFinitelyManyRungsAndLossesOfPowerThreeHalvesAfter4D` |
| 2097 | `LayerWithTheSpinOneAtOneLinkOnTheSliceOfSideFourAtTheWindowIsAtMostANumber4D` |
| 2098 | `FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D` |
| 2099 | `PotentialsOfThePuncturedShellsAtTwoCoarseFieldsThatDifferOnTheInnermostShell4D` |
| 2100 | `PolynomialsOfTheBondsOfAFamilyOfSU2WithABondThroughTheGaugeMembersAtASite4D` |
| 2101 | `FirstRungOfSU2FromTheLeadingTermAndTheWeightOfTheTermsAfterItInTheCutLayer4D` |
| 2102 | `PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D` |
| 2103 | `PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D` |
| 2104 | `LinkActionOfTheKernelOnTheChartFieldAsTracesOfWordsOnTheComplexifiedChart4D` |
| 2105 | `SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D` |
| 2106 | `DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D` |
| 2107 | `ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D` |
| 2108 | `ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D` |
| 2109 | `NormaliserOfSU2AtTheChartFieldInClosedFormAndThePairsOfThePathsAsTracesOfWords4D` |
| 2110 | `ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D` |
| 2111 | `RadiusOfThePathsOfACoarseLinkAsATermOnAGaugeBallOfTheComplexifiedChart4D` |
| 2112 | `RuleOfABondOfSU2ThroughASeaOfSumsOfSpinCharactersWithNoStepBack4D` |
| 2113 | `RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D` |
| 2114 | `NormaliserOfSU2InTheDialAndThePartOfPeakOfTheOrderOfTheInverseSharpness4D` |
| 2115 | `ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D` |
| 2116 | `DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D` |
| 2117 | `DifferencesOfAHolomorphicFunctionOfAFamilyOnNodesByItsInterpolatingPolynomial4D` |
| 2118 | `MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D` |
| 2119 | `StartOfTheLinesOfALinkAtASpinOfSU2InASeaOfSumsOfSpinCharacters4D` |
| 2120 | `LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D` |
| 2121 | `CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D` |
| 2122 | `PairMeanOfThePathsOfACoarseLinkOverOneTwoAndThreeBackgroundsAndItsDifferences4D` |
| 2123 | `ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D` |
| 2124 | `ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D` |
| 2125 | `RecursionOfTheSpinCharacterOfALinkOfSU2AtBothItsEndsInAFamilyOfBonds4D` |
| 2126 | `RadiusOfThePathsOfACoarseLinkAndItsLogarithmOverOneTwoAndThreeBackgrounds4D` |
| 2127 | `StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D` |
| 2128 | `LowerOrdersOfTheDifferencesOfTheRadiusOfThePathsOverTwoAndThreeBackgrounds4D` |
| 2129 | `OneBondOfSU2WithFurtherBondsSummedOverTheSetsOfLinksAgainstTheWeightOfTheSlice4D` |
| 2130 | `OneBondWithFurtherBondsThroughALinkByTheNumbersOfTheWalksWithNoBacktracking4D` |
| 2131 | `SpinOfALinkOfSU2SummedOverTheSetsOfLinksByTheBondsThroughTheLink4D` |
| 2132 | `MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D` |
| 2133 | `FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D` |
| 2134 | `CovarianceAndBracketUnderTheChartLawOfACleanRingGroupAtSharpnessOne4D` |
| 2135 | `BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBallAtSharpnessOne4D` |
| 2136 | `ThreeBondsThroughALinkOfSU2ByTheSeriesOfTheWalksSummedOverTheLinksAtItsEnds4D` |
| 2137 | `MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBallAtSharpnessOne4D` |
| 2138 | `SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBallAtSharpnessOne4D` |
| 2139 | `SecondDifferenceAlongACurveOfCoarseFieldsOnTheCleanBallWithNoRemainderSharp4D` |
| 2140 | `SecondDifferenceInACoarseLinkOfTheMeanOfASumOfLocalTermsOnTheCleanBallSharp4D` |
| 2141 | `SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D` |
| 2142 | `SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBallAtSharpnessOne4D` |
| 2143 | `SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegionSharp4D` |
| 2144 | `SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegionSharp4D` |
| 2145 | `SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLinkSharp4D` |
| 2146 | `PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D` |
| 2147 | `OneLinkAtASpinFromThreeHalvesSummedOverTheLinksOfTheSliceOfSideFourAtTheWindow4D` |
| 2148 | `FirstRungOfSU2FromTheSumOverThePairsOfLinksInTheCutLayer4D` |
| 2149 | `ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D` |
| 2150 | `ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D` |
| 2151 | `CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D` |
| 2152 | `SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D` |
| 2153 | `SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D` |
| 2154 | `PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D` |
| 2155 | `LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D` |
| 2156 | `CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D` |
| 2157 | `CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D` |
| 2158 | `RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D` |
| 2159 | `SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D` |
| 2160 | `CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D` |
| 2161 | `CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D` |
| 2162 | `LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D` |
| 2163 | `MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D` |
| 2164 | `StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D` |
| 2165 | `RulesOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D` |
| 2166 | `MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D` |
| 2167 | `FirstRungOfSU2FromTheCutPartAtOneLinkWithTheWholeCutWeightAtTheOtherLinks4D` |
| 2168 | `PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D` |
| 2169 | `TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D` |
| 2170 | `WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D` |
| 2171 | `MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D` |
| 2172 | `NetArrivalOfABondOfSU2AtASiteWithNoStepBackAtEveryStepOfItsWalk4D` |
| 2173 | `ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D` |
| 2174 | `ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D` |
| 2175 | `RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D` |
| 2176 | `HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D` |
| 2177 | `SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D` |
| 2178 | `LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D` |
| 2179 | `RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D` |
| 2180 | `FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D` |
| 2181 | `CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D` |
| 2182 | `TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D` |
| 2183 | `MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D` |
| 2184 | `LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D` |
| 2185 | `SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D` |
| 2186 | `LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D` |
| 2187 | `FluxUnderTheDefectOnABoxWithUnequalSides4D` |
| 2188 | `DefectOfABoxWithUnequalSidesFromTheCubes4D` |
| 2189 | `AreaLawWithALogarithmForACentreFluxFromColdCubes4D` |
| 2190 | `FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D` |
| 2191 | `SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D` |
| 2192 | `AreaLawWithALogarithmForACentreFluxFromOneColdBox4D` |
| 2193 | `NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D` |
| 2194 | `NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D` |
| 2195 | `LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D` |
| 2196 | `JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D` |
| 2197 | `SpinOneAtAnIndexOfAFamilyOfSU2ByTheBondsFromItsTwoEndsWithNoTermOfTheFirstOrder4D` |
| 2198 | `TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D` |
| 2199 | `NetArrivalOfABondOfSU2WithTheWholeTermOfXAtEveryStepOfItsWalk4D` |
| 2200 | `LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D` |
| 2201 | `SpinOneAtALinkOfTheSliceOfSU2ByTheBondsThroughItFromItsTwoEndsAgainstTheWeight4D` |
| 2202 | `SpinOneOfAFamilyOfSU2ByTheNetArrivalsAtItsBaseOfTheBondsFromItsFarSite4D` |
| 2203 | `RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D` |
| 2204 | `NetArrivalOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D` |
| 2205 | `CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D` |
| 2206 | `JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D` |
| 2207 | `RotationInvarianceOfATwoPointFunctionAtEverySeparationFromShortSeparations4D` |
| 2208 | `ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D` |
| 2209 | `FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D` |
| 2210 | `RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D` |
| 2211 | `LayersOfTheExteriorOfThePyramidAsRungTermsOfANestedChainOfLinkSets4D` |
| 2212 | `DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D` |
| 2213 | `TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D` |
| 2214 | `LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D` |
| 2215 | `LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D` |
| 2216 | `LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D` |
| 2217 | `RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D` |
| 2218 | `TwoLadderBoundsOfASumOfFunctionsOfTheFinestLattice4D` |
| 2219 | `FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D` |
| 2220 | `O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D` |
| 2221 | `ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D` |
| 2222 | `ThirdCumulantOfAReflectedPairWithAHalfOfTheActionFromTheSlopeInTheCoupling4D` |
| 2223 | `LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D` |
| 2224 | `O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D` |
| 2225 | `FirstRungOfSU2FromTheSpinOneAtOneLinkInTheSeaCutAtTheSpinOne4D` |
| 2226 | `StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D` |
| 2227 | `ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D` |
| 2228 | `LawAndStiffnessInTheDialOfSU2WithAConstantFreeOfTheFirstDial4D` |
| 2229 | `EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers` |
| 2230 | `TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D` |
| 2231 | `StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D` |
| 2232 | `FixedPointOfTheSharpDoublingMapIsZeroOrAboveAFloorInTwoThreeAndFourDimensions` |
| 2233 | `O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D` |
| 2234 | `FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D` |
| 2235 | `CurveOfExactFramesFromACurveThatMovesTheLinksOfTheInnermostShell4D` |
| 2236 | `StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D` |
| 2237 | `DoublingOfTheSwapDefectAsSquaringInACoordinateAndTheBoseLawOfTheChannelWeight` |
| 2238 | `O4InvarianceOfTheManyPointFunctionsOfAMultiChannelFamilyFromItsWordsOfBumps4D` |
| 2239 | `CouplingsOfThePuncturedShellsAtTwoCoarseFieldsThatDifferOnAnyShell4D` |
| 2240 | `SlopeInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D` |
| 2241 | `EntropyOfAFrameSummedOverThePlacesIsTheLogarithmOfItsHeight` |
| 2242 | `SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D` |
| 2243 | `NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D` |
| 2244 | `DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D` |
| 2245 | `DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D` |
| 2246 | `FreeTupleOfEntropyGroupsOccursIffEachRankIsAtMostTheSumOfTheOthers` |
| 2247 | `ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D` |
| 2248 | `ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D` |
| 2249 | `FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D` |
| 2250 | `RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D` |
| 2251 | `MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D` |
| 2252 | `FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D` |
| 2253 | `DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D` |
| 2254 | `NetArrivalOfABondThroughTheLinksOfASliceOfSU2ByTheClosingTermsOfItsWalks4D` |
| 2255 | `FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D` |
| 2256 | `CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D` |
| 2257 | `CentredFormsOfTwoExpansionsOverTheSameFunctionsWithComparedCoefficients4D` |
| 2258 | `SpinOneAtALinkOfTheSliceOfSU2ByTheClosingTermsOfTheWalksOfItsFirstStrand4D` |
| 2259 | `LayerOfSU2WithItsWeightCutAtASpinAndItsDistanceFromTheLayer4D` |
| 2260 | `SecondDifferenceOfTheMeansOfThePlaquetteSumOfSU2OverThreeExactFramesInTheDial4D` |
| 2261 | `LayerOfSU2CutAtASpinAsASumOverTheSpinsOfTheLinksOfProductsOfFunctionsOfOneSlice4D` |
| 2262 | `MeanOfAFamilyOfSU2AgainstACeilingWithItsMembersSplitAlongAListOfLinks4D` |
| 2263 | `ClosingTermsOfTheWalksOfABondOfSU2UnderTheMeanByAPotentialOfNumbers4D` |
| 2264 | `SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D` |
| 2265 | `WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D` |
| 2266 | `FunctionsOfTheSpinExpansionOfTheLayerOfSU2VanishAtASiteWithOneLinkOfASpinAboveZero4D` |
| 2267 | `ClassicalStiffnessOfSU2AlongACurveOfARegionIsAtMostTheStiffnessOfTheKernel4D` |
| 2268 | `FirstRungOfSU2FromTheClosingTermsOfTheWalksOfTheSpinOneInTheSeaCutAtTheSpinOne4D` |
| 2269 | `CentredQuantityOfTheLayerOfSU2AtATimeCouplingFromARaisedTimeCoupling4D` |
| 2270 | `FibreMeansOfPlaquetteSumsOfSU2OverThreeFramesAgainstTheFramesInTheDial4D` |
| 2271 | `SecondRungOfSU2FromTheCentredQuantityAtARaisedTimeCouplingOnTheSliceOfSideFour4D` |
| 2272 | `ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D` |
| 2273 | `EnvelopeOfTheClassicalLevelsOfTwoFramesAndTheirSecondDifferenceFromBothSides4D` |
| 2274 | `SecondRungOfSU2FromTheCentredQuantityAtTheTimeCouplingThreeQuarters4D` |
| 2275 | `AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D` |
| 2276 | `LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D` |
| 2277 | `ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D` |
| 2278 | `SpinOneOfAFamilyOfSU2ByTheNetArrivalsWithTheConstantFifteenAndTheFirstRungFromIt4D` |
| 2279 | `FreeEnergyOfTheFibreIntegralOfSU2BetweenTwoDialsAtOneExactFrame4D` |
| 2280 | `MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D` |
| 2281 | `AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D` |
| 2282 | `WickEstimateForFourWilsonPlaquettesInAnAxialChart4D` |
| 2283 | `SliceRulesOfTheWalksAndOfTheSquaresOfSU2OnTheWindowOfTheSecondRung4D` |
| 2284 | `LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D` |
| 2285 | `ClosingTermsOfTheWalksOfSU2ByOneSplitMemberAndTheMultipliersOfTheFamily4D` |
| 2286 | `LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D` |
| 2287 | `CovarianceOfTwoFarSquaresOfTheSliceFromTheRangesOfTheirConditionalMeans4D` |
| 2288 | `ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups` |
| 2289 | `KernelNullFunctionsOfTheLadderAndTheAnnulusBoundForAFieldCorrectedAtEveryStep4D` |
| 2290 | `AnnulusMomentBoundFromPointwiseBoundsOfTheLevelDifferencesOnTheCutoff4D` |
| 2291 | `ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D` |
| 2292 | `ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D` |
| 2293 | `TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel` |
| 2294 | `TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D` |
| 2295 | `SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D` |
| 2296 | `ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D` |
| 2297 | `CovarianceOfTwoSquaresOfSU2ThatShareALinkOnTheWindowOfTheSecondRung4D` |
| 2298 | `ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D` |
| 2299 | `ConverseOfTheEmbeddingLawOnProductsOfTowersOfSeveralBases` |
| 2300 | `SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D` |
| 2301 | `OscillationOfAConditionalMeanFallsAtEveryCleanLevelOfAClassTower4D` |
| 2302 | `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D` |
| 2303 | `SharpCovarianceOfTwoSquaresFromTheRangesOfTheirMeansOverSomeOfTheirLinks4D` |
| 2304 | `FiniteAbelianGroupsAreEntropyGroupsIffEachEmbedsInTheProductOfTheOthers` |
| 2305 | `ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift` |
| 2306 | `StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D` |
| 2307 | `TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D` |
| 2308 | `FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D` |
| 2309 | `TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D` |
| 2310 | `MidpointDefectOfTheLinkKernelFromTheVarianceOfTheLinkMeasureAtTheMeanAction4D` |
| 2311 | `ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D` |
| 2312 | `VarianceOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D` |
| 2313 | `ClosingTermsOfTheWalksWithMarkedLinksByTheSeriesOfThePlainWalks4D` |
| 2314 | `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D` |
| 2315 | `ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D` |
| 2316 | `NumbersOfTheWalksBetweenTwoStepsOfTheTorusOfSideFourByClass4D` |
| 2317 | `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D` |
| 2318 | `HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds` |
| 2319 | `WalksOfABondOfSU2InTheSeaCutAtTheSpinOneWithMarkedLinksByTheirPhases4D` |
| 2320 | `JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D` |
| 2321 | `PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D` |
| 2322 | `VarianceOfTheMeanOfASquareOfSU2OverOneOfItsLinksOnTheWindowOfTheSecondRung4D` |
| 2323 | `NumbersOfThePhasesOfTheMarkedLinksFromTablesAndTheDensityOfXAtALinkOfTheSea4D` |
| 2324 | `SeparatedProductsOfSmearedFieldsFromTheExcessVarianceOfTheirTiles4D` |
| 2325 | `ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D` |
| 2326 | `OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D` |
| 2327 | `GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D` |
| 2328 | `FourthCumulantOfTheLinkForceOfSU2AndItsCoefficientInTheInverseCoupling4D` |
| 2329 | `SpinThreeHalvesAtALinkOfSU2ByTheBondsThroughItFromItsTwoEnds4D` |
| 2330 | `CentreFlipOfTheSliceAndTheCharactersOfTheWindingLinesAgainstTheSquares4D` |
| 2331 | `LadderStepInTheSplitFormWithErrorsProportionalToTheNormsOfTheDisplacements4D` |
| 2332 | `ClosingTermsOfTheWalksOfTheSpinOneByTwoStrandsWithTheNumbersOfThePhases4D` |
| 2333 | `SeriesOfTheWalksBetweenTheMarkedStepsOfTheSliceOfSideFourByPathsAndClasses4D` |
| 2334 | `EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D` |
| 2335 | `GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable` |
| 2336 | `VarianceOfTheCharacterOfAWindingLineOfSU2AndPairsOfParallelLinesAtTheSecondWindow4D` |
| 2337 | `JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D` |
| 2338 | `CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore` |
| 2339 | `SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D` |
| 2340 | `SecondRungOfSU2FromTheSumOverTheFourLinkWalksAndTheRestOfTheLayer4D` |
| 2341 | `NetArrivalOfABondOfSU2WithTheConstantOfTheSecondDerivativeTermTakenOff4D` |
| 2342 | `ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D` |
| 2343 | `DensitiesOfThePhasesAndTheTwoStrandsOfTheSpinOneWithRationalTables4D` |
| 2344 | `LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D` |
| 2345 | `SecondDifferenceOfThePotentialAlongTheTreeRightLiftAtACleanFineFieldFromBelow4D` |
| 2346 | `PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D` |
| 2347 | `CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D` |
| 2348 | `LinkForceInTheFourPointFunctionWithThreePlaquetteEnergiesAtAFixedDistance4D` |
| 2349 | `OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D` |
| 2350 | `LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D` |
| 2351 | `ValuesOfTheTwoStrandsOfTheSpinOneOnTheSliceOfSideFourInTheRationalNumbers4D` |
| 2352 | `ExtensionOfAClosedLatticeTwoFormFromACubeToACurlInTheDoubleCube4D` |
| 2353 | `VarianceOfTheCoreOfTheFreeLatticeFieldRisesWithTheBoundaryFieldOnTheCore4D` |
| 2354 | `TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D` |
| 2355 | `SumOverTheTwoLinksOfTheValuesOfTheTwoStrandsOfTheSpinOneEvaluatedByTheKernel4D` |
| 2356 | `SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D` |
| 2357 | `BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D` |
| 2358 | `JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D` |
| 2359 | `FirstRungOfSU2FromTheSpinsAboveOneAloneByTheTwoStrandsOfTheSpinOneInItsSea4D` |
| 2360 | `ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D` |
| 2361 | `SquaresNotFarFromASquareOfTheSliceOfSideFourAreSixtyOneAndTheSharperPairSum4D` |
| 2362 | `TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D` |
| 2363 | `OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D` |
| 2364 | `TimeFollowsFromSpace4D` |
| 2365 | `ReadingOfABoxBetweenTheEntropiesOfItsLevelsAtItsHeightAndAtTwiceItsHeight4D` |
| 2366 | `TwoSheetReadingOfOneSideOfACutWhoseFrameIsFreeFromTheWaysOfItsFlux` |
| 2367 | `CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D` |
| 2368 | `JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D` |
| 2369 | `PotentialsOfTheWalksOfABondWithTheBranchOnTheTorusOfSideFourCheckedByTheKernel4D` |
| 2370 | `NetArrivalOfABondOfSU2LoweredByTheBondWithXAtItsLink4D` |
| 2371 | `AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D` |
| 2372 | `MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D` |
| 2373 | `SpinsAboveOneOfSU2FromTheDensitiesOfTheSpinsAtALinkOfTheTwoSeasAndTheFirstRung4D` |
| 2374 | `CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D` |
| 2375 | `WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D` |
| 2376 | `PotentialsOfTheTablesOnTheLinksOfTheSliceOfSideFourAndTheSystemOfTheWalks4D` |
| 2377 | `CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D` |
| 2378 | `SevenCoefficientsOfASumOfSpinCharactersOfSU2AndTheDataOfTheLoweredNetArrival4D` |
| 2379 | `LoweredNetArrivalOfABondOfSU2ByTheSumOverItsWalksWithTheBranch4D` |
| 2380 | `MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D` |
| 2381 | `ProductOfTwoMeansWithARangeOnAGoodSetAndAWiderRangeOffIt4D` |
| 2382 | `DescriptorsOfTheStatesOfTheMarkedLinkUnderTheLoweredStepOfABondOfSU24D` |
| 2383 | `CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D` |
| 2384 | `SumOverTheWalksWithTheBranchOfABondOfSU2ByAPotentialOfNumbers4D` |
| 2385 | `EverySpinAtALinkOfSU2ByTheBondsThroughItFromItsTwoEndsWithTheLoweredNetArrivals4D` |
| 2386 | `DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D` |
| 2387 | `MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D` |
| 2388 | `ChainOfTheWeightOfSU2CutAtTheSpinThreeUnderTheLoweredStepOnTheWindowOfTheFirstRung4D` |
| 2389 | `ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D` |
| 2390 | `VectorsOfTheDescriptorsOfTheStatesOfTheMarkedLinkUnderTheLoweredStep4D` |
| 2391 | `TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D` |
| 2392 | `SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D` |
| 2393 | `SpinOneAtALinkOfSU2ByTheLoweredNetArrivalsAtItsBaseWithFifteenLessThreeTheta4D` |
| 2394 | `PotentialsOfTheWalksForTheSpinsUpToThreeAtTheMarkedLinkCheckedByTheKernel4D` |
| 2395 | `StepsThroughTheMarkedLinkWithABranchAndTheSumsOfTheStartsOnTheSliceOfSideFour4D` |
| 2396 | `DensityOfTheSpinOneHalfAtALinkOfASeaOfSU2ByThePotentialOfTheWalksWithTheBranch4D` |
| 2397 | `DensityOfTheSpinOneHalfAtALinkOfTheSliceOfSideFourFromTheTablesOfThePotentials4D` |
| 2398 | `PotentialsOfTheStatesOfTheMarkedLinkAndTheSumOverTheWalksWithTheBranchOfSU24D` |
| 2399 | `DensitiesOfTheSpinsAtALinkOfASeaOfSU2FromTheStartsAndThePotentialsOfTheStates4D` |
| 2400 | `ChainOfTheVectorsWithMultipliersAndTheTwoSeasOnTheWindowOfTheFirstRung4D` |
| 2401 | `BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D` |
| 2402 | `JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D` |
| 2403 | `KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D` |
| 2404 | `FirstRungOfSU2FromOneTenthByTheDensitiesOfTheSpinsAtALinkOfTheTwoSeas4D` |
| 2405 | `ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D` |
| 2406 | `LargeFieldBoundForSetsOfPlaquettesOfTheFirstBlockField4D` |
| 2407 | `TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D` |
| 2408 | `ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D` |
| 2409 | `MeanOverTheBallAndTheFirstBlockFieldGivenTheSecondBlockFieldAndTheBallMeans4D` |
| 2410 | `LadderOfTheBallMeansThroughTheCompositeKernelsOfTheBlockSteps4D` |
| 2411 | `FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D` |
| 2412 | `RegionalPartitionIntegralUnchangedByAGaugeChangeOfTheCoarseFieldInside4D` |
| 2413 | `LinearPartOfTheOuterDifferenceOfAProductOfTriplesOfUnitaryMatrices4D` |
| 2414 | `MidpointInequalityOfABoxMarginalFromItsSecondVariationWithTheFibreVariance4D` |
| 2415 | `FirstDifferenceInTheChartOfTheWilsonActionOverThreeBackgrounds4D` |
| 2416 | `FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D` |
| 2417 | `SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D` |
| 2418 | `EndTheoremsOfEveryGroupWithTheLawOfThePairAndTheCarryForTheTwoPointClause4D` |
| 2419 | `HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D` |
| 2420 | `TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D` |
| 2421 | `ComparisonOfTheTwoEndsOfTheMoveFromACurvatureBoundRelativeToTheDefect4D` |
| 2422 | `ReadingOfFreeLightFallsAtEveryDoublingOfTheBoxFromTheSideEight4D` |
| 2423 | `FirstDifferencesOnTheChartOfARegionOfTheWilsonActionAtTwoAndThreeBackgrounds4D` |
| 2424 | `ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D` |
| 2425 | `ChartLinkOfTheAxialChartAsTheOrderedProductOfTheSquaresOfItsLadder4D` |
| 2426 | `CheckerboardCurvatureOfZeroDyadicMeansAgainstTheCurlFormOfATwoModeField4D` |
| 2427 | `FourColouringOfTheLinksOfTheEvenTorusAndTheMeanOverOneLinkUnderASquareWeight4D` |
| 2428 | `MeanOfAWordOfMutuallyFreeLinksOfTheTorusAndARateForEveryCompactGroup4D` |
| 2429 | `MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D` |
| 2430 | `CentredFormOfAnExpansionFromItsNearPairsAndTheVariancesOfTheConditionalMeans4D` |
| 2431 | `MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D` |
| 2432 | `SecondPremiseOfSU2FromTheExcessVarianceOfOneBoxAndTheTwoCarries4D` |
| 2433 | `EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D` |
| 2434 | `SharpMidpointOfTheKernelTermOfACoarseLinkByTheSlopeOfThePeak4D` |
| 2435 | `CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D` |
| 2436 | `PairsWithNoCommonLinkOfAnExpansionOverTheSliceArePaidByTheConditionalMeans4D` |
| 2437 | `DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D` |
| 2438 | `AlignmentOfThePathsOfARegionalChartWithACoarseValueMovedAlongASubgroup4D` |
| 2439 | `CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D` |
| 2440 | `SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D` |
| 2441 | `WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D` |
| 2442 | `SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D` |
| 2443 | `ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D` |
| 2444 | `CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D` |
| 2445 | `SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D` |
| 2446 | `LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D` |
| 2447 | `LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D` |
| 2448 | `CopiesOfAWalkOfTheClosedTileOfTheSliceAreTheWalksOfItsMirrorImages4D` |
| 2449 | `FloorOfTheStiffnessOfARightMoveWithTheLossOfTheSecondOrderAtUnitaryPaths4D` |
| 2450 | `RegionalChartPotentialAtThreeCoarseFieldsWithTheConstantOfTheKernel4D` |
| 2451 | `StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D` |
| 2452 | `SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D` |
| 2453 | `OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D` |
| 2454 | `ChainsOfTheHierarchyByFactorsAndTheBridgeOfOneMoveFromItsShift4D` |
| 2455 | `AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D` |
| 2456 | `MeanSquareOfTheMeanOfAWalkOfSU2OverFreeLinksFromTheMeanOfASquareOfTheSlice4D` |
| 2457 | `MeanOverTheGaugeMembersOfAClosedChainOfCharactersOfSU2ContractedOneSiteAtATime4D` |
| 2458 | `SectorsOfTheClosedWalksOfFourLinksInTheSpinExpansionOfTheLayerOfSU24D` |
| 2459 | `FifteenDoublesOfABoxAndTheBarOneTenth4D` |
| 2460 | `CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D` |
| 2461 | `EndOfTheHierarchyFromALevelOfSquareMeanAtMostOneEighth4D` |
| 2462 | `LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D` |
| 2463 | `EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D` |
| 2464 | `StepsOfTheTwoPointFunctionBeyondTheReachOfItsLawFromViolationsOfScaling4D` |
| 2465 | `TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D` |
| 2466 | `SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D` |
| 2467 | `LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D` |
| 2468 | `AnnulusMomentsInFixedOrdersWithTheTopRungOfTheLadderFromItsSmoothScreens4D` |
| 2469 | `SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D` |
| 2470 | `PairingOfTheMeanOfTheWordOfThreeSidesOfASquareOfSU2WithEveryMemberAtTheSecondWindow4D` |
| 2471 | `LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D` |
| 2472 | `EndTheoremOfSU2WithTheStepsOfItsTwoPointFunctionAndTwoLimitsOfItsStressField4D` |
| 2473 | `CutLayerOfSU2LessTheTermsOfTheFourLinkWalksIsASumOverTheOtherChoicesOfSpins4D` |
| 2474 | `TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D` |
| 2475 | `SecondRungOfSU2FromTheSumOverThePairsOfTheOtherChoicesOfSpinsOfTheLayer4D` |
| 2476 | `SecondRungOfSU2FromTheNearPairsOfTheOtherChoicesAndTheirConditionalMeans4D` |
| 2477 | `CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D` |
| 2478 | `MeanOfTheWordOfThreeSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D` |
| 2479 | `LawOfTheFifteenForTheWavesOfABoxAndTheCrossingNumberOfLight4D` |
| 2480 | `PinOfALadderLevelFromTwoSidedRatiosAcrossCleanScreensInTheLaddersOwnLetters4D` |
| 2481 | `MeanOverSixLinksOfTheWalkRoundTwoSquaresOfSU2WithFarSidesAtTheSecondWindow4D` |
| 2482 | `StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D` |
| 2483 | `AnnulusMomentsInFixedOrdersFromBoundsOfTheLadderTermsOutsideEvents4D` |
| 2484 | `GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D` |
| 2485 | `SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D` |
| 2486 | `IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D` |
| 2487 | `EndOfTheHierarchyOfEveryCompactConnectedGroupIsTheConstantWeight4D` |
| 2488 | `AnnulusMomentsWithTheTopLevelSuppliedFromMomentsOfTheLadderTermsBelow4D` |
| 2489 | `EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D` |
| 2490 | `EndTheoremOfSU2FromOneColdBoxAboveAThresholdAndTheEndpointBoundsOfTheDoubledBox4D` |
| 2491 | `SectorOfAnyClosedWalkThroughDifferentSitesInTheSpinExpansionOfTheLayerOfSU24D` |
| 2492 | `EndTheoremOfSU2OnTheAnnulusMomentsAndStressExcessFromTheFormsOfTheFirstPremise4D` |
| 2493 | `MidpointClauseIsInvarianceOfTheCorrelatorsAtALogarithmicResolution4D` |
| 2494 | `BilinearCurvatureOfSU2AsTheDotProductOfThePauliReadingsOfItsTwoPlaquettes4D` |
| 2495 | `EndTheoremOfEveryGroupWithTheAnnulusMomentsTheLawAndCarryAndTheStressExcess4D` |
| 2496 | `PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D` |
| 2497 | `SecondMirrorOfTheCubeOfAColdBoxAndAlongAColdSchedule4D` |
| 2498 | `ThirdCumulantThroughALadderOfRungs4D` |
| 2499 | `PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D` |
| 2500 | `O4CovarianceOfAFiniteFamilyOfManyPointFunctionsFromOneTurnAtShortSeparations4D` |
| 2501 | `WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D` |
| 2502 | `ColdSequenceFromSummableRelativeRatesOfTheSlopeAlongTheTiltOnTheTwoLoopOrbit4D` |
| 2503 | `PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D` |
| 2504 | `CornerBilinearsOfTheUnitCubeOfSU2AsPairsOfSignedCurrentsInTheAxialChart4D` |
| 2505 | `JointWeightOfTheBadCellsOfAStepFromAnyFineWeight4D` |
| 2506 | `KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D` |
| 2507 | `MidpointClauseIsTheInvarianceOfTheLimitsOfTheCorrelators4D` |
| 2508 | `EachZoomOfTheBoxStandsAlone4D` |
| 2509 | `TheOpenStepOneZoomAtATime4D` |
| 2510 | `EndTheoremOfEveryGroupAndColdScheduleOfSU2FromEachZoomOfTheHierarchyAlone4D` |
| 2511 | `MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D` |
| 2512 | `TurnsOfThePlaneFromTwoMirrorsAndFewerThanFourPowersForEachInsertion4D` |
| 2513 | `EvolutionsAlongTheTwoLightRaysOfADatumWithItsSpectrumInTheCone4D` |
| 2514 | `ConeOfTheSpectrumOfAVectorThatASecondMirrorReads4D` |
| 2515 | `TurnsOfAFunctionOfLabelledPlacesOfThePlaneWithTwoMirrors4D` |
| 2516 | `FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D` |
| 2517 | `PairOfTwoCornerBilinearsOfSU2InOneChartAndTheLatticeProjection4D` |
| 2518 | `ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D` |
| 2519 | `RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D` |
| 2520 | `ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D` |
| 2521 | `PairOfTwoWordsOfCornerBilinearsOfSU2InOneChartWithItsKernel4D` |
| 2522 | `ScaleOfThePairOfTwoWordsOfCornerBilinearsOfSU2OnThePowerWindow4D` |
| 2523 | `LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D` |
| 2524 | `FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D` |
| 2525 | `ExcessOverThePairsForWeightedSumsOverCells4D` |
| 2526 | `TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D` |
| 2527 | `ChainOfSmearedInsertionsGainsHalfTheTransverseDimensionForEach4D` |
| 2528 | `ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D` |
| 2529 | `LevelsOfAFunctionOfTimeAndLengthFromItsPositivityInTheMirrorOfTheTime4D` |
| 2530 | `FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D` |
| 2531 | `FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D` |
| 2532 | `ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D` |
| 2533 | `ExcessForWeightedSumsOverThreeThinTubesOfSU2AtTheLatticeScale4D` |
| 2534 | `CovarianceOfTheStapledBlockKernelUnderThePermutationsOfTheAxes4D` |
| 2535 | `PositiveSumsOfAKernelSummedAlongPathsAgainstAWeight4D` |
| 2536 | `AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D` |
| 2537 | `StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D` |
| 2538 | `O4InvarianceOfAFunctionOfOneSeparationFromItsPositivityInTwoMirrors4D` |
| 2539 | `LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D` |
| 2540 | `LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D` |
| 2541 | `BoundsOfTheSixNumbersOfSingleCellsOfSU2OnTheAxisAndTheComparisonUnderCarries4D` |
| 2542 | `LawOfTheDifferenceOfTwoCurvatureComponentsOfSU2AtTheScaleOfTheLattice4D` |
| 2543 | `FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D` |
| 2544 | `ReflectionAsymptoticsFromShiftDifferencesWithGrowingCoefficients4D` |
| 2545 | `FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D` |
| 2546 | `SumRulesOfTheTwoRegularityPredicatesOfExponentiallyCoupledLayers4D` |
| 2547 | `FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D` |
| 2548 | `FreeBaseTowerReductionAtTheClassLawWithGrowingCurvatureMultipliers4D` |
| 2549 | `LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D` |
| 2550 | `TowerStatementAtTheClassLawWithGrowingCurvatureMultipliers4D` |
| 2551 | `ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D` |
| 2552 | `EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D` |
| 2553 | `TowerWithTheFourKindsOfCurvatureRowsAndItsLawsAtTheClassWithGrowth4D` |
| 2554 | `RowsOfTheTowerWithFourKindsAtTheTwoTagsOfTheDifferenceOfCurvatureComponents4D` |
| 2555 | `EndTheoremsOfTheLibraryAtTheTowerStatementWithGrowingCurvatureMultipliers4D` |
| 2556 | `ThirdFloorOfTheTowerWithFourKindsFromThePairOfTheDifferenceFieldAndItsState4D` |
| 2557 | `FirstMemberOfConjunct43ForTheFourKindTowerOfSU2FromTheCarryOfTheDifferencePair4D` |
| 2558 | `ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D` |
| 2559 | `ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D` |
| 2560 | `FreeBaseTowerReductionWithGrowingCurvatureMultipliersAtABaseExponent4D` |
| 2561 | `TowerStatementWithGrowingCurvatureMultipliersAtABaseExponent4D` |
| 2562 | `EndTheoremsOfTheLibraryAtTheTowerStatementWithGrowthAtABaseExponent4D` |
| 2563 | `ManyPointFunctionsWithTwoMirrorsAndTheLatticeSymmetriesAreInvariantUnderRotations4D` |
| 2564 | `LawsOfTheTowerWithFourKindsAtTheClassWithGrowthAtABaseExponent4D` |
| 2565 | `CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D` |
| 2566 | `ConjunctsFortyOneAndFortyTwoForTheFourKindTowerOfSU2FromTheTwoCarries4D` |
| 2567 | `TowerStatementAtABaseExponentForSU2FromThreeCarriesAndItsOtherConjuncts4D` |
| 2568 | `MidpointClauseFromTheProductBoundAndTheModulusAlongAColdSchedule4D` |
| 2569 | `EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D` |
| 2570 | `CarriesOfTheThreeTowerPairsOfSU2FromTheirStepsOverSingleRungs4D` |
| 2571 | `FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D` |
| 2572 | `EndTheoremOfSU2WithStepsOverSingleRungsAndTheFiveStatementsOfTheTower4D` |
| 2573 | `PairOfACentredFieldFromTheBoundOfItsAnnulusConditionalOnAnEvent4D` |
| 2574 | `CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D` |
| 2575 | `PairOfARawChannelOfATowerFromTheBoundOfItsAnnulusConditionals4D` |
| 2576 | `EndTheoremOfSU2OnEveryBaseTowerOfTheClassWithTheTwoRowsTheCarriesRead4D` |
| 2577 | `LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D` |
| 2578 | `FloorsOfTheReflectedPairsOnEveryBaseTowerWithAFreeOffDiagonalStressFactor4D` |
| 2579 | `LatticeStressFieldOfSU2OnConstantFieldsOfOneColourAndTheTensorLawAtSecondOrder4D` |
| 2580 | `NoPairOfPositiveMultipliersMakesTheSecondOrderOfTheStressRowTurnAsATensor4D` |
| 2581 | `LimitsOfTheTwoPointFunctionsAreInvariantUnderO4FromTwoMirrorsAndTheLawOnTheAxis4D` |
| 2582 | `FurtherLawsOfTheLatticeStressFieldWithTheSignOfItsDiagonalChanged4D` |
| 2583 | `QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D` |
| 2584 | `MidpointClauseFromTheProductBoundFromThreePointsOnAlongAColdSchedule4D` |
| 2585 | `FourPairingsOfTheStressExcessOnTheAxisFromTheCarryOfTheTwoPointFunction4D` |
| 2586 | `QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D` |
| 2587 | `PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D` |
| 2588 | `ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D` |
| 2589 | `PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D` |
| 2590 | `CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D` |
| 2591 | `RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D` |
| 2592 | `CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D` |
| 2593 | `GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D` |
