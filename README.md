# ClayMasterAssembly4D: the verification folder

Main file: `Aperanton/ClayMasterAssembly4D.lean` (Lean 4.35.0, Mathlib at the revision pinned in
`lake-manifest.json`). Library commit: `51ab8ce06afbcd334fdefdeab86895e4da7df71e`, 2026-12-19.
The main file is the library's file as of commit `8fe940b75e1997b5697f10452d5dea5f543e1365`.

The [index](INDEX.md) links all 1,452 Lean modules. Its first table lists the 452 files
beyond the first 1,000 shown on GitHub.

The [sparse Wilson comparison](Aperanton/SparseWilson4D.lean) accompanies Sections 6.2
and 6.4 of the preprint. The [axiom report](Probes/SparseWilson4D/Axioms_SparseWilson4D.out)
covers its 35 theorems and lemmas. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

The main file is one module: 45 theorems, 13 definitions and 13 aliases, in 19 pieces. Its header
lists the pieces in order. The comment above each statement says what the statement is proved
from, and the statement itself, with every hypothesis it takes, is what `#check` prints (step 5
below).

## 1. What is in the folder

* `Aperanton/`: 1,452 library modules. 914 are the main module and every library module it
  imports, down to Mathlib. 538 more are the modules cited beside the main file that it does not
  import, with their imports; among them are the roots entered after the main file (section 4).
  `MODULES.tab.txt` lists every module with its root line in the library and its place.
* `Aperanton.lean`: the root file. It imports the main module, then the cited modules.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the package files of the library.
* `Probes/`: for each module that has one, the axiom probe `Axioms_<Module>.lean` and its
  record `Axioms_<Module>.out` (1,690 files).
* `records/`: the records of the five entries of the main module (the root builds, the probe
  runs, the compiles of the text alone before the entries).
* `The mass gap of four-dimensional Yang-Mills theory from the Wilson lattice - Edwin Boston III - 2026-12-12.md`:
  the preprint, as its text stood on 2026-12-19. Each statement it marks **Proven** names the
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
   modules it imports. `lake build` compiles all 1,452.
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
written. The files are the library's, every import of a file of the folder is a file of the
folder or of a pinned dependency (Mathlib, Batteries), and the library's root build at the commit
above is the build of record.

## 4. The roots entered after the main file

The library's root file has 1,588 lines at the commit above; the main file is root 1264. The
324 modules of the roots 1265 to 1588 are in this folder with their imports and their probes.
Each probe record `Probes/<Module>/Axioms_<Module>.out` lists the axioms of every statement of
its module; for the roots 1338 to 1588 (4,792 statements in 251 modules) every statement
depends on `propext`, `Classical.choice` and `Quot.sound` only.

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
