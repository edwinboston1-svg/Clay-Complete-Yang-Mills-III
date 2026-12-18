/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
import Aperanton.TwoWallsToClayStandard4D
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D
import Aperanton.FinishLineUnificationAndReduction4D
import Aperanton.AssemblyLimitDataOnTheComplexNumbers4D
import Aperanton.ClayMasterAssembly4D
import Aperanton.ForwardStepAtTheLastColdCouplingsGivesColdBoxesAtUnboundedCouplings4D
import Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
import Aperanton.SwapDefectSublevelSlopeAll4D
import Aperanton.KillingCurvatureAndHalfTimeEntropy4D
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
import Aperanton.ZeroModeCommutatorSimonBartaGap4D
import Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D

/-!
# The remainder of the step, a principal submatrix and a Schur complement, the transfer step
# of root 1368 (the chain it gives, the limit of that chain, a model for which it fails), the
# gap equation along a straight line of kernels, the step from the slope at tilt `0`, the
# slope at the last cold couplings (and what a phase boundary does to its bounds), the gap of
# a box against the inverse-square threshold, the inverse of a coercive form of finite range as
# a sum of squares of finite range at the dyadic scales, the Gaussian measure of that inverse
# scale by scale, and a field of finite range on independent coordinates

Namespace `Aperanton.MultiscaleUVRGBlockPolymerEngine4D`. The module imports root 1394
(`CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D`, through which it reaches root 1321's
`posDef_logDet_and_trace_bounds_of_form_sandwich`), root 1368 (`TwoWallsToClayStandard4D`), root
1369 (`FinishLineUnificationAndReduction4D`), `PolymerSoftBlockAndCovariantWalsh4D`,
`AssemblyLimitDataOnTheComplexNumbers4D`, root 962
(`TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D`), root 1264 (`ClayMasterAssembly4D`,
through which it reaches roots 942, 955, 1221, 1235 and 1260), root 1327
(`ForwardStepAtTheLastColdCouplingsGivesColdBoxesAtUnboundedCouplings4D`), root 122
(`SwapDefectSublevelSlopeAll4D`), root 467 (`KillingCurvatureAndHalfTimeEntropy4D`), root 591
(`TaperedTypicalOutsideAndCoareaDrift4D`), root 701
(`FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`), root 1334
(`InverseSquareKnabeAndPinnedBoxBismutWard4D`), root 1335
(`ZeroModeCommutatorSimonBartaGap4D`), root 1366 (`ColdBoxesAlongTheOrbitAtEverySize4D`),
`UnboundedColdCouplings4D` (through which it reaches `LastColdRateControl`), root 547
(`IntraBlockHessianDecay4D`, through which it reaches `nonTreeHessMat` of root 542) and root
1423 (`SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D`), and uses their statements by
name.

## What it proves
* `MUV1` (`coarseBoltzmann4D_stapled_eq_exp_mul_stepStapledWeight_and_polymerRem`). ACT (c)
  AFTER ROOT 1394. For every faithful carrier: `coarseBoltzmann4D` of the stapled kernel is
  `exp (β d |P_f|)` times `stepStapledWeight` of the deficit Wilson weight; so the logarithm of
  the ratio of two values of the first is that of the second, and
  `polymerRem(V) - polymerRem(1) = log (W(V) / W(1)) + b S_W(V)`.
* `MUV2` (`excisedSubmat`, `zeroExtendVec`,
  `excised_principal_submat_coercive_and_blockSchur_logDet`). For symmetric `H₀` with
  `c₀ ∑ v_i² ≤ vᵀ H₀ v` and symmetric `Δ` whose form on a set `S` of indices is at most
  `η c₀ ∑ v_i²` in size, `η < 1`: the submatrix of `H₀ + Δ` on `S` is symmetric, its form is at
  least `(1 - η) c₀ ∑ v_i²` and its determinant is positive; no condition is placed on the
  entries of `Δ` outside `S × S`. For a symmetric block matrix `M = [[A, B], [Bᵀ, D]]` with
  `c_D ∑ w_j² ≤ wᵀ D w` and `c_M ∑ u_k² ≤ uᵀ M u`: `S_A = A - B D⁻¹ Bᵀ` is symmetric,
  `det D`, `det S_A`, `det A` are positive, `det M = det S_A * det D`, `vᵀ S_A v ≤ vᵀ A v` and
  `log det S_A ≤ log det A`.
* `MUV3` (`MultiscaleUVRGStep4D`, `geom_contraction_uniform_bound`,
  `geom_contraction_tendsto_zero`, `multiscale_uv_rg_inductive_contraction`,
  `multiscale_uv_rg_and_cold_anchor_imply_clay_standard_4D`). `MultiscaleUVRGStep4D A c₁` is a
  structure: constants and a `Section5PolymerTransferStep4D A c₁ …` of root 1368. FROM such a
  structure and one cold box above the threshold of root 1368: a cold chain with the limit of
  its lengths (root 1368), and for any nonnegative sequence `u` with
  `u (k + 1) ≤ q u k + C / (y k)²`, `0 ≤ q < 1`: the bound `q ^ k u 0 + (C / c₁²) / (1 - q)` and
  `u k → 0`. With a `Wall2WeakCouplingCorrelatorControl4D A c₁` in addition: the conclusion of
  root 1368's `two_walls_imply_clay_standard_yang_mills_4D`.
* `MUV4` (`length_tendsto_of_invSq_steps`,
  `section5_chain_reading_tendsto_zero_at_finite_length`, `section5_step_at_the_zero_function`,
  `asympFreeModel_refutes_section5_step`, `asympFreeModel_wall1_holds_and_section5_fails`,
  `asympFreeModel_admits_no_multiscaleUVRGStep`, `clayStandard_of_root1368_nonempty`). THE
  CHAIN OF THE TRANSFER STEP, AND A MODEL FOR WHICH THE STEP FAILS. Couplings that follow the
  two-loop step within `C / y²` and tend to infinity have `2 ^ m` times their two-loop spacing
  convergent to a positive number. FROM a `Section5PolymerTransferStep4D` and one cold box
  above the threshold: a chain along which the side times the spacing tends to a length
  `L > 0` AND the reading `A (y m) (2 ^ m M)` tends to `0`. At the function `A = 0` the step
  holds (the control). For the model
  `asympFreeModelDefect c₁ β N = (1 / 80) exp (1 - N a₂(β))` of root 1366, a function of the
  side times the two-loop spacing: the first hypothesis of root 1368 holds (a cold orbit), and
  `Section5PolymerTransferStep4D` fails at every choice of its constants, so the model has no
  `MultiscaleUVRGStep4D`. The structure `ClayStandardYangMills4D c₁ ℓ` of root 1368 has an
  element at every `c₁ > 0` and `ℓ > 0`, with no hypothesis.
* `MUV5` (`integral_one_div_line_defect_eq_and_le_and_lt`, `gapEquation_line_multiplier_lt`,
  `gapEquation_line_ratio_lt_of_matched_ends`). THE GAP EQUATION ALONG A STRAIGHT LINE OF
  KERNELS. On a finite measure, for measurable `X`, `Y` that are at least `c > 0` and
  `0 ≤ t ≤ 1`: `(1 - t) ∫ 1 / X + t ∫ 1 / Y - ∫ 1 / ((1 - t) X + t Y)` is the integral of
  `t (1 - t) (X - Y)² / (X Y ((1 - t) X + t Y))`, so
  `∫ 1 / ((1 - t) X + t Y) ≤ (1 - t) ∫ 1 / X + t ∫ 1 / Y`; for `0 < t < 1` the
  inequality is strict when `X ≠ Y` on a set of positive measure. For two kernels `A₀`, `A₁`
  with multipliers `lam₀`, `lam₁` that solve the gap equation `∫ 1 / (A + lam) = 1`, with
  `A₀ + lam₀ ≠ A₁ + lam₁` on a set of positive measure: at every
  `lam ≥ (1 - t) lam₀ + t lam₁` the integral of `1 / ((1 - t) A₀ + t A₁ + lam)` is below
  `1`, so a multiplier that solves the gap equation of the kernel `(1 - t) A₀ + t A₁` is
  strictly below `(1 - t) lam₀ + t lam₁`. If the two ends have one ratio `m2` of the
  multiplier to a stiffness (`lam₀ = m2 Z₀`, `lam₁ = m2 Z₁`, `Z₀, Z₁ > 0`), the ratio
  `lam / ((1 - t) Z₀ + t Z₁)` of every inner point of the line is strictly below `m2`. The
  equation is the gap equation of the O(N) model at infinite `N` with a quadratic weight of
  kernel `A`; the line is the straight line between two such weights. Root 1221
  (`FirstStatementExactForm4D`, `uvColdTiltSandwich_iff_wholeTilt_and_upperEndpoint`) shows
  that the sandwich of root 942 asks, at every box at the bar above its threshold, the sign
  of the tilt slope on the whole of the straight line `exp (b S + t R)`, `0 ≤ t ≤ 1`, from
  the Wilson weight of that box to the blocked weight of the doubled box.
* `MUV6` (`TiltZeroSlopeBound`, `swapDefect4D_le_of_tiltZeroSlopeBound`,
  `swapDefect4D_step_between_of_tiltSlope_zero_and_tiltCurvature`,
  `tiltZeroSlopeBound_of_endpointSlope_and_curvature`,
  `tiltZeroSlopeBound_of_endpointSlopeAndCurvatureAtLastCold`,
  `tiltSlope_zero_nonpos_of_uvColdTiltSandwich`,
  `not_uvColdTiltSandwich_of_tiltSlope_zero_pos`, `TiltZeroSlopeRoute`,
  `oneSided_matching_of_tiltZeroSlopeBounds`, `matchingRoute_of_tiltZeroSlopeRoute`,
  `carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement`,
  `tiltSlope_zero_twoLoopStep_eq_sameCoupling_add_defectSlope_add_condFluctDress`,
  `sum_range_invSq_along_twoLoopOrbit_le`, `tiltZeroSlopeRoute_of_slopes_and_invSq_curvature`,
  `simple_tiltZeroSlopeRoute_of_bounds_along_orbit`, `groundedTheory_of_tiltZeroSlopeRoute`,
  `completeTheory_of_tiltZeroSlopeRoute`, `clayStatements4D_of_tiltZeroSlopeRoute_per_group`).
  THE STEP FROM THE SLOPE AT TILT `0`. `TiltZeroSlopeBound G s b β δ L` is the statement: for
  some sharpness `a` of the stapled kernel and some number `c_hi`, of either sign, that bounds
  the curvature of the tilt of root 955 on `[0, 1]`, twice the mean of the remainder of the
  half box minus the mean of the remainder of the full box, both under Wilson's weight at
  `b`, plus `c_hi / 2`, is at most `δ`; the difference of the two means is the slope of the
  tilted comparison at tilt `0`. For a continuous plaquette function `s` and `β, b ≥ 0` it
  gives `swapDefect4D G s β (2 L) ≤ swapDefect4D G s b L + δ`; and with the curvature between
  `-c_lo` and `c_hi` on `[0, 1]` the comparison of the doubled side at `β` lies between the
  comparison of the side at `b` plus the slope at tilt `0` minus `c_lo / 2` and the same plus
  `c_hi / 2`. The hypotheses of root 955's step with positive slack (a bound `c_hi ≥ 0` of
  the curvature and the difference of the two means plus `c_hi` at most `ε`) give the bound
  with the loss `ε`; root 1327's `EndpointSlopeAndCurvatureAtLastCold L β₀ g` gives it with
  the loss `0` at every side whose last cold coupling `b` is at or above `β₀`, for the step
  from `b` to `b + g b`. FROM the sandwich of root 942 above `β_uv`: at every side whose last
  cold coupling `b` is at or above `β_uv`, some sharpness has the difference of the two means
  at most `0` for the step from `b` to `b + Δ₂(b) - C_rem / b²`; so one such side at which
  every sharpness has it positive refutes the sandwich. `TiltZeroSlopeRoute F M` is the
  statement: one coupling `x₀ > 0` whose box of the side `M` is under the bar by `Δ`, and at
  every rung `k` of the orbit of `x₀` under the explicit two-loop step the bound at tilt `0`
  of the step from the side `2 ^ k M` to the doubled side, with losses whose partial sums are
  at most `Δ`. On a base side `M > 0` it gives Route A of root 1264 (`MatchingRoute F M`). The
  explicit two-loop step of root 1235 is the coupling plus the Caswell-Jones increment `Δ₂` of
  root 942; so, by root 962, the slope at tilt `0` of the step from `y` on the side `L` to the
  two-loop step of `y` on the side `2 L` is three means under Wilson's weight at `y`: the slope
  at tilt `0` of the step from `y` to `y`, plus `Δ₂(y)` times `defectSlope` at `y` (twice the
  mean action of the half box minus the mean action of the full box, the derivative of the
  comparison of the side `L` in the coupling when `y > 0`), plus twice the mean on the half
  box minus the mean on the full box of the integral over `[y, y + Δ₂(y)]` of the conditional
  fluctuation mean of the plaquette sum minus the plaquette sum. For `x₀ > 0` and `C ≥ 0` the
  partial sums of `C / y_j ^ 2` along the orbit `y_j` of `x₀` are at most
  `C (1 / x₀ ^ 2 + 1 / (c₁ log 2 · x₀))`, `c₁` the one-loop slope of the carrier. So, for a
  rung `k₀` with `y = y_k₀`: FROM the bound at tilt `0` with the loss `σ k` at the rungs
  `k < k₀`, a sharpness at every rung `k ≥ k₀` with the slope at tilt `0` at most `σ k` and
  the curvature of the tilt at most `C / y_k ^ 2` on `[0, 1]`, partial sums of `σ` at most
  `S₀`, and the box of the side `M` at `x₀` under the bar by
  `S₀ + (C / 2) (1 / y ^ 2 + 1 / (c₁ log 2 · y))`: the route on the base `M`. For every
  compact connected simple Lie group whose carrier is faithful, on every base side
  `M ≥ 13728` and from every coupling `0 < x₀ ≤ 1 / (24 d)`, `d` the dimension of the carrier,
  the bounds at tilt `0` along the orbit with losses of partial sums at most `31 / 2800` give
  the route: the entry box is root 1260's `ERF11`. FROM the route on a base side `M > 0` and
  the four statements on the fields: a grounded theory whose gap is `log (20 / 17) / ℓ_conf`;
  for a simply connected group, FROM the route, the four statements and the statement on the
  tower: the grounded theory, the complete theory and the complete theory of a faithful
  carrier (root 1264's Pieces 7 and 8 at Route A). FROM the route for a simply connected
  cover of every compact connected simple Lie group, with the three layer statements at
  every cold faithful two-loop schedule of the cover: the uniform-carrier statement and the
  statement of the target (root 1260's `ERF28`). No sign of the slope is asked at any tilt,
  and the sandwich is not asked.
* `MUV7` (`vorticityShift`, `defectSlope_eq_vorticityShift`, `defectSlope_nonneg_at_lastColdOf`,
  `defectSlope_and_vorticityShift_have_one_sign`, `vorticityShift_nonneg_at_lastColdOf`,
  `le_taylor_of_hasDerivAt_of_le`, `swapDefect4D_le_taylor_of_curvature_forward`,
  `swapDefect4D_double_le_bar_of_slope_and_curvature`,
  `lastColdOf_add_le_double_of_slope_at_bar_and_curvature`,
  `slope_or_curvature_large_of_failed_gain`,
  `lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature`,
  `lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature`, `isGreatest_lastColdOf`,
  `unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`,
  `unboundedCold_of_log_slope_at_bar_and_logSq_curvature`,
  `unboundedCold_of_envelope_vorticityShift`, `hasDerivAt_scaling_comparison_at_level`,
  `scalingModelDefect`, `scalingModelDefect_le_bar_iff`, `hasDerivAt_scalingModelDefect`,
  `hasDerivAt_scalingModelDefect_at_bar`, `hasDerivAt_twoLoopSpacing`,
  `asympFreeModel_slope_at_bar_and_on_the_band`, `unboundedCold_asympFreeModel`,
  `criticalModelDefect`, `criticalModelDefect_le_bar_iff`, `criticalModel_isGreatest_cold`,
  `not_unboundedCold_criticalModel`, `hasDerivAt_criticalModel_at_lastCold`,
  `criticalModel_reciprocal_slopes_le`, `HotFrom`, `not_unboundedCold_of_hotFrom`,
  `exists_hotFrom_iff_not_unboundedCold`, `exists_isGreatest_cold_of_hotFrom`,
  `lastColdOf_lt_of_hotFrom`, `lastColdOf_add_sum_gains_lt_of_hotFrom`,
  `lastColdOf_test_ladders_lt_of_hotFrom`, `frequently_slope_or_curvature_gt_of_hotFrom`,
  `swapDefect4D_frequently_slope_or_curvature_gt_of_hotFrom`,
  `lastColdOf_frequently_slope_or_curvature_gt_of_hotFrom`,
  `frequently_band_slope_gt_envelope_of_hotFrom`,
  `frequently_vorticityShift_gt_envelope_of_hotFrom`, `criticalModel_hotFrom`,
  `criticalModel_double_of_le_seventy_five`, `criticalModel_eventually_slope_at_lastCold_gt`,
  `analyticControlLastCold`, `analyticControlLastCold_pos`, `analyticControlLastCold_lt_one`,
  `analyticControlLastCold_pow`, `analyticControl_eq_of_nonneg`,
  `analyticControl_isGreatest_lastCold`, `analyticControl_hotFrom_one`,
  `hasDerivAt_analyticControl`, `deriv_analyticControl_at_lastCold_ge`,
  `analyticControl_eventually_slope_at_lastCold_gt`,
  `analyticControl_eventually_slope_at_lastCold_gt_envelope`, `analyticControl_counterexample`,
  `flatBarModelDefect`, `flatBarModelSlope`, `flatBarModelCurvature`,
  `hasDerivAt_flatBarModelDefect`, `hasDerivAt_flatBarModelSlope`,
  `flatBarModel_double_of_le_seventy_five`, `flatBarModel_hotFrom`,
  `flatBarModel_isGreatest_cold`, `flatBarModelSlope_at_lastCold`,
  `flatBarModel_frequently_curvature_gt`). THE SLOPE AT THE LAST COLD COUPLINGS. The comparison
  of the side `N` is `swapDefect4D`, its slope in the coupling is `defectSlope` (twice the mean
  action of the half box minus the mean action of the full box) and the derivative of the
  slope is `defectCurvature` (twice the variance of the action of the half box minus the
  variance of the action of the full box). `vorticityShift L β N` is twice the sum over the
  links of the half box of the mean squared link vorticity of root 467 minus that sum for the
  full box. For a compact connected simple Lie group and `N ≥ 2` the slope is
  `β d / (4 c_K dim)` times the vorticity shift (root 467), so at `β > 0` the two are positive
  together, negative together and zero together; the slope is nonnegative at the last cold
  coupling of every side `N > 0`, and the vorticity shift at that coupling for `N ≥ 2`. For
  every compact group, every continuous plaquette function, `N > 0`, `b > 0` and `δ ≥ 0`: a
  bound `K` of the curvature on `[b, b + δ]` gives the comparison at `b + δ` at most the
  comparison at `b` plus `s δ + (K / 2) δ²`, `s` the slope at `b`; for the real part of the
  character of a continuous unitary representation, that bound, a cold box `(b, N)` and
  `s δ + (K / 2) δ² ≤ 1 / 1200` give the box `(b + δ, 2 N)` cold. For a simple group with `b`
  the last cold coupling of the side `N`: `b + δ` is then at most the last cold coupling of
  the side `2 N`; a doubling that does not gain `δ` has `s δ + (K / 2) δ² > 1 / 1200`, so
  `s δ > 1 / 2400` or `K δ² > 1 / 1200`; finitely many doublings on one base side add their
  gains; on the base sides `2` and `3`, with `b_N` the last cold coupling of the side `N`,
  this reads `b_2 + δ_2 + δ_4 ≤ b_8` and `b_3 + δ_3 ≤ b_6`. FROM a slope at most `c (k + 1)` at
  the last cold coupling `b_k` of the side `2 ^ k M` and a curvature at most `κ² (k + 1)²` on
  `[b_k, b_k + 1 / (max (2400 c) (35 κ) (k + 1))]`, at every `k`: cold boxes at unbounded
  couplings. FROM `β d / (4 c_K dim)` times the vorticity shift at most `F_env β (k + 1)`,
  `F_env` continuous, at every coupling at or above `b_k` at which the comparison of the side
  `2 ^ k M` is at most `1 / 75`, on a base side `M ≥ 2`: cold boxes at unbounded couplings
  (root 701's `unboundedCold_of_continuous_envelope_linear_slopes` through root 467). A
  comparison `f (N a(β))` of a profile `f` and a function `a` of the coupling has, at a box
  with `N a(β) = x`, the slope `(x f'(x)) (a'(β) / a(β))`. Two models of that form.
  `scalingModelDefect a β N = (1 / 80) exp (1 - N a(β))` has a cold box exactly when
  `N a(β) ≥ 1` and at a box on the bar the slope `(1 / 80) (-a' / a)`. With `a` the two-loop
  spacing it is the model of root 1366: its slope at a box on the bar is
  `(1 / 80) (1 / c₁ - (51 / 121) / y)`, at every box with `N a ≤ 1` and a reading at most
  `1 / 75` its slope is at most `1 / (75 c₁)`, at every side, and it has cold boxes at
  unbounded couplings. With `a(β) = max (β_c - β) 0` it is `criticalModelDefect β_c`: the
  last cold coupling of the side `N` is `β_c - 1 / N`, the slope there is `N / 80`, the
  reciprocals of the slopes along the sides `2 ^ k M` have partial sums at most `160 / M`,
  and no box is cold at or above `β_c`.
  WHAT A PHASE BOUNDARY DOES TO THE BOUNDS. The step from the slope and a bound of the second
  derivative is a statement on three real functions (`le_taylor_of_hasDerivAt_of_le`), and the
  statement that concludes cold boxes at unbounded couplings from the slope at the bar and the
  curvature holds for every function `A` of the coupling and the side that has the doubling law
  at the bar `1 / 75`, a greatest cold coupling `b_k` of every side `2 ^ k M`, and two
  derivatives in the coupling at or above them
  (`unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`); the statement for a simple
  group is that statement at its comparison, whose last cold coupling is the greatest cold
  coupling of its side. `HotFrom A β_c` says that the box of every side `N > 0` is hot at every
  coupling `β ≥ β_c`; it holds at some `β_c` exactly when `A` has no cold boxes at unbounded
  couplings, and a function with it is said here to have a phase boundary. Under it every side
  at which `A` is continuous in the coupling and cold at some coupling has a greatest cold
  coupling, below `β_c`. FOR A FUNCTION WITH THE DOUBLING LAW, THE GREATEST COLD COUPLINGS, THE
  TWO DERIVATIVES AND A PHASE BOUNDARY: at every `c, κ > 0`, at infinitely many rungs `k`, the
  slope at `b_k` is above `c (k + 1)` or the second derivative is above `κ² (k + 1)²` somewhere
  on `[b_k, b_k + 1 / (max (2400 c) (35 κ) (k + 1))]`. The same holds for the comparison of
  every compact group and every continuous unitary representation with a phase boundary (its
  sides then have greatest cold couplings), and at the last cold couplings of a compact
  connected simple Lie group; for a simple group with a phase boundary, at infinitely many
  rungs some coupling at or above `b_k` at which the comparison is at most `1 / 75` has a slope
  above `F_env β (k + 1)`, `F_env` continuous, and, on a base side `M ≥ 2`, has
  `β d / (4 c_K dim)` times the vorticity shift above it. For a simple group and finitely many
  doublings with the bounds of the step, every `β_c` with `HotFrom` is above the last cold
  coupling of the base side plus the sum of the gains; on the sides `2, 4, 8` and `3, 6` it is
  above `b_2 + δ_2 + δ_4` and above `b_3 + δ_3`. Three functions with a phase boundary. The
  critical model has `HotFrom` at `β_c` and the doubling law, and its slope at the last cold
  coupling of the side `2 ^ k M` is above `c (k + 1)` from some rung on, at every real `c`.
  The function `analyticControl` of `UnboundedColdCouplings4D`, which is
  `(1 / 2) log (1 + β ^ (2 N))` at `β ≥ 0`, has the twelve laws of
  `LastColdRateControl.SoftLaws` (each a theorem of the library for the comparison of Wilson's
  SU(2) theory, the doubling law at the bar `1 / 75` among them), is real-analytic in the
  coupling at every `β > 0`, has `HotFrom` at `1`, has the last cold coupling
  `(exp (1 / 40) - 1) ^ (1 / (2 N))` of the side `N`, has there a slope of at least `N / 41`,
  which is above `c (k + 1)` from some rung on at every real `c` and above `F_env b_k (k + 1)`
  for every continuous `F_env`, and has no cold boxes at unbounded couplings
  (`analyticControl_counterexample`). The function
  `flatBarModelDefect β_c β N = 1 / 80 + (N (β - β_c) + 1)³` has the doubling law, `HotFrom` at
  `β_c`, the last cold coupling `β_c - 1 / N` of the side `N`, the slope `0` at it at every
  side, and, at every `c, κ > 0`, at infinitely many rungs a second derivative above
  `κ² (k + 1)²` somewhere on the interval above.
* `MUV8` (`heatBath4D_inverseSquare_threshold_bracket`,
  `heatBath4D_inverseSquare_threshold_lt_of_powerLaw`,
  `heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side`,
  `exists_side_heatBath4D_inverseSquare_threshold_lt_of_powerLaw`,
  `heatBath4D_inverseSquare_threshold_lt_of_logLaw`, `lt_rpow_of_threshold_lt_powerLaw`,
  `le_heatBath4D_inverseSquare_threshold_of_invSq`,
  `le_heatBath4D_inverseSquare_threshold_of_powerLaw_ge_two`,
  `exists_side_threshold_lt_invSq_iff`, `heatBath4D_inverseSquare_threshold_gt_on_small_sides`,
  `gap_le_one_of_state_moved_by_one_projection`,
  `heatBath4D_box_gap_lt_threshold_of_single_link_state`,
  `sixtyFour_le_of_threshold_lt_of_le_one`, `heatBath4D_gap_of_box_gap_powerLaw`,
  `fencedWindow_gap_pos_of_patch_floor`, `fencedWindow_gap_pos_of_patch_floor_powerLaw`,
  `fencedWindow_patch_side_ge_of_gap_pos`,
  `window_dressedCutMid_poincare_of_fenced_roughSet_patch_floor`,
  `dirichlet_gap_lt_share_of_threshold`, `threshold_lt_quotient_of_gradient_share`,
  `quotient_lt_threshold_of_commutator_free_mode`, `faithfulCarrier_adSq_mulVec_self_eq_zero`,
  `faithfulCarrier_adSq_det_eq_zero`, `faithfulCarrier_adSq_exists_eigenvalue_eq_zero`,
  `su2ZeroMode_potential_collinear_eq_zero`). THE GAP OF A BOX AGAINST THE INVERSE-SQUARE
  THRESHOLD. Write `thr n = 16384 / ((2 n + 1) (2 n + 2))` for the threshold of root 1334,
  whose criterion bounds `‖H φ‖² / ⟨φ, H φ⟩` below by `(81 / 256) (γ_box - thr n)`, `γ_box` a
  gap of the boxes of the side `2 n`. For `n ≥ 1`: `(4096 / 3) / n² ≤ thr n < 4096 / n²`. A
  number `γ ≥ C / n ^ α`, `C > 0`, is above `thr n` when `n ^ (2 - α) ≥ 4096 / C`; for `α < 2`
  that holds at every `n ≥ (4096 / C) ^ (1 / (2 - α))`, so from some side on;
  `γ ≥ C log n / n²` is above `thr n` at `n ≥ exp (4096 / C)`; and `C / n ^ α > thr n` needs
  `n ^ (2 - α) > (4096 / 3) / C`. A number `γ` with `γ n² ≤ 4096 / 3`, or with
  `γ ≤ C / n ^ α`, `α ≥ 2`, `0 ≤ C ≤ 4096 / 3`, is at most `thr n`; `C / n²` is above `thr n`
  at some side exactly when `C > 4096 / 3`. `thr n > 90` for `n ≤ 6` and `thr n > 1` for
  `n ≤ 63`. In a real inner product space, for a finite family of symmetric idempotent linear
  maps: a `γ` with `γ ‖ψ - φ₀‖² ≤ ⟨ψ, ∑ P ψ⟩`, at a state `ψ` moved by exactly one of the maps
  and a `φ₀` in the kernel of all of them, is at most `1`; in the form of the box hypothesis
  of root 1334 such a `γ` is below `thr n` at every side `n ≤ 63`; a `γ ≤ 1` above `thr n` has
  `n ≥ 64`. The criterion of root 1334 at a box gap `γ_box ≥ C / n ^ α` with
  `n ^ (2 - α) ≥ 8192 / C` gives `‖H φ‖² / ⟨φ, H φ⟩ ≥ (81 / 512) C / n ^ α`. The constant of
  root 591's `window_dressedCutMid_poincare_of_fenced_roughSet_tb` is positive when the floor
  `σ_bar` of the patches of the side `m_patch` has
  `(8 / π²)⁴ (1 - (16 (r₀ + 1)⁸ + 2 v) / θ) σ_bar² (m_patch + 1)² > 8 π² r₀² (r₀ + 1)⁸`; so it
  is when `σ_bar² ≥ C / (m_patch + 1) ^ α` and `(m_patch + 1) ^ (2 - α)` is past the matching
  number; root 591's Poincaré inequality is stated from that inequality; and with
  `σ_bar² ≤ 1` and `r₀ ≥ 2` a positive constant has `m_patch ≥ 2000`. For numbers `E`, `G` and
  `nrm > 0` (an energy of a state, a part of it, the square of its norm), with
  `lam n = 2 - 2 cos (π / (2 n + 2))`: `G ≥ lam n * nrm`, `G ≤ σ E` and `σ thr n < lam n` give
  `E / nrm > thr n` and `σ < 1 / 1024`; `E = G + Q`, `Q = 0` and `G ≤ π² / (2 n + 2)² nrm`
  give `E / nrm < thr n`. For a real subspace `V` of the `d × d` complex matrices, a family in
  which every member of `V` is expanded by its Frobenius coefficients, and `X ≠ 0` in `V`:
  the matrix `A_X(a, b) = ⟨[X, e_a], [X, e_b]⟩` of root 1335 sends the coefficients of `X` to
  `0`, has determinant `0` and has an eigenvalue `0`. The potential of root 1335's energy on
  `(ℝ³)³`, the sum of the squares of the three cross products, vanishes at every triple
  `(x, s x, t x)`.
* `MUV9` (`dyadicPoly`, `dyadicPoly_eval_sin_sq`, `X_mul_sum_dyadicPoly_sq_add`, `dyadicKernel`,
  `dyadicKernel_succ`, `dyadicKernel_isSymm`, `mul_sum_dyadicKernel_sq_add`, `dyadicSlice`,
  `dyadicRemainder`, `dyadicRemainder_zero`, `inv_eq_sum_dyadicSlice_add_dyadicRemainder`,
  `dyadicRemainder_eq_dyadicSlice_add_dyadicRemainder`, `dyadicSlice_isSymm`,
  `dotProduct_dyadicSlice_mulVec`, `dyadicSlice_form_bounds`, `dyadicRemainder_form_bounds`,
  `dyadicKernel_apply_eq_zero_of_lt_dist`, `dyadicSlice_apply_eq_zero_of_lt_dist`,
  `dyadicSlice_posSemidef`, `dyadicRemainder_isSymm`, `dyadicRemainder_posSemidef`,
  `dyadic_finite_range_decomposition_of_inverse`,
  `nonTreeHessMat_inv_dyadic_finite_range_decomposition`). THE INVERSE OF A COERCIVE BOUNDED
  FORM OF FINITE RANGE, SCALE BY SCALE. The polynomials `t_0 = 1`, `t_(j+1) = 4 t_j (1 - X t_j)`
  of `ℝ[X]` have `X ∑_{j<N} 4^(-j) t_j² + 4^(-N) t_N = 1` for every `N`; at `X = sin² φ` the
  product `X t_j` is `sin² (2^j φ)`: the recursion is the doubling of an angle. For a real
  square matrix `H`, a number `b` and `T_j = t_j(H / b)`, the slice `C_j = (b 4^j)⁻¹ T_j²` and
  the remainder `R_N = 4^(-N) H⁻¹ T_N` have `H⁻¹ = ∑_{j<N} C_j + R_N` for every invertible `H`
  and every `N`, and `R_N = C_N + R_(N+1)`. For a symmetric `H` every slice is the square of a
  symmetric matrix: its form is `(b 4^j)⁻¹ ∑ (T_j v)_i²`, and it is positive semidefinite at
  every `b ≥ 0`, with no hypothesis on the form of `H`. For a symmetric `H` with
  `0 ≤ vᵀ H v ≤ b ∑ v_i²`, `b > 0`: `vᵀ C_j v ≤ (4^j / b) ∑ v_i²` and
  `(H v)ᵀ C_j (H v) ≤ (b / 4^j) ∑ v_i²`; and with `c ∑ v_i² ≤ vᵀ H v`, `c > 0`: `H` is
  invertible, `R_N` is symmetric and `0 ≤ vᵀ R_N v ≤ (b / (c² 4^N)) ∑ v_i²`. For `H` with
  `H x y = 0` at `d x y > r`, `r ≥ 0`, `d` a real function of two indices with `d x x = 0` and
  the triangle inequality: `T_j` vanishes at `d x y > (2^j - 1) r` and `C_j` at
  `d x y > (2^(j+1) - 2) r`. The bounds of the forms are drawn from the form of `H` with no
  eigenvalue: each polynomial whose matrix is to have a nonnegative form is written as a sum of
  products `q m q`, with `m` one of `1`, `X`, `1 - X` or a polynomial already written so. The
  matrix `nonTreeHessMat Nc a` of root 542 is the matrix of the flat form of the non-tree links
  of the cells, the squared curls of the plaquettes plus `a` times the squared stapled means of
  the coarse links, and root 547 bounds the entries of the inverse of `β • nonTreeHessMat Nc a`.
  At `H = β • nonTreeHessMat Nc a`, with `b = β (3072 + 400 a)`,
  `c = β min (1 / 46208) (a / 32)` and `d` the distance of the cells (root 547), `a, β > 0`:
  all of these statements on every coarse torus, the slice `C_j` vanishing at two indices whose
  cells are farther apart than `2^(j+1) - 2`; no constant holds a size of the torus.
* `MUV10` (`multivariateGaussian_zero_add_eq_conv`, `dyadicSliceGaussian`,
  `dyadicSliceGaussian_eq`, `multivariateGaussian_dyadicRemainder_eq_conv`,
  `multivariateGaussian_inv_eq_dyadicSliceGaussian_conv`, `dyadicFluctuationStep`,
  `integral_multivariateGaussian_dyadicRemainder`). THE GAUSSIAN MEASURE OF THE INVERSE, SCALE
  BY SCALE. For positive semidefinite `S₁`, `S₂` the centred Gaussian measure of the covariance
  `S₁ + S₂` on `EuclideanSpace ℝ I` is the convolution of the centred Gaussian measures of `S₁`
  and of `S₂` (their characteristic functions multiply). For a symmetric `H` with
  `c ∑ v_i² ≤ vᵀ H v ≤ b ∑ v_i²`, `c > 0`: the Gaussian measure of `R_N` is the convolution of
  the Gaussian measure of the slice `C_N` and that of `R_(N+1)`; the Gaussian measure of the
  covariance `H⁻¹` is the convolution of `dyadicSliceGaussian b H N`, the law of the sum of `N`
  independent centred Gaussian fields of the covariances `C_0, …, C_(N-1)`, and of the Gaussian
  measure of `R_N`; and, with `dyadicFluctuationStep b H N F ψ` the integral of `F (ψ + ζ)` over
  the field `ζ` of the slice `C_N` (the step of the scale `2 ^ N` on `F`), the integral of an
  integrable `F` against the Gaussian measure of `R_N` is the integral of its step against the
  Gaussian measure of `R_(N+1)`.
* `MUV11` (`rangeNbhd`, `mem_rangeNbhd`, `mulVec_apply_eq_of_eq_on_rangeNbhd`,
  `integral_mul_mulVec_of_separated`, `localWeights_comp_mulVec`,
  `map_pi_gaussianReal_mulVec_eq_multivariateGaussian`, `dyadicFieldKernel`,
  `dyadicFieldKernel_isSymm`, `dyadicFieldKernel_mul_self`,
  `dyadicFieldKernel_apply_eq_zero_of_lt_dist`, `map_pi_gaussianReal_dyadicFieldKernel_eq`,
  `integral_multivariateGaussian_dyadicSlice_eq`,
  `integral_mul_multivariateGaussian_dyadicSlice_of_separated`,
  `dyadicFluctuationStep_mul_of_separated`,
  `integral_prod_multivariateGaussian_dyadicSlice_eq_setZ`, `localWeights_dyadicFieldKernel`,
  `integral_mul_multivariateGaussian_nonTreeHessMat_dyadicSlice_of_separated`). A FIELD OF
  FINITE RANGE ON INDEPENDENT COORDINATES. One probability measure `ν` on `ℝ` at every index
  and a matrix `B` with `B x y = 0` at `d x y > ρ`: the value of `B ξ` at an index of a set `S`
  is a function of the coordinates of `ξ` within `ρ` of `S` (`rangeNbhd d ρ S`); for a
  symmetric `d` with the triangle inequality, a measurable function of the values of `B ξ` on
  `S` and a measurable function of its values on `T` are independent when every index of `S`
  is farther than `2 ρ` from every index of `T` (root 1423's `integral_mul_of_disjoint`); and,
  for `ρ ≥ 0` and `d x x = 0`, local weights of the field in the sense of root 1423, with the
  supports `supp p`, are local weights of the coordinates with the supports
  `rangeNbhd d ρ (supp p)`. For a symmetric `B` the law of `B ξ` at independent standard
  Gaussian coordinates `ξ` is the centred Gaussian measure of the covariance `B * B`. The
  matrix `B_j = (b 4^j)^(-1/2) T_j` (`dyadicFieldKernel`) is symmetric for a symmetric `H`, has
  the square `C_j` for `b ≥ 0` and vanishes at `d x y > (2^j - 1) r`. So, for a symmetric `H`
  and `b ≥ 0`: the Gaussian measure of the slice `C_j` is the law of `B_j ξ`; the integral of a
  measurable function of the field against it is the integral at `B_j ξ` against the product
  of the standard Gaussian measures; against it, measurable functions of the field on two sets
  farther apart than `2 (2^j - 1) r` are independent (`d` symmetric, with `d x x = 0` and the
  triangle inequality), and the step of that scale is multiplicative on them: at every field
  `ψ`, `dyadicFluctuationStep` of the product of two such functions is the product of their
  two steps; the integral of a product of measurable weights `w p` of the field is the total
  `setZ` of root 1423 at all the indices for the weights `ξ ↦ w p (B_j ξ)`; and local weights
  with the supports `supp p` are local weights of the coordinates with the supports
  `rangeNbhd d ((2^j - 1) r) (supp p)`. At `β • nonTreeHessMat Nc a`, `a, β ≥ 0`: against the
  Gaussian measure of the slice `C_j`, measurable functions of the field on two sets of
  indices whose cells are farther apart than `2 (2^j - 1)` are independent.

## From which hypotheses
`MUV1`, `MUV2`, the first statement of `MUV4`, the statements on the model and the last
statement of `MUV4` take the hypotheses they name and no other. The statements of `MUV3` and
the second statement of `MUV4` take `Section5PolymerTransferStep4D` as a hypothesis; the last
statement of `MUV3` takes `Wall2WeakCouplingCorrelatorControl4D` as well. The statements of
`MUV5` take a finite measure, measurable kernels, one lower bound `c > 0` and the gap
equations of the two ends, and no other hypothesis. Every statement of `MUV6` takes the
hypotheses it names and no other: the statements on one step take `TiltZeroSlopeBound`, or
bounds of the curvature of the tilt, or the hypotheses of the two forms on file; the two
statements on the sandwich take the sandwich, or a positive difference of the two means at
every sharpness; the identity of the slope at tilt `0` of a two-loop step and the bound of
the inverse-square sums along an orbit take no hypothesis on Wilson's weight; the statements
from the route take `TiltZeroSlopeRoute`, or the bounds at tilt `0` along one orbit, or the
bounds at tilt `0` of finitely many rungs with bounds of the slopes at tilt `0` and of the
curvature at the rungs beyond them, and with it the four statements on the fields, the
statement on the tower and the three layer statements where they name them.

Every statement of `MUV7` and of `MUV8` takes the hypotheses it names and no other. The three
statements of `MUV7` that conclude cold boxes at unbounded couplings take the bounds of the
slope and of the curvature, or the bound of the vorticity shift, as hypotheses; the
statements of `MUV7` with a phase boundary take `HotFrom` as a hypothesis; the statements on
the models (the model of root 1366, the critical model, `analyticControl` and the flat-bar
model) are statements on the models and take no hypothesis on Wilson's weight. The statements
of `MUV8` on the threshold are statements on real numbers; the
statement from the criterion of root 1334 takes the hypotheses of that criterion with the
power law of the box gap; the statements on the fenced window take the hypotheses of root
591, with its hypothesis on the sign of the constant in the place each statement names; the
statements on the two shares take the three numbers as given.

Every statement of `MUV9`, of `MUV10` and of `MUV11` takes the hypotheses it names and no
other. The statements of `MUV9` are statements on a real square matrix: the two identities
take an invertible matrix and any number `b`; the square form of a slice takes a symmetric
matrix; the bounds take the bounds of its form; the range takes the range of the matrix in a
function `d` with `d x x = 0` and the triangle inequality. The statements of `MUV10` are
statements on centred Gaussian measures on `EuclideanSpace ℝ I`. The first statements of
`MUV11` are statements on the product of one probability measure on `ℝ` over the indices, and
the others on the product of the standard Gaussian measure. The last statement of `MUV9` and
the last statement of `MUV11` are those statements at `nonTreeHessMat`, with its two bounds of
root 542 and its range of root 547.

## What it does not prove
`Section5PolymerTransferStep4D` is proved at the comparison of no gauge group, here or in any
module of the library. By `MUV4` the step asks more than a comparison that scales has: where
the reading of a box is a function of the side times the two-loop spacing, the box
`(T y, 2 N)` reads as the box `(y, N)` up to the change of the spacing, while the step asks a
reading of at most `68 (A y N)² + C_bd (2 C₂ / y ^ (3 / 2))`, which at a box at the bar is
below `A y N` once `C_bd (2 C₂ / y ^ (3 / 2)) < 3 / 1600`; and along the chain of the step the
reading tends to `0` at a length that tends to a positive number. The library holds two other
statements on a step: the step with summable losses added to the reading
(`coldSequence_of_entry_and_oneSided_matching_of_pos` of root 1260) and the step that keeps a
cold box cold (`UVColdTiltTwoLoopSandwich` of root 1369). This file decides neither of them at
the model. The conclusion of the last statement of `MUV3` is a `ClayStandardYangMills4D`, which
by the last statement of `MUV4` has an element with no hypothesis: it is not a statement on
the Wilson weight of a gauge group.

`MUV5` is a statement on the equation `∫ 1 / (A + lam) dμ = 1` on a finite measure space. It
names no gauge group and no Wilson weight, and it does not decide the sign of the tilt slope
of root 942 at the comparison of any gauge group: in the gap equation the convexity of
`x ↦ 1 / x` fixes the direction of the drop, and no statement of the library fixes a direction
for the tilt between two weights of a gauge group. The size of the drop at a small ratio (the
logarithm of the gap equation in two dimensions and the constant of a kernel) is not in the
kernel.

`TiltZeroSlopeBound` is proved at no coupling of any gauge group and `TiltZeroSlopeRoute` for
no group, here or in any module of the library: no mean of a remainder under Wilson's weight
and no bound of the curvature of a tilt is computed. The statements of `MUV6` from the route
are welds. They say that the premise on the gap of root 1264 holds when, at every rung of one
orbit of the explicit two-loop step, one difference of two means under Wilson's weight plus
half of a bound of a difference of two variances is at most a loss, the losses having partial
sums at most the margin of the entry box. By root 1264's `matchingRoute_iff_cold_orbit` Route
A is a cold orbit of the explicit two-loop step; the route of `MUV6` is a sufficient condition
for it, and no converse is proved. The bound at tilt `0` asks no sign: with a loss `δ > 0` it
allows a positive slope at tilt `0`, which the sandwich of root 942 does not. Whether the
slope at tilt `0` of the Wilson weight of a gauge group is positive at a box at the bar is
not decided here. The bound `C / y_k ^ 2` of the curvature is the form of root 962's bound
`C_curv / b ^ 2`, which root 962 takes FROM a decay of the covariances of the cell terms of
the two remainders that no module proves; and none of the three terms of the slope at tilt
`0` of a two-loop step is computed or bounded at any coupling. With the curvature in that
form from a rung `k₀` on, what the route asks beyond the entry box and the bounds at tilt `0`
of the rungs before `k₀` is that the slopes at tilt `0` along one orbit have bounded partial
sums.

`MUV7` computes no slope, no curvature and no vorticity shift of Wilson's weight at any
coupling of any group. The two bounds of
`unboundedCold_of_log_slope_at_bar_and_logSq_curvature` and the bound of
`unboundedCold_of_envelope_vorticityShift` are proved for no group, here or in any module of
the library, and cold boxes at unbounded couplings are not proved. Nor is their absence
proved here: `HotFrom` is proved in this module for the comparison of no group, so no
statement of this section says that a bound of the slope fails for Wilson's weight. The
statements with `HotFrom` are implications; they say what a phase boundary forces, and they
ask nothing of the group beyond the standing instances. The identity of root 467
writes the slope as one positive multiple of one difference, between the half box and the
full box, of the mean squared forces of the links: the squared vorticity of a link is the
Killing ratio times its squared force at every field (root 467's
`sum_linkForceCurl_sq_eq_killingRatio`). Root 1408 writes the slope as a difference of means
of a paramagnetic energy plus a difference of means of a quartic remainder. No statement of
the library writes the slope as a part of a commutative theory plus a part of the
commutators, and this module defines no such
split; by `defectSlope_and_vorticityShift_have_one_sign`, at a positive coupling the
vorticity shift never has the sign opposite to the sign of the slope. The last cold coupling
is defined in the library for compact connected simple Lie groups: for a commutative group
no last cold coupling and no slope at one is on file, and the statements of the section that
hold for it are `swapDefect4D_le_taylor_of_curvature_forward`,
`swapDefect4D_double_le_bar_of_slope_and_curvature` and
`swapDefect4D_frequently_slope_or_curvature_gt_of_hotFrom`, the last FROM a phase boundary,
under which the sides have greatest cold couplings. The model of root 1366 and the critical
model stand where a comparison
of two groups would: the first has a cold orbit and a slope bounded on the band, the second a
slope at its last cold couplings that grows as the first power of the side and no cold box at
or above `β_c`. Neither is the comparison of a gauge group, and whether the comparison of a
gauge group is a function of the side times a mass is not decided here. `analyticControl` and
the flat-bar model are functions of the coupling and the side, not comparisons of a lattice
gauge theory. `analyticControl` shows that the bound of the slope at the last cold couplings
is not a consequence of the twelve laws of the bundle together with analyticity in the
coupling: it has them, and the bound fails at every large rung. It does not show that the
bound fails for Wilson's weight: the comparison of a gauge group has laws outside the bundle
(laws of expectations and of boxes of several sides, the identities of roots 467 and 1408
among them), and whether one of them excludes a phase boundary is not decided here. The
curvature of `analyticControl` is not computed. The flat-bar model does not have the twelve
laws (it is negative at small couplings); it shows that of the two alternatives of
`frequently_slope_or_curvature_gt_of_hotFrom` the first alone is not forced by a phase
boundary. So, by the laws the step uses (the doubling law and the two derivatives), a bound
of the slope at the last cold couplings, at finitely many sides or at every side, with no
bound of the curvature ahead of them, excludes no phase boundary: the flat-bar model has
those laws and the slope `0` at every last cold coupling. With bounds of the curvature at
finitely many doublings, `lastColdOf_add_sum_gains_lt_of_hotFrom` excludes one up to the last
cold coupling of the base side plus the sum of the gains, and says nothing beyond that
coupling.
That the reciprocals
of the slopes at the last cold couplings have bounded sums is not shown here to exclude cold
boxes at unbounded couplings: FROM their absence, root 701 gives slopes with summable
reciprocals at some couplings of the band and root 673 a slope above every constant at some
coupling of the band of every large rung; the statements of this section add the linear
bounds, at the bar or with the curvature ahead of it, at infinitely many rungs. No converse
is proved.

`MUV8` computes the gap of no box at any coupling of any group; whether the gap of the boxes
of a gauge theory follows a power law, and with which exponent, is not decided here. Its
statements on the threshold are arithmetic.
`heatBath4D_box_gap_lt_threshold_of_single_link_state` takes the state moved by one
projection of the box as a hypothesis: no module instantiates the criterion of root 1334 at
the heat-bath projections of a Wilson weight, so that a function of one link is such a state
is not proved here; and the criterion of root 1334 asks its box hypothesis of states with the
same energy at every site, which a state moved by one projection is not. The three numbers of
the statements on the shares are hypotheses: no statement links the forms of root 1335 (the
energy of a Schrödinger operator on `(ℝ³)³` and a matrix on a Lie algebra) to the form of
the heat-bath dynamics of a box. The eigenvalue `0` of `A_X` is in the direction of `X`; the
bound `13 / 4` of root 1335 stands as it was.

`MUV9`, `MUV10` and `MUV11` hold no integral of Wilson's weight. Their matrix at the lattice is
`β • nonTreeHessMat Nc a`, the matrix of the flat form of the non-tree links whose inverse root
547 bounds entry by entry; the Hessian `curvedQuadHessMat` of the block integral at a
background is not taken apart here. The block integral of Wilson's weight is compared with the
Gaussian integral of that Hessian in roots 1321 and 1389 to 1395, and no statement of this
file joins the slices to that comparison. The weights of `MUV11` at the scale `2 ^ j` are
local weights of the coordinates with supports that hold every index within `(2^j - 1) r` of
a support of the field; the condition of root 1428 for the tails of the connected
coefficients has the number of the coordinates of a support in an exponent, and no bound of
connected coefficients is drawn here.

## What was taken out of the text as found
The text as found (2026-12-16 02:15, 1241 lines) did not compile (`pillars_1215/muv/muv.c1.out`:
`LEAN_RC=1`, seven error lines). Its lower bound of the block integral and its sandwich without
the block integral are not here: root 1395, refined in place at commit 341f583c69, holds both
bounds of the block integral in closed form and the sandwich with the complement ratios in
closed form (`covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound`,
`stepStapledWeight_wilson_log_ratio_sandwich_closedForm`), with `chartComplementCap` in the
place of the constant of root 1394. Three more statements of the text were statements of the
library under a second name and are not here: root 1316's bound of the tail of a set of cells
with one integral renamed, root 1392's cancellation read at four numbers given as sums, and
root 1368's `kill_switch_gaussian_refutes_wall2`; with the last stood a bound of a sequence
with geometric increments that no statement used, and a lift of the sites of the half box that
no statement used.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false

namespace Aperanton.MultiscaleUVRGBlockPolymerEngine4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix Matrix.Norms.Frobenius

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CarrierSmallBallRate4D Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
open Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open Aperanton.BlockIntegralRankMTailAndLinearTransport4D
open Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TwoWallsToClayStandard4D

noncomputable section

/-! ## Section 1 (`MUV1`). The weight of the step and the remainder of the step -/

section MUV1ExplicitBlockIntegral

/-- **`MUV1` (`coarseBoltzmann4D_stapled_eq_exp_mul_stepStapledWeight_and_polymerRem`):**
    Exact normalization identity linking `coarseBoltzmann4D` (with `stapledBlockKer`) to
    `stepStapledWeight` of the deficit Wilson weight, proving that their ratios coincide
    identically and expressing Root 955's shifted `polymerRem` directly in terms of
    `stepStapledWeight`. -/
theorem coarseBoltzmann4D_stapled_eq_exp_mul_stepStapledWeight_and_polymerRem
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β b : ℝ) (V : Link4D Nc → G) :
    let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
    let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
      UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
        F.wilsonPlaq a W_wilson V'
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a) F.wilsonPlaq β V =
      Real.exp (β * (d : ℝ) * (Fintype.card (Plaquette4D Nf) : ℝ)) * W_full V ∧
    (0 < W_full V → 0 < W_full (fun _ ↦ 1) →
      Real.log (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
          F.wilsonPlaq β V /
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
          F.wilsonPlaq β (fun _ ↦ 1)) =
        Real.log (W_full V / W_full (fun _ ↦ 1)) ∧
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a) F.wilsonPlaq β b V -
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a) F.wilsonPlaq β b
          (fun _ ↦ 1) =
        Real.log (W_full V / W_full (fun _ ↦ 1)) + b * S_W) := by
  intro W_wilson W_full S_W
  have hboltz : ∀ U : Link4D Nf → G,
      wilsonBoltzmann4D F.wilsonPlaq β U =
        Real.exp (β * (d : ℝ) * (Fintype.card (Plaquette4D Nf) : ℝ)) * W_wilson U := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D W_wilson
    rw [← Real.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hcb_eq : ∀ V' : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
        F.wilsonPlaq β V' =
      Real.exp (β * (d : ℝ) * (Fintype.card (Plaquette4D Nf) : ℝ)) * W_full V' := by
    intro V'
    unfold coarseBoltzmann4D W_full UVMultiscalePolymerDescent4D.stepStapledWeight
    simp_rw [hboltz]
    have hmul : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a U V' *
          (Real.exp (β * (d : ℝ) * (Fintype.card (Plaquette4D Nf) : ℝ)) * W_wilson U)) =
        fun U : Link4D Nf → G ↦
          Real.exp (β * (d : ℝ) * (Fintype.card (Plaquette4D Nf) : ℝ)) *
            (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a U V' * W_wilson U) :=
      funext fun U ↦ by ring
    rw [hmul, MeasureTheory.integral_const_mul]
  refine ⟨hcb_eq V, fun hWV hW1 ↦ ?_⟩
  have hexp_pos : 0 < Real.exp (β * (d : ℝ) * (Fintype.card (Plaquette4D Nf) : ℝ)) :=
    Real.exp_pos _
  have hrat : coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
        F.wilsonPlaq β V /
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
        F.wilsonPlaq β (fun _ ↦ 1) = W_full V / W_full (fun _ ↦ 1) := by
    rw [hcb_eq V, hcb_eq (fun _ ↦ 1), mul_div_mul_left _ _ hexp_pos.ne']
  refine ⟨by rw [hrat], ?_⟩
  unfold polymerRem decoration
  have hcbV_pos : 0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
      F.wilsonPlaq β V := by rw [hcb_eq V]; exact mul_pos hexp_pos hWV
  have hcb1_pos : 0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
      F.wilsonPlaq β (fun _ ↦ 1) := by rw [hcb_eq (fun _ ↦ 1)]; exact mul_pos hexp_pos hW1
  have hwbV_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq b V := Real.exp_pos _
  have hwb1_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq b (fun _ : Link4D Nc ↦ (1 : G)) := Real.exp_pos _
  rw [Real.log_div hcbV_pos.ne' hwbV_pos.ne', Real.log_div hcb1_pos.ne' hwb1_pos.ne']
  have hlog_cb : Real.log (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
        F.wilsonPlaq β V) -
      Real.log (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a)
        F.wilsonPlaq β (fun _ ↦ 1)) = Real.log (W_full V / W_full (fun _ ↦ 1)) := by
    rw [← Real.log_div hcbV_pos.ne' hcb1_pos.ne', hrat]
  have hlog_wb : Real.log (wilsonBoltzmann4D F.wilsonPlaq b (fun _ : Link4D Nc ↦ (1 : G))) -
      Real.log (wilsonBoltzmann4D F.wilsonPlaq b V) = b * S_W := by
    unfold wilsonBoltzmann4D wilsonAction4D S_W
    rw [Real.log_exp, Real.log_exp]
    have h1 : ∀ p_c : Plaquette4D Nc,
        F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c) = (d : ℝ) := fun p_c ↦ by
      have hp : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp]; exact charPlaq_one_dim F.rep
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, mul_sub]
  linarith

end MUV1ExplicitBlockIntegral

/-! ## Section 2 (`MUV2`). A principal submatrix and a Schur complement -/

section MUV2ExcisionAndBulkCancellation

/-- Principal submatrix of `M` restricted to a small-field index subset `S : Finset I`. -/
def excisedSubmat {I : Type*} [DecidableEq I] (M : Matrix I I ℝ) (S : Finset I) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦ M i.1 j.1

/-- Zero-extension of a vector on `S` to `I`. -/
def zeroExtendVec {I : Type*} [DecidableEq I] (S : Finset I) (v : S → ℝ) : I → ℝ :=
  fun i ↦ if h : i ∈ S then v ⟨i, h⟩ else 0

private lemma posDef_of_symm_coercive_muv {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v : I → ℝ, c * (∑ i, v i ^ 2) ≤ dotProduct v (M.mulVec v)) :
    M.PosDef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun v hv ↦ ?_⟩
  have hne : (v : I → ℝ) ≠ 0 := fun h ↦ hv (Finsupp.ext (congrFun h))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hne
  have hsq : 0 < ∑ i : I, (v i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀))
  have hquad_eq : dotProduct (v : I → ℝ) (M.mulVec (v : I → ℝ)) =
      v.sum fun i xi ↦ v.sum fun j xj ↦ xi * M i j * xj := by
    rw [Finsupp.sum_fintype _ _ (fun i ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun j ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hpos := lt_of_lt_of_le (mul_pos hc hsq) (hco (v : I → ℝ))
  simpa [hquad_eq] using hpos

/-- **`MUV2` (`excised_principal_submat_coercive_and_blockSchur_logDet` — BALABAN EXCISION & SCHUR):**
    1. Restricting `H₀ + Δ` to any small-field subset `S` yields a symmetric strictly positive
       definite matrix `(H₀ + Δ)_{SS} ≥ (1 - η) c₀ I` with `0 < det((H₀ + Δ)_{SS})` under an
       `S × S` relative bound alone—completely immune to arbitrarily negative large-field entries
       outside `S × S`.
    2. For any symmetric block matrix `M = fromBlocks A B Bᵀ D` on `Fin m ⊕ Fin n` with
       `c_D I ≤ D` (`0 < c_D`) and `c_M I ≤ M` (`0 < c_M`), the block Schur complement
       `S_A = A - B D⁻¹ Bᵀ` is symmetric, positive definite, satisfies `S_A ⪯ A`,
       `M.det = S_A.det * D.det`, and `Real.log S_A.det ≤ Real.log A.det`. -/
theorem excised_principal_submat_coercive_and_blockSchur_logDet :
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (H₀ Δ : Matrix I I ℝ) (S : Finset I) {c₀ η : ℝ},
      H₀.IsSymm → Δ.IsSymm → 0 < c₀ → 0 ≤ η → η < 1 →
      (∀ v : I → ℝ, c₀ * (∑ i, v i ^ 2) ≤ dotProduct v (H₀.mulVec v)) →
      (∀ v : S → ℝ, |dotProduct v ((excisedSubmat Δ S).mulVec v)| ≤ η * c₀ * (∑ i, v i ^ 2)) →
      (excisedSubmat (H₀ + Δ) S).IsSymm ∧
      (∀ v : S → ℝ, (1 - η) * c₀ * (∑ i, v i ^ 2) ≤
        dotProduct v ((excisedSubmat (H₀ + Δ) S).mulVec v)) ∧
      0 < (excisedSubmat (H₀ + Δ) S).det) ∧
    (∀ {m n : ℕ}
      (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
      (D : Matrix (Fin n) (Fin n) ℝ) {c_D c_M : ℝ},
      A.IsSymm → D.IsSymm → 0 < c_D → 0 < c_M →
      (∀ w : Fin n → ℝ, c_D * (∑ j, w j ^ 2) ≤ dotProduct w (D.mulVec w)) →
      (∀ u : Fin m ⊕ Fin n → ℝ, c_M * (∑ k, u k ^ 2) ≤
        dotProduct u ((Matrix.fromBlocks A B Bᵀ D).mulVec u)) →
      let S_A : Matrix (Fin m) (Fin m) ℝ := A - B * D⁻¹ * Bᵀ
      S_A.IsSymm ∧ 0 < D.det ∧ 0 < S_A.det ∧ 0 < A.det ∧
      (Matrix.fromBlocks A B Bᵀ D).det = S_A.det * D.det ∧
      (∀ v : Fin m → ℝ, dotProduct v (S_A.mulVec v) ≤ dotProduct v (A.mulVec v)) ∧
      Real.log S_A.det ≤ Real.log A.det) := by
  constructor
  · intro I _ _ H₀ Δ S c₀ η hH₀ hΔ hc₀ hη0 hη1 hco hrel
    have hsymm : (excisedSubmat (H₀ + Δ) S).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, excisedSubmat, Matrix.of_apply, Matrix.add_apply]
      rw [← Matrix.transpose_apply H₀, hH₀.eq, ← Matrix.transpose_apply Δ, hΔ.eq]
    have hquad_H₀ : ∀ v : S → ℝ,
        dotProduct v ((excisedSubmat H₀ S).mulVec v) =
          dotProduct (zeroExtendVec S v) (H₀.mulVec (zeroExtendVec S v)) := by
      intro v
      simp only [dotProduct, Matrix.mulVec, excisedSubmat, Matrix.of_apply, zeroExtendVec]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [i.2, ↓reduceDIte]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    have hnorm_ext : ∀ v : S → ℝ, ∑ i : I, (zeroExtendVec S v i) ^ 2 = ∑ i : S, v i ^ 2 := by
      intro v
      simp only [zeroExtendVec]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    have hco_S : ∀ v : S → ℝ, (1 - η) * c₀ * (∑ i, v i ^ 2) ≤
        dotProduct v ((excisedSubmat (H₀ + Δ) S).mulVec v) := by
      intro v
      have hsplit : dotProduct v ((excisedSubmat (H₀ + Δ) S).mulVec v) =
          dotProduct v ((excisedSubmat H₀ S).mulVec v) +
          dotProduct v ((excisedSubmat Δ S).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, excisedSubmat, Matrix.of_apply, Matrix.add_apply,
          add_mul, Finset.sum_add_distrib, mul_add]
      have h1 : c₀ * (∑ i, v i ^ 2) ≤ dotProduct v ((excisedSubmat H₀ S).mulVec v) := by
        rw [hquad_H₀, ← hnorm_ext]; exact hco (zeroExtendVec S v)
      have h2 := (abs_le.mp (hrel v)).1
      linarith
    have hpd : (excisedSubmat (H₀ + Δ) S).PosDef :=
      posDef_of_symm_coercive_muv hsymm (mul_pos (by linarith) hc₀) hco_S
    exact ⟨hsymm, hco_S, hpd.det_pos⟩
  · intro m n A B D c_D c_M hA hD hcD hcM hcoD hcoM S_A
    have hD_pd : D.PosDef := posDef_of_symm_coercive_muv hD hcD hcoD
    have hD_det_pos : 0 < D.det := hD_pd.det_pos
    have hD_unit : IsUnit D.det := isUnit_iff_ne_zero.mpr hD_det_pos.ne'
    have hD_inv_symm : D⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hD.eq]
    have hSA_symm : S_A.IsSymm := by
      dsimp only [S_A]
      rw [Matrix.IsSymm, Matrix.transpose_sub, hA.eq, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hD_inv_symm.eq, Matrix.mul_assoc]
    have hSA_quad : ∀ v : Fin m → ℝ,
        let w : Fin n → ℝ := -(D⁻¹.mulVec (Bᵀ.mulVec v))
        dotProduct v (S_A.mulVec v) =
          dotProduct (Sum.elim v w) ((Matrix.fromBlocks A B Bᵀ D).mulVec (Sum.elim v w)) := by
      intro v w
      have hDw : D.mulVec w = -(Bᵀ.mulVec v) := by
        dsimp only [w]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hD_unit,
          Matrix.one_mulVec]
      have hM_mul : (Matrix.fromBlocks A B Bᵀ D).mulVec (Sum.elim v w) =
          Sum.elim (A.mulVec v + B.mulVec w) (Bᵀ.mulVec v + D.mulVec w) := by
        ext k
        cases k with
        | inl i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
        | inr j => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
      rw [hM_mul, hDw, add_neg_cancel]
      have hdot_elim : dotProduct (Sum.elim v w) (Sum.elim (A.mulVec v + B.mulVec w) 0) =
          dotProduct v (A.mulVec v + B.mulVec w) := by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
          mul_zero, Finset.sum_const_zero, add_zero]
      rw [hdot_elim]
      have hSA_v : S_A.mulVec v = A.mulVec v + B.mulVec w := by
        dsimp only [S_A, w]
        rw [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          sub_eq_add_neg, Matrix.mul_assoc]
      rw [hSA_v]
    have hSA_co : ∀ v : Fin m → ℝ, c_M * (∑ i, v i ^ 2) ≤ dotProduct v (S_A.mulVec v) := by
      intro v
      let w : Fin n → ℝ := -(D⁻¹.mulVec (Bᵀ.mulVec v))
      have h1 := hcoM (Sum.elim v w)
      rw [← hSA_quad v] at h1
      have hsum : ∑ k : Fin m ⊕ Fin n, (Sum.elim v w k) ^ 2 =
          (∑ i : Fin m, v i ^ 2) + ∑ j : Fin n, w j ^ 2 := by
        rw [Fintype.sum_sum_type]; rfl
      rw [hsum] at h1
      have hw_nn : 0 ≤ ∑ j : Fin n, w j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hSA_pd : S_A.PosDef := posDef_of_symm_coercive_muv hSA_symm hcM hSA_co
    have hSA_le_A : ∀ v : Fin m → ℝ, dotProduct v (S_A.mulVec v) ≤ dotProduct v (A.mulVec v) := by
      intro v
      have hsub : dotProduct v (A.mulVec v) - dotProduct v (S_A.mulVec v) =
          dotProduct (Bᵀ.mulVec v) (D⁻¹.mulVec (Bᵀ.mulVec v)) := by
        dsimp only [S_A]
        rw [Matrix.sub_mulVec, dotProduct_sub, sub_sub_cancel, Matrix.mul_assoc B D⁻¹ Bᵀ,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hvm : Matrix.vecMul v B = Bᵀ.mulVec v := by
          ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [hvm]
      have hnn : 0 ≤ dotProduct (Bᵀ.mulVec v) (D⁻¹.mulVec (Bᵀ.mulVec v)) := by
        let u : Fin n → ℝ := D⁻¹.mulVec (Bᵀ.mulVec v)
        have hDu : D.mulVec u = Bᵀ.mulVec v := by
          dsimp only [u]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hD_unit, Matrix.one_mulVec]
        have heq : dotProduct (Bᵀ.mulVec v) u = dotProduct u (D.mulVec u) := by
          rw [← hDu, dotProduct_comm]
        rw [heq]
        exact le_trans (mul_nonneg hcD.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoD u)
      linarith
    have hA_co : ∀ v : Fin m → ℝ, c_M * (∑ i, v i ^ 2) ≤ dotProduct v (A.mulVec v) :=
      fun v ↦ (hSA_co v).trans (hSA_le_A v)
    have hA_pd : A.PosDef := posDef_of_symm_coercive_muv hA hcM hA_co
    have hdet_eq : (Matrix.fromBlocks A B Bᵀ D).det = S_A.det * D.det := by
      have : Invertible D := Matrix.invertibleOfIsUnitDet D hD_unit
      rw [Matrix.det_fromBlocks₂₂ A B Bᵀ D, Matrix.invOf_eq_nonsing_inv, mul_comm]
    have hlog_le : Real.log S_A.det ≤ Real.log A.det := by
      have hA_ge_SA : ∀ v : Fin m → ℝ,
          1 * dotProduct v (S_A.mulVec v) ≤ dotProduct v (A.mulVec v) := fun v ↦ by
        rw [one_mul]; exact hSA_le_A v
      obtain ⟨Λ, _, hA_le_Λ⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧
          ∀ v : Fin m → ℝ, dotProduct v (A.mulVec v) ≤ Λ * dotProduct v (S_A.mulVec v) := by
        let K_A : ℝ := ∑ i : Fin m, ∑ j : Fin m, |A i j|
        have hKA_nn : 0 ≤ K_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        refine ⟨max 1 (K_A / c_M), le_max_left _ _, fun v ↦ ?_⟩
        have hA_bd : dotProduct v (A.mulVec v) ≤ K_A * (∑ i : Fin m, v i ^ 2) := by
          have h1 : dotProduct v (A.mulVec v) = ∑ i : Fin m, ∑ j : Fin m, A i j * (v i * v j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1]
          have h2 : ∑ i : Fin m, ∑ j : Fin m, A i j * (v i * v j) ≤
              ∑ i : Fin m, ∑ j : Fin m, |A i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hle : A i j * (v i * v j) ≤ |A i j| * |v i * v j| := by
              rw [← abs_mul]; exact le_abs_self _
            have ham : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
              rw [abs_mul]; nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
            exact hle.trans (mul_le_mul_of_nonneg_left ham (abs_nonneg _))
          have h3 : ∑ i : Fin m, ∑ j : Fin m, |A i j| * ((v i ^ 2 + v j ^ 2) / 2) ≤
              K_A * (∑ k : Fin m, v k ^ 2) := by
            have hsingle : ∀ i j : Fin m, (v i ^ 2 + v j ^ 2) / 2 ≤ ∑ k : Fin m, v k ^ 2 := fun i j ↦ by
              have hi := Finset.single_le_sum (f := fun k : Fin m ↦ v k ^ 2)
                (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
              have hj := Finset.single_le_sum (f := fun k : Fin m ↦ v k ^ 2)
                (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
              linarith
            calc ∑ i : Fin m, ∑ j : Fin m, |A i j| * ((v i ^ 2 + v j ^ 2) / 2)
                ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * (∑ k : Fin m, v k ^ 2) :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (hsingle i j) (abs_nonneg _)
              _ = K_A * (∑ k : Fin m, v k ^ 2) := by
                  dsimp only [K_A]; simp_rw [← Finset.sum_mul]
          exact h2.trans h3
        have hS_nn : 0 ≤ dotProduct v (S_A.mulVec v) :=
          (mul_nonneg hcM.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hSA_co v)
        have hstep : K_A * (∑ i : Fin m, v i ^ 2) ≤ (K_A / c_M) * dotProduct v (S_A.mulVec v) := by
          have hm := mul_le_mul_of_nonneg_left (hSA_co v) (div_nonneg hKA_nn hcM.le)
          have heq : K_A / c_M * (c_M * ∑ i : Fin m, v i ^ 2) = K_A * ∑ i : Fin m, v i ^ 2 := by
            field_simp [hcM.ne']
          linarith
        exact (hA_bd.trans hstep).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn)
      have hsand := posDef_logDet_and_trace_bounds_of_form_sandwich S_A A hSA_symm hA hcM hcM
        hSA_co hA_co zero_lt_one hA_ge_SA hA_le_Λ
      have hlo_log := hsand.1
      simp only [Real.log_one, mul_zero] at hlo_log
      linarith
    exact ⟨hSA_symm, hD_det_pos, hSA_pd.det_pos, hA_pd.det_pos, hdet_eq, hSA_le_A, hlog_le⟩

end MUV2ExcisionAndBulkCancellation

/-! ## Section 3 (`MUV3`). From the transfer step of root 1368 (a hypothesis) and one cold box -/

section MUV3MultiscaleRGEngine

/-- `MultiscaleUVRGStep4D A c₁`: a threshold `β_uv`, constants `C_β`, `C_bd`, `C₂`, `κ_KP`, a
    rate `0 ≤ q < 1`, constants `C_u`, `C_6 ≥ 0`, and the transfer step
    `Section5PolymerTransferStep4D A c₁ β_uv C_β C₂ C_bd κ_KP` of root 1368 AS A FIELD: the
    structure holds the step as a hypothesis and proves it for no `A`. -/
structure MultiscaleUVRGStep4D (A : ℝ → ℕ → ℝ) (c₁ : ℝ) where
  β_uv : ℝ
  C_β : ℝ
  C_bd : ℝ
  C₂ : ℝ
  κ_KP : ℝ
  q : ℝ
  C_u : ℝ
  C_6 : ℝ
  hβ_uv : 0 < β_uv
  hCβ : 0 ≤ C_β
  hCbd : 0 ≤ C_bd
  hC₂ : 0 ≤ C₂
  hκ : 0 < κ_KP
  hq0 : 0 ≤ q
  hq1 : q < 1
  hCu : 0 ≤ C_u
  hC6 : 0 ≤ C_6
  hstep_sec5 : Section5PolymerTransferStep4D A c₁ β_uv C_β C₂ C_bd κ_KP

/-- Inductive geometric-plus-forcing contraction bound for a non-negative sequence
    `u (k + 1) ≤ q * u k + ε_max` (`0 ≤ q < 1`). -/
lemma geom_contraction_uniform_bound {u : ℕ → ℝ} {q ε_max : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 ≤ ε_max)
    (hstep : ∀ k : ℕ, u (k + 1) ≤ q * u k + ε_max) :
    ∀ k : ℕ, u k ≤ q ^ k * u 0 + ε_max / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have : 0 ≤ ε_max / (1 - q) := div_nonneg hε h1mq.le
    linarith
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_left ih hq0
    have heq : q * (q ^ k * u 0 + ε_max / (1 - q)) + ε_max =
        q ^ (k + 1) * u 0 + ε_max / (1 - q) := by
      rw [pow_succ]; field_simp [h1mq.ne']; ring
    linarith [hstep k]

/-- If `u k ≥ 0`, `u (k + 1) ≤ q * u k + ε k` with `0 ≤ q < 1`, and `ε k → 0`, then `u k → 0`. -/
lemma geom_contraction_tendsto_zero {u ε : ℕ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hu_nn : ∀ k, 0 ≤ u k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hstep : ∀ k : ℕ, u (k + 1) ≤ q * u k + ε k)
    (hε_zero : Tendsto ε atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  have h1mq : 0 < 1 - q := by linarith
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη1 : 0 < η * (1 - q) / 2 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_zero (η * (1 - q) / 2) hη1
  have hshift : ∀ k : ℕ, u (N₁ + k) ≤ q ^ k * u N₁ + η / 2 := by
    intro k
    have hstep' : ∀ j : ℕ, u (N₁ + (j + 1)) ≤ q * u (N₁ + j) + η * (1 - q) / 2 := fun j ↦ by
      have h1 := hN₁ (N₁ + j) (Nat.le_add_right N₁ j)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn _)] at h1
      have h2 := hstep (N₁ + j)
      rw [Nat.add_assoc] at h2
      linarith
    have hb := geom_contraction_uniform_bound (u := fun j ↦ u (N₁ + j)) hq0 hq1 hη1.le hstep' k
    have hdiv : η * (1 - q) / 2 / (1 - q) = η / 2 := by field_simp [h1mq.ne']
    rwa [hdiv] at hb
  have hq_zero : Tendsto (fun k : ℕ ↦ q ^ k * u N₁) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (u N₁)
  obtain ⟨N₂, hN₂⟩ := (hq_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))).exists
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₁ N₂) hn)
  have hk : N₂ ≤ k := by omega
  have hpow_le : q ^ k * u N₁ ≤ q ^ N₂ * u N₁ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1.le hk) (hu_nn N₁)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn _)]
  linarith [hshift k]

/-- **`MUV3a` (`multiscale_uv_rg_inductive_contraction`):**
    FROM a `MultiscaleUVRGStep4D` (the transfer step of root 1368, a hypothesis) and one cold box
    `(y₀, M)` above the threshold of root 1368:
    1. Existence of a diverging `SummableTwoLoopColdChain A c₁` with strictly positive finite
       continuum physical length `ℓ_* > 0`;
    2. For ANY irrelevant polymer Banach norm sequence `u k ≥ 0` obeying
       `u (k + 1) ≤ q * u k + C_u / (ch.y k)²`, both uniform boundedness and `u k → 0`;
    3. For ANY dimension-6 anisotropy sequence `w₆ k ≥ 0` obeying
       `w₆ (k + 1) ≤ (1 / 4) * w₆ k + C_6 / (ch.y k)²`, both uniform boundedness and `w₆ k → 0`. -/
theorem multiscale_uv_rg_inductive_contraction
    {A : ℝ → ℕ → ℝ} {c₁ y₀ : ℝ} {M : ℕ}
    (hc₁ : 0 < c₁) (eng : MultiscaleUVRGStep4D A c₁)
    (hM1 : 1 ≤ M) (hcold₀ : A y₀ M ≤ 1 / 80)
    (hy₀_ge : max (max (max eng.β_uv c₁) (max 1 (c₁ * Real.log 2 / 2)))
      (max (Real.sqrt (2 * eng.C_β / (c₁ * Real.log 2)) + 1)
        (max (2 * eng.C₂ / eng.κ_KP + 1) (3200 * eng.C_bd * eng.C₂ / 3 + 1))) ≤ y₀) :
    ∃ (ch : SummableTwoLoopColdChain A c₁) (ℓ_star : ℝ),
      0 < ℓ_star ∧
      Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m))
        atTop (nhds ℓ_star) ∧
      (∀ u : ℕ → ℝ, (∀ k, 0 ≤ u k) → (∀ k, u (k + 1) ≤ eng.q * u k + eng.C_u / (ch.y k) ^ 2) →
        (∀ k, u k ≤ eng.q ^ k * u 0 + (eng.C_u / c₁ ^ 2) / (1 - eng.q)) ∧
        Tendsto u atTop (nhds 0)) ∧
      (∀ w₆ : ℕ → ℝ, (∀ k, 0 ≤ w₆ k) →
        (∀ k, w₆ (k + 1) ≤ (1 / 4 : ℝ) * w₆ k + eng.C_6 / (ch.y k) ^ 2) →
        (∀ k, w₆ k ≤ (1 / 4 : ℝ) ^ k * w₆ 0 + (4 / 3 : ℝ) * (eng.C_6 / c₁ ^ 2)) ∧
        Tendsto w₆ atTop (nhds 0)) := by
  have hch_ne : Nonempty (SummableTwoLoopColdChain A c₁) :=
    coldChain_of_section5_anchor hc₁ eng.hstep_sec5 hM1 hcold₀ hy₀_ge
  have hW1 : Wall1WeakCouplingColdRoute4D A c₁ :=
    Wall1WeakCouplingColdRoute4D.from_summable_cold_chain hch_ne
  obtain ⟨ch, ℓ_star, hℓ_pos, hlen, _⟩ := wall1_gives_coldChain_and_physical_length hc₁ hW1
  have hinv_sq_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (ch.y k) ^ 2) atTop (nhds 0) := by
    have hsq_top : Tendsto (fun k : ℕ ↦ (ch.y k) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ch.hy_top
    exact tendsto_const_nhds.div_atTop hsq_top
  refine ⟨ch, ℓ_star, hℓ_pos, hlen, ?_, ?_⟩
  · intro u hu_nn hu_step
    have hbound : ∀ k : ℕ, u (k + 1) ≤ eng.q * u k + eng.C_u / c₁ ^ 2 := fun k ↦ by
      have hdiv : eng.C_u / (ch.y k) ^ 2 ≤ eng.C_u / c₁ ^ 2 :=
        div_le_div_of_nonneg_left eng.hCu (sq_pos_of_pos hc₁)
          (pow_le_pow_left₀ hc₁.le (ch.hy_ge k) 2)
      linarith [hu_step k]
    have hε_zero : Tendsto (fun k : ℕ ↦ eng.C_u / (ch.y k) ^ 2) atTop (nhds 0) := by
      have h := hinv_sq_zero.const_mul eng.C_u
      simp only [mul_zero] at h
      exact h.congr fun k ↦ by ring
    exact ⟨geom_contraction_uniform_bound eng.hq0 eng.hq1 (div_nonneg eng.hCu (sq_nonneg c₁))
        hbound,
      geom_contraction_tendsto_zero eng.hq0 eng.hq1 hu_nn
        (fun k ↦ div_nonneg eng.hCu (sq_nonneg _)) hu_step hε_zero⟩
  · intro w₆ hw_nn hw_step
    have hbound : ∀ k : ℕ, w₆ (k + 1) ≤ (1 / 4 : ℝ) * w₆ k + eng.C_6 / c₁ ^ 2 := fun k ↦ by
      have hdiv : eng.C_6 / (ch.y k) ^ 2 ≤ eng.C_6 / c₁ ^ 2 :=
        div_le_div_of_nonneg_left eng.hC6 (sq_pos_of_pos hc₁)
          (pow_le_pow_left₀ hc₁.le (ch.hy_ge k) 2)
      linarith [hw_step k]
    have hε_zero : Tendsto (fun k : ℕ ↦ eng.C_6 / (ch.y k) ^ 2) atTop (nhds 0) := by
      have h := hinv_sq_zero.const_mul eng.C_6
      simp only [mul_zero] at h
      exact h.congr fun k ↦ by ring
    refine ⟨fun k ↦ ?_, geom_contraction_tendsto_zero (by norm_num) (by norm_num) hw_nn
        (fun k ↦ div_nonneg eng.hC6 (sq_nonneg _)) hw_step hε_zero⟩
    have hb := geom_contraction_uniform_bound (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) (div_nonneg eng.hC6 (sq_nonneg c₁)) hbound k
    have heq : eng.C_6 / c₁ ^ 2 / (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ) * (eng.C_6 / c₁ ^ 2) := by ring
    rwa [heq] at hb

/-- **`MUV3b` (`multiscale_uv_rg_and_cold_anchor_imply_clay_standard_4D`):**
    FROM a `MultiscaleUVRGStep4D` (the transfer step, a hypothesis), one cold box `(y₀, M)` above
    the threshold and a `Wall2WeakCouplingCorrelatorControl4D A c₁` (a hypothesis): the
    conclusion of root 1368's `two_walls_imply_clay_standard_yang_mills_4D`, a
    `ClayStandardYangMills4D c₁ ℓ_*` with `Δ = log (20 / 17) / ℓ_*`. That structure names no
    gauge group and has an element with no hypothesis (`clayStandard_of_root1368_nonempty`
    below). -/
theorem multiscale_uv_rg_and_cold_anchor_imply_clay_standard_4D
    {A : ℝ → ℕ → ℝ} {c₁ y₀ : ℝ} {M : ℕ}
    (hc₁ : 0 < c₁) (eng : MultiscaleUVRGStep4D A c₁)
    (hM1 : 1 ≤ M) (hcold₀ : A y₀ M ≤ 1 / 80)
    (hy₀_ge : max (max (max eng.β_uv c₁) (max 1 (c₁ * Real.log 2 / 2)))
      (max (Real.sqrt (2 * eng.C_β / (c₁ * Real.log 2)) + 1)
        (max (2 * eng.C₂ / eng.κ_KP + 1) (3200 * eng.C_bd * eng.C₂ / 3 + 1))) ≤ y₀)
    (hW2 : Wall2WeakCouplingCorrelatorControl4D A c₁) :
    ∃ (ℓ_star : ℝ) (𝒯 : ClayStandardYangMills4D c₁ ℓ_star) (_ch : SummableTwoLoopColdChain A c₁),
      0 < ℓ_star ∧ 0 < 𝒯.Δ ∧ 𝒯.Δ = Real.log (20 / 17) / ℓ_star := by
  have hW1 : Wall1WeakCouplingColdRoute4D A c₁ :=
    Wall1WeakCouplingColdRoute4D.from_summable_cold_chain
      (coldChain_of_section5_anchor hc₁ eng.hstep_sec5 hM1 hcold₀ hy₀_ge)
  obtain ⟨ℓ_star, 𝒯, ch, hℓ, hΔ, hΔeq, _⟩ :=
    two_walls_imply_clay_standard_yang_mills_4D hc₁ hW1 hW2
  exact ⟨ℓ_star, 𝒯, ch, hℓ, hΔ, hΔeq⟩

end MUV3MultiscaleRGEngine

/-! ## Section 4 (`MUV4`). The chain of the transfer step, and a model for which the step fails -/

section MUV4TransferStepChainAndModel

/-- **`MUV4a` (`length_tendsto_of_invSq_steps`).** For `c₁ > 0` and `C ≥ 0`: couplings `y m` that
    tend to infinity with `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ C / (y m)²` at every `m` have
    `2 ^ m * twoLoopSpacing c₁ (y m)` convergent to a positive number. From the rung at which
    the couplings pass `max c₁ (max (c₁ log 2 / 2) (√(2 C / (c₁ log 2)) + 1))` they rise by at
    least `c₁ log 2 / 2` at each step, so the bounds of the steps are summable, and root 1369's
    `chain_length_tendsto` applies to the tail. -/
theorem length_tendsto_of_invSq_steps {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC : 0 ≤ C) {y : ℕ → ℝ}
    (hstep : ∀ m : ℕ, |y (m + 1) -
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopStep c₁ (y m)| ≤ C / y m ^ 2)
    (hy_top : Tendsto y atTop atTop) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m *
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ (y m)) atTop (nhds L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have ha2 : 0 < c₁ * Real.log 2 / 2 := by linarith
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  obtain ⟨Y, hYge⟩ : ∃ Y : ℝ, max (max (0 : ℝ) c₁) (max (c₁ * Real.log 2 / 2)
      (Real.sqrt (2 * C / (c₁ * Real.log 2)) + 1)) ≤ Y := ⟨_, le_rfl⟩
  obtain ⟨_, hY_c₁, hY_a2, hY_rem⟩ :=
    Aperanton.FinishLineUnificationAndReduction4D.anchor_bounds hc₁ hYge
  have hY_pos : 0 < Y := lt_of_lt_of_le hc₁ hY_c₁
  obtain ⟨m₀, hm₀⟩ := (hy_top.eventually_ge_atTop Y).exists
  have hgrow : ∀ k : ℕ, Y + (k : ℝ) * (c₁ * Real.log 2 / 2) ≤ y (m₀ + k) := by
    intro k
    induction k with
    | zero => simpa using hm₀
    | succ k ih =>
      have hk_nn : 0 ≤ (k : ℝ) * (c₁ * Real.log 2 / 2) :=
        mul_nonneg (Nat.cast_nonneg k) ha2.le
      have hyY : Y ≤ y (m₀ + k) := by linarith
      have hy_pos : 0 < y (m₀ + k) := lt_of_lt_of_le hY_pos hyY
      have hrem : C / y (m₀ + k) ^ 2 ≤ c₁ * Real.log 2 / 2 :=
        (div_le_div_of_nonneg_left hC (pow_pos hY_pos 2)
          (pow_le_pow_left₀ hY_pos.le hyY 2)).trans hY_rem
      have h1 := (abs_le.mp (hstep (m₀ + k))).1
      have hT : Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopStep c₁ (y (m₀ + k)) =
          y (m₀ + k) + c₁ * Real.log 2 +
            (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y (m₀ + k) := rfl
      have hb_pos : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y (m₀ + k) :=
        div_pos hb hy_pos
      rw [hT] at h1
      have hidx : y (m₀ + (k + 1)) = y (m₀ + k + 1) := rfl
      rw [hidx]
      push_cast
      linarith
  have hy_ge : ∀ k : ℕ, c₁ ≤ y (m₀ + k) := fun k ↦ by
    have h1 := hgrow k
    have h2 : 0 ≤ (k : ℝ) * (c₁ * Real.log 2 / 2) := mul_nonneg (Nat.cast_nonneg k) ha2.le
    linarith
  have hsum : Summable (fun k : ℕ ↦ C / y (m₀ + k) ^ 2) :=
    Aperanton.FinishLineUnificationAndReduction4D.summable_div_sq_of_linear hC ha2 hY_a2 hgrow
  obtain ⟨L₀, hL₀_pos, hL₀⟩ :=
    Aperanton.FinishLineUnificationAndReduction4D.chain_length_tendsto hc₁
      (y := fun k ↦ y (m₀ + k)) (err := fun k ↦ C / y (m₀ + k) ^ 2)
      (fun k ↦ div_nonneg hC (sq_nonneg _)) hsum hy_ge (fun k ↦ hstep (m₀ + k))
  refine ⟨(2 : ℝ) ^ m₀ * L₀, mul_pos (pow_pos two_pos m₀) hL₀_pos, ?_⟩
  refine (tendsto_add_atTop_iff_nat m₀).mp ?_
  refine (hL₀.const_mul ((2 : ℝ) ^ m₀)).congr fun k ↦ ?_
  rw [Nat.add_comm k m₀, pow_add, mul_assoc]

/-- **`MUV4b` (`section5_chain_reading_tendsto_zero_at_finite_length`). THE CHAIN OF THE TRANSFER
    STEP: THE READING TENDS TO ZERO AT A LENGTH THAT TENDS TO A POSITIVE NUMBER.** FROM a
    `Section5PolymerTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP` and one cold box `(y₀, M)`,
    `M ≥ 1`, above the threshold of root 1368: there are a base side `M' ≥ 1`, couplings `y m`
    and a number `L > 0` with every box `(y m, 2 ^ m M')` cold, every step within
    `C_β / (y m)²` of the two-loop step, `y m → ∞`, the side times the two-loop spacing
    `(2 ^ m M') * twoLoopSpacing c₁ (y m) → L`, and the reading `A (y m) (2 ^ m M') → 0`. -/
theorem section5_chain_reading_tendsto_zero_at_finite_length
    {A : ℝ → ℕ → ℝ} {c₁ β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ} {M : ℕ} (hc₁ : 0 < c₁)
    (hsec5 : Section5PolymerTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
    (hM1 : 1 ≤ M) (hcold₀ : A y₀ M ≤ 1 / 80)
    (hy₀_ge : max (max (max β_uv₀ c₁) (max 1 (c₁ * Real.log 2 / 2)))
      (max (Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1)
        (max (2 * C₂ / κ_KP + 1) (3200 * C_bd * C₂ / 3 + 1))) ≤ y₀) :
    ∃ (M' : ℕ) (y : ℕ → ℝ) (L : ℝ), 1 ≤ M' ∧ 0 < L ∧
      (∀ m, A (y m) (2 ^ m * M') ≤ 1 / 80) ∧
      (∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ C_β / y m ^ 2) ∧
      Tendsto y atTop atTop ∧
      Tendsto (fun m : ℕ ↦ ((2 ^ m * M' : ℕ) : ℝ) * twoLoopSpacing c₁ (y m)) atTop (nhds L) ∧
      Tendsto (fun m : ℕ ↦ A (y m) (2 ^ m * M')) atTop (nhds 0) := by
  obtain ⟨ch⟩ := coldChain_of_section5_anchor hc₁ hsec5 hM1 hcold₀ hy₀_ge
  have hunb : ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ N : ℕ, 1 ≤ N ∧ A y N ≤ 1 / 80 := by
    intro B
    obtain ⟨m, hm⟩ := (ch.hy_top.eventually_ge_atTop B).exists
    exact ⟨ch.y m, hm, 2 ^ m * ch.M, Nat.mul_pos (pow_pos two_pos m) ch.hM, ch.hcold m⟩
  have hUV : Aperanton.FinalCurrentStateToClayStandard4D.BalabanUVTransferStep4D A c₁ β_uv₀
      C_β C₂ C_bd κ_KP :=
    { hc₁ := hc₁, hβ₀ := hsec5.hβ₀, hCβ := hsec5.hCβ, hC₂ := hsec5.hC₂, hCbd := hsec5.hCbd,
      hκ := hsec5.hκ, hA_nn := hsec5.hA_nn,
      hstep := fun N y hN hy hc ↦ hsec5.hstep N y hN hy hc }
  obtain ⟨M', y, hM', hcold, hstep, _, hy_top, hzero⟩ :=
    Aperanton.AssemblyLimitDataOnTheComplexNumbers4D.transfer_chain_tends_to_zero hUV hunb
  obtain ⟨L, hL_pos, hL⟩ := length_tendsto_of_invSq_steps hc₁ hsec5.hCβ
    (y := y) (fun m ↦ hstep m) hy_top
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  refine ⟨M', y, (M' : ℝ) * L, hM', mul_pos hM'_pos hL_pos, hcold, fun m ↦ hstep m, hy_top,
    ?_, hzero⟩
  refine (hL.const_mul (M' : ℝ)).congr fun m ↦ ?_
  have hsp : twoLoopSpacing c₁ (y m) =
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ (y m) := rfl
  rw [hsp]
  push_cast
  ring

/-- **The control (`section5_step_at_the_zero_function`).** At the function `A = 0` the
    transfer step holds for every `c₁`, with the threshold `1`, the three constants `0` and the
    radius `1`: the statement on the model below is a statement on the model, not on a step that
    nothing satisfies. -/
theorem section5_step_at_the_zero_function (c₁ : ℝ) :
    Section5PolymerTransferStep4D (fun _ _ ↦ (0 : ℝ)) c₁ 1 0 0 0 1 where
  hβ₀ := one_pos
  hCβ := le_rfl
  hC₂ := le_rfl
  hCbd := le_rfl
  hκ := one_pos
  hA_nn := fun _ _ ↦ le_rfl
  hstep := fun _ y _ _ _ ↦ ⟨twoLoopStep c₁ y, by simp, by simp⟩

/-- **`MUV4c` (`asympFreeModel_refutes_section5_step`). THE MODEL OF ROOT 1366 REFUTES THE
    TRANSFER STEP.** For `c₁ > 0` and every choice of the constants: the model
    `asympFreeModelDefect c₁ β N = (1 / 80) * exp (1 - N * twoLoopSpacing c₁ β)`, a function of
    the side times the two-loop spacing, has no `Section5PolymerTransferStep4D`. The model has
    cold boxes at unbounded couplings (its cold orbit, root 1366), so the step would give a
    chain along which the reading tends to `0` (`transfer_chain_tends_to_zero`); along that
    chain the side times the spacing tends to a finite number (`MUV4a`), so the reading stays
    at or above `(1 / 80) exp (1 - M (L + 1))`. -/
theorem asympFreeModel_refutes_section5_step {c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ} (hc₁ : 0 < c₁) :
    ¬ Section5PolymerTransferStep4D
      (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁)
      c₁ β_uv₀ C_β C₂ C_bd κ_KP := by
  intro hsec5
  obtain ⟨M₁, hM₁, hcoldorb⟩ :=
    Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.existsColdOrbit_asymptotically_free_model
      hc₁ (x := 1) one_pos
  have hunb := Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.unboundedCold_of_coldAlongTheOrbit
    hc₁ one_pos hM₁ hcoldorb
  have hUV : Aperanton.FinalCurrentStateToClayStandard4D.BalabanUVTransferStep4D
      (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁) c₁ β_uv₀
      C_β C₂ C_bd κ_KP :=
    { hc₁ := hc₁, hβ₀ := hsec5.hβ₀, hCβ := hsec5.hCβ, hC₂ := hsec5.hC₂, hCbd := hsec5.hCbd,
      hκ := hsec5.hκ, hA_nn := hsec5.hA_nn,
      hstep := fun N y hN hy hc ↦ hsec5.hstep N y hN hy hc }
  obtain ⟨M, y, _, _, hstep, _, hy_top, hzero⟩ :=
    Aperanton.AssemblyLimitDataOnTheComplexNumbers4D.transfer_chain_tends_to_zero hUV hunb
  obtain ⟨L, _, hL⟩ := length_tendsto_of_invSq_steps hc₁ hsec5.hCβ
    (y := y) (fun m ↦ hstep m) hy_top
  have hε : (0 : ℝ) < (1 / 80 : ℝ) * Real.exp (1 - (M : ℝ) * (L + 1)) := by positivity
  have hev1 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ m *
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ (y m) < L + 1 :=
    hL.eventually (gt_mem_nhds (lt_add_one L))
  have hev2 : ∀ᶠ m : ℕ in atTop,
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ (y m) (2 ^ m * M) <
        (1 / 80 : ℝ) * Real.exp (1 - (M : ℝ) * (L + 1)) :=
    hzero.eventually (gt_mem_nhds hε)
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  have hcast : ((2 ^ m * M : ℕ) : ℝ) *
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ (y m) =
      (M : ℝ) * ((2 : ℝ) ^ m *
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ (y m)) := by
    push_cast
    ring
  have hle : (M : ℝ) * ((2 : ℝ) ^ m *
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ (y m)) ≤
      (M : ℝ) * (L + 1) := mul_le_mul_of_nonneg_left hm1.le (Nat.cast_nonneg M)
  have hge : (1 / 80 : ℝ) * Real.exp (1 - (M : ℝ) * (L + 1)) ≤
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ (y m)
        (2 ^ m * M) := by
    unfold Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  linarith

/-- **`MUV4d` (`asympFreeModel_wall1_holds_and_section5_fails`).** For `c₁ > 0` the model of
    root 1366 satisfies the first hypothesis of root 1368 (a cold orbit from the seed `1`), and
    it has no `Section5PolymerTransferStep4D` at any choice of the constants: the transfer step
    does not follow from the first hypothesis. -/
theorem asympFreeModel_wall1_holds_and_section5_fails {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Wall1WeakCouplingColdRoute4D
        (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁) c₁ ∧
      ∀ β_uv₀ C_β C₂ C_bd κ_KP : ℝ, ¬ Section5PolymerTransferStep4D
        (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁)
        c₁ β_uv₀ C_β C₂ C_bd κ_KP := by
  obtain ⟨M₁, hM₁, hcoldorb⟩ :=
    Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.existsColdOrbit_asymptotically_free_model
      hc₁ (x := 1) one_pos
  exact ⟨.from_cold_orbit M₁ 1 hM₁ one_pos (fun j ↦ hcoldorb j),
    fun _ _ _ _ _ ↦ asympFreeModel_refutes_section5_step hc₁⟩

/-- **`MUV4e` (`asympFreeModel_admits_no_multiscaleUVRGStep`).** For `c₁ > 0` the model of root
    1366 has no `MultiscaleUVRGStep4D`: the structure holds the transfer step as a field. -/
theorem asympFreeModel_admits_no_multiscaleUVRGStep {c₁ : ℝ} (hc₁ : 0 < c₁) :
    IsEmpty (MultiscaleUVRGStep4D
      (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁) c₁) :=
  ⟨fun eng ↦ asympFreeModel_refutes_section5_step hc₁ eng.hstep_sec5⟩

/-- **`MUV4f` (`clayStandard_of_root1368_nonempty`).** For `c₁ > 0` and `ℓ > 0` the structure
    `ClayStandardYangMills4D c₁ ℓ` of root 1368 has an element, with no hypothesis: the element
    of the structure of root 1364 on the complex numbers (`clayStandard_nonempty`), field by
    field. The structure names no gauge group and no Wilson weight. -/
theorem clayStandard_of_root1368_nonempty {c₁ ℓ : ℝ} (hc : 0 < c₁) (hℓ : 0 < ℓ) :
    Nonempty (ClayStandardYangMills4D c₁ ℓ) := by
  obtain ⟨T⟩ := Aperanton.AssemblyLimitDataOnTheComplexNumbers4D.clayStandard_nonempty
    (c_R := c₁) hc hℓ
  exact ⟨{ H := T.H, instNormed := T.instNormed, instInner := T.instInner,
           instComplete := T.instComplete, Ω := T.Ω, hΩ_norm := T.hΩ_norm, P := T.P,
           hP_zero := T.hP_zero, hP_add := T.hP_add, hP_symm := T.hP_symm, hP_vac := T.hP_vac,
           hP_contr := T.hP_contr, Δ := T.Δ, hΔ_pos := T.hΔ_pos, hΔ_eq := T.hΔ_eq,
           hgap_norm := T.hgap_norm, hgap_quad := T.hgap_quad, hvac_unique := T.hvac_unique,
           hvac_ergodic := T.hvac_ergodic, ψ_exc := T.ψ_exc, t₀ := T.t₀, B_exc := T.B_exc,
           ε_exc := T.ε_exc, ht₀_pos := T.ht₀_pos, hε_pos := T.hε_pos, hψ_orth := T.hψ_orth,
           hψ_ne := T.hψ_ne, hψ_norm_le := T.hψ_norm_le, hψ_surv := T.hψ_surv,
           hΔ_upper := T.hΔ_upper, S₂ := T.S₂, S₄ := T.S₄, hS₂_so4 := T.hS₂_so4,
           hS₄_so4 := T.hS₄_so4, x_ng := T.x_ng, hnon_gauss := T.hnon_gauss }⟩

end MUV4TransferStepChainAndModel

/-! ## Section 5 (`MUV5`). The gap equation along a straight line of kernels -/

section MUV5GapEquationOfALineOfKernels

/-- For positive `x`, `y` and `0 ≤ t ≤ 1` the point `(1 - t) * x + t * y` is positive. -/
private lemma line_pos_muv {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * x + t * y := by
  rcases le_total t (1 / 2) with h | h
  · have h1 : 0 ≤ (1 / 2 - t) * x := mul_nonneg (by linarith) hx.le
    have h2 : 0 ≤ t * y := mul_nonneg ht0 hy.le
    nlinarith
  · have h1 : 0 ≤ (t - 1 / 2) * y := mul_nonneg (by linarith) hy.le
    have h2 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx.le
    nlinarith

/-- The defect of a straight line under `x ↦ 1 / x`, in closed form. -/
private lemma one_div_line_defect_muv {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (1 - t) * (1 / x) + t * (1 / y) - 1 / ((1 - t) * x + t * y) =
      t * (1 - t) * (x - y) ^ 2 / (x * y * ((1 - t) * x + t * y)) := by
  have hx' : x ≠ 0 := hx.ne'
  have hy' : y ≠ 0 := hy.ne'
  have hz' : (1 - t) * x + t * y ≠ 0 := (line_pos_muv hx hy ht0 ht1).ne'
  field_simp
  ring

/-- On a finite measure the reciprocal of a measurable function that is at least `c > 0` is
    integrable. -/
private lemma integrable_one_div_of_le_muv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ} (hW : Measurable W) {c : ℝ} (hc : 0 < c)
    (hWc : ∀ ω, c ≤ W ω) : Integrable (fun ω ↦ 1 / W ω) μ := by
  refine Integrable.mono' (integrable_const (1 / c))
    (measurable_const.div hW).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpos : 0 < W ω := lt_of_lt_of_le hc (hWc ω)
  rw [Real.norm_of_nonneg (one_div_pos.mpr hpos).le]
  exact one_div_le_one_div_of_le hc (hWc ω)

/-- **`MUV5a` (`integral_one_div_line_defect_eq_and_le_and_lt`).** On a finite measure, for
    measurable `X`, `Y` that are at least `c > 0` and `0 ≤ t ≤ 1`: the difference
    `(1 - t) ∫ 1 / X + t ∫ 1 / Y - ∫ 1 / ((1 - t) X + t Y)` is the integral of
    `t (1 - t) (X - Y)² / (X Y ((1 - t) X + t Y))`; so the integral of
    `1 / ((1 - t) X + t Y)` is at most `(1 - t) ∫ 1 / X + t ∫ 1 / Y`; and for `0 < t < 1`, if
    `X ≠ Y` on a set of positive measure, it is strictly below. -/
theorem integral_one_div_line_defect_eq_and_le_and_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {c : ℝ} (hc : 0 < c) (hXc : ∀ ω, c ≤ X ω) (hYc : ∀ ω, c ≤ Y ω) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (1 - t) * ∫ ω, 1 / X ω ∂μ + t * ∫ ω, 1 / Y ω ∂μ -
        ∫ ω, 1 / ((1 - t) * X ω + t * Y ω) ∂μ =
      ∫ ω, t * (1 - t) * (X ω - Y ω) ^ 2 /
        (X ω * Y ω * ((1 - t) * X ω + t * Y ω)) ∂μ ∧
    ∫ ω, 1 / ((1 - t) * X ω + t * Y ω) ∂μ ≤
        (1 - t) * ∫ ω, 1 / X ω ∂μ + t * ∫ ω, 1 / Y ω ∂μ ∧
      (0 < t → t < 1 → 0 < μ {ω | X ω ≠ Y ω} →
        ∫ ω, 1 / ((1 - t) * X ω + t * Y ω) ∂μ <
          (1 - t) * ∫ ω, 1 / X ω ∂μ + t * ∫ ω, 1 / Y ω ∂μ) := by
  have hXpos : ∀ ω, 0 < X ω := fun ω ↦ lt_of_lt_of_le hc (hXc ω)
  have hYpos : ∀ ω, 0 < Y ω := fun ω ↦ lt_of_lt_of_le hc (hYc ω)
  have hZc : ∀ ω, c ≤ (1 - t) * X ω + t * Y ω := fun ω ↦ by
    have h1 : (1 - t) * c ≤ (1 - t) * X ω := mul_le_mul_of_nonneg_left (hXc ω) (by linarith)
    have h2 : t * c ≤ t * Y ω := mul_le_mul_of_nonneg_left (hYc ω) ht0
    linarith
  have hZm : Measurable fun ω ↦ (1 - t) * X ω + t * Y ω :=
    (hX.const_mul (1 - t)).add (hY.const_mul t)
  have hiX : Integrable (fun ω ↦ 1 / X ω) μ := integrable_one_div_of_le_muv hX hc hXc
  have hiY : Integrable (fun ω ↦ 1 / Y ω) μ := integrable_one_div_of_le_muv hY hc hYc
  have hiZ : Integrable (fun ω ↦ 1 / ((1 - t) * X ω + t * Y ω)) μ :=
    integrable_one_div_of_le_muv hZm hc hZc
  have hDeq : ∀ ω, (1 - t) * (1 / X ω) + t * (1 / Y ω) - 1 / ((1 - t) * X ω + t * Y ω) =
      t * (1 - t) * (X ω - Y ω) ^ 2 / (X ω * Y ω * ((1 - t) * X ω + t * Y ω)) := fun ω ↦
    one_div_line_defect_muv (hXpos ω) (hYpos ω) ht0 ht1
  have hDnn : ∀ ω,
      0 ≤ (1 - t) * (1 / X ω) + t * (1 / Y ω) - 1 / ((1 - t) * X ω + t * Y ω) := fun ω ↦ by
    rw [hDeq ω]
    exact div_nonneg (mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (hXpos ω).le (hYpos ω).le)
        (line_pos_muv (hXpos ω) (hYpos ω) ht0 ht1).le)
  have hiS : Integrable (fun ω ↦ (1 - t) * (1 / X ω) + t * (1 / Y ω)) μ :=
    (hiX.const_mul (1 - t)).add (hiY.const_mul t)
  have hDint : Integrable (fun ω ↦
      (1 - t) * (1 / X ω) + t * (1 / Y ω) - 1 / ((1 - t) * X ω + t * Y ω)) μ :=
    hiS.sub hiZ
  have hDval : ∫ ω, ((1 - t) * (1 / X ω) + t * (1 / Y ω) -
        1 / ((1 - t) * X ω + t * Y ω)) ∂μ =
      (1 - t) * ∫ ω, 1 / X ω ∂μ + t * ∫ ω, 1 / Y ω ∂μ -
        ∫ ω, 1 / ((1 - t) * X ω + t * Y ω) ∂μ := by
    rw [integral_sub hiS hiZ, integral_add (hiX.const_mul (1 - t)) (hiY.const_mul t),
      integral_const_mul, integral_const_mul]
  refine ⟨?_, ?_, fun ht0' ht1' hne ↦ ?_⟩
  · rw [← hDval]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hDeq ω)
  · have h : 0 ≤ ∫ ω, ((1 - t) * (1 / X ω) + t * (1 / Y ω) -
        1 / ((1 - t) * X ω + t * Y ω)) ∂μ := integral_nonneg fun ω ↦ hDnn ω
    rw [hDval] at h
    linarith
  · have hsub : {ω | X ω ≠ Y ω} ⊆ Function.support (fun ω ↦
        (1 - t) * (1 / X ω) + t * (1 / Y ω) - 1 / ((1 - t) * X ω + t * Y ω)) := fun ω hω ↦ by
      have hω' : X ω - Y ω ≠ 0 := sub_ne_zero.mpr hω
      have hpos : 0 < (1 - t) * (1 / X ω) + t * (1 / Y ω) -
          1 / ((1 - t) * X ω + t * Y ω) := by
        rw [hDeq ω]
        exact div_pos (mul_pos (mul_pos ht0' (by linarith)) (sq_pos_of_ne_zero hω'))
          (mul_pos (mul_pos (hXpos ω) (hYpos ω))
            (line_pos_muv (hXpos ω) (hYpos ω) ht0 ht1))
      exact hpos.ne'
    have hpos : 0 < ∫ ω, ((1 - t) * (1 / X ω) + t * (1 / Y ω) -
        1 / ((1 - t) * X ω + t * Y ω)) ∂μ :=
      (integral_pos_iff_support_of_nonneg (fun ω ↦ hDnn ω) hDint).mpr
        (lt_of_lt_of_le hne (measure_mono hsub))
    rw [hDval] at hpos
    linarith

/-- **`MUV5b` (`gapEquation_line_multiplier_lt`). THE MULTIPLIER OF A STRAIGHT LINE OF KERNELS
    LIES BELOW THE LINE.** On a finite measure let `A₀`, `A₁` be measurable kernels and `lam₀`,
    `lam₁` multipliers with `A₀ + lam₀ ≥ c`, `A₁ + lam₁ ≥ c` for one `c > 0`, each solving its
    gap equation `∫ 1 / (A + lam) = 1`. Let `0 < t < 1` and let `A₀ + lam₀ ≠ A₁ + lam₁` on a set
    of positive measure. Then at every multiplier `lam ≥ (1 - t) lam₀ + t lam₁` the integral
    `∫ 1 / ((1 - t) A₀ + t A₁ + lam)` is below `1`; so a multiplier that solves the gap equation
    of the kernel `(1 - t) A₀ + t A₁` is strictly below `(1 - t) lam₀ + t lam₁`. -/
theorem gapEquation_line_multiplier_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A₀ A₁ : Ω → ℝ} (hA₀ : Measurable A₀) (hA₁ : Measurable A₁)
    {lam₀ lam₁ c : ℝ} (hc : 0 < c) (h₀c : ∀ ω, c ≤ A₀ ω + lam₀) (h₁c : ∀ ω, c ≤ A₁ ω + lam₁)
    (hgap₀ : ∫ ω, 1 / (A₀ ω + lam₀) ∂μ = 1) (hgap₁ : ∫ ω, 1 / (A₁ ω + lam₁) ∂μ = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hne : 0 < μ {ω | A₀ ω + lam₀ ≠ A₁ ω + lam₁}) :
    (∀ lam : ℝ, (1 - t) * lam₀ + t * lam₁ ≤ lam →
      ∫ ω, 1 / ((1 - t) * A₀ ω + t * A₁ ω + lam) ∂μ < 1) ∧
    (∀ lam : ℝ, ∫ ω, 1 / ((1 - t) * A₀ ω + t * A₁ ω + lam) ∂μ = 1 →
      lam < (1 - t) * lam₀ + t * lam₁) := by
  have hline := (integral_one_div_line_defect_eq_and_le_and_lt (μ := μ) (hA₀.add_const lam₀)
    (hA₁.add_const lam₁) hc h₀c h₁c ht0.le ht1.le).2.2 ht0 ht1 hne
  rw [hgap₀, hgap₁] at hline
  have hbar : ∫ ω, 1 / ((1 - t) * (A₀ ω + lam₀) + t * (A₁ ω + lam₁)) ∂μ < 1 := by linarith
  have hWc : ∀ ω, c ≤ (1 - t) * (A₀ ω + lam₀) + t * (A₁ ω + lam₁) := fun ω ↦ by
    have h1 : (1 - t) * c ≤ (1 - t) * (A₀ ω + lam₀) :=
      mul_le_mul_of_nonneg_left (h₀c ω) (by linarith)
    have h2 : t * c ≤ t * (A₁ ω + lam₁) := mul_le_mul_of_nonneg_left (h₁c ω) ht0.le
    linarith
  have hWm : Measurable fun ω ↦ (1 - t) * (A₀ ω + lam₀) + t * (A₁ ω + lam₁) :=
    ((hA₀.add_const lam₀).const_mul (1 - t)).add ((hA₁.add_const lam₁).const_mul t)
  have hiW : Integrable (fun ω ↦ 1 / ((1 - t) * (A₀ ω + lam₀) + t * (A₁ ω + lam₁))) μ :=
    integrable_one_div_of_le_muv hWm hc hWc
  have hbig : ∀ lam : ℝ, (1 - t) * lam₀ + t * lam₁ ≤ lam →
      ∫ ω, 1 / ((1 - t) * A₀ ω + t * A₁ ω + lam) ∂μ < 1 := by
    intro lam hlam
    have hle : ∀ ω, (1 - t) * (A₀ ω + lam₀) + t * (A₁ ω + lam₁) ≤
        (1 - t) * A₀ ω + t * A₁ ω + lam := fun ω ↦ by linarith
    have hVc : ∀ ω, c ≤ (1 - t) * A₀ ω + t * A₁ ω + lam := fun ω ↦ (hWc ω).trans (hle ω)
    have hVm : Measurable fun ω ↦ (1 - t) * A₀ ω + t * A₁ ω + lam :=
      ((hA₀.const_mul (1 - t)).add (hA₁.const_mul t)).add_const lam
    have hiV : Integrable (fun ω ↦ 1 / ((1 - t) * A₀ ω + t * A₁ ω + lam)) μ :=
      integrable_one_div_of_le_muv hVm hc hVc
    have hmono := integral_mono hiV hiW fun ω ↦
      one_div_le_one_div_of_le (lt_of_lt_of_le hc (hWc ω)) (hle ω)
    linarith
  refine ⟨hbig, fun lam hlam ↦ ?_⟩
  by_contra hnot
  have h := hbig lam (not_lt.mp hnot)
  rw [hlam] at h
  exact lt_irrefl _ h

/-- **`MUV5c` (`gapEquation_line_ratio_lt_of_matched_ends`). TWO ENDS AT ONE RATIO, AND THE
    RATIO INSIDE.** Let the two ends have stiffnesses `Z₀, Z₁ > 0` and multipliers `m2 * Z₀`,
    `m2 * Z₁`: one ratio `m2` of the multiplier to the stiffness. Under the conditions of
    `MUV5b`, a multiplier `lam` that solves the gap equation of `(1 - t) A₀ + t A₁` has
    `lam / ((1 - t) Z₀ + t Z₁) < m2`: the ratio of an inner point of the line is strictly below
    the ratio of the two ends. -/
theorem gapEquation_line_ratio_lt_of_matched_ends {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A₀ A₁ : Ω → ℝ} (hA₀ : Measurable A₀)
    (hA₁ : Measurable A₁) {Z₀ Z₁ m2 c : ℝ} (hZ₀ : 0 < Z₀) (hZ₁ : 0 < Z₁) (hc : 0 < c)
    (h₀c : ∀ ω, c ≤ A₀ ω + m2 * Z₀) (h₁c : ∀ ω, c ≤ A₁ ω + m2 * Z₁)
    (hgap₀ : ∫ ω, 1 / (A₀ ω + m2 * Z₀) ∂μ = 1) (hgap₁ : ∫ ω, 1 / (A₁ ω + m2 * Z₁) ∂μ = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hne : 0 < μ {ω | A₀ ω + m2 * Z₀ ≠ A₁ ω + m2 * Z₁}) {lam : ℝ}
    (hlam : ∫ ω, 1 / ((1 - t) * A₀ ω + t * A₁ ω + lam) ∂μ = 1) :
    lam / ((1 - t) * Z₀ + t * Z₁) < m2 := by
  have h := (gapEquation_line_multiplier_lt hA₀ hA₁ hc h₀c h₁c hgap₀ hgap₁ ht0 ht1 hne).2
    lam hlam
  have hZt : 0 < (1 - t) * Z₀ + t * Z₁ := line_pos_muv hZ₀ hZ₁ ht0.le ht1.le
  rw [div_lt_iff₀ hZt]
  linarith

end MUV5GapEquationOfALineOfKernels

/-! ## Section 6 (`MUV6`). The step from the slope at tilt `0` and the curvature of the tilt -/

section MUV6StepFromTheSlopeAtTiltZero

open Aperanton.ClayMillenniumSpec4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UVOctaveScales4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.FirstStatementIsTheWholeTiltSignAndTheUpperEndpoint4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.ClayMasterAssembly4D
open Aperanton.ForwardStepAtTheLastColdCouplings
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D

/-- `2 * L` is not zero when `L` is not. -/
local instance instNeZeroTwoMulMUV (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`MUV6` (`TiltZeroSlopeBound`). THE BOUND AT TILT `0` OF ONE STEP.** For the step from the
    coupling `b` on the side `L` to the coupling `β` on the side `2 L`, with the loss `δ`: for
    some sharpness `a` of the stapled kernel and some number `c_hi`, of either sign, that
    bounds the curvature of the tilt on `[0, 1]`, twice the mean of the remainder of the half
    box minus the mean of the remainder of the full box, both under Wilson's weight at `b`,
    plus half of `c_hi`, is at most `δ`. The difference of the two means is the slope of the
    tilted comparison at tilt `0` (root 955). No sign of the slope is asked at any tilt. -/
def TiltZeroSlopeBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (b β δ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∃ a c_hi : ℝ,
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ c_hi) ∧
    2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
      ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) + (1 / 2 : ℝ) * c_hi ≤ δ

/-- **`MUV6a` (`swapDefect4D_le_of_tiltZeroSlopeBound`). ONE STEP.** For a continuous plaquette
    function and couplings `β, b ≥ 0`: the bound at tilt `0` with the loss `δ` gives the
    comparison of the side `2 L` at `β` at most the comparison of the side `L` at `b` plus `δ`.
    It is root 955's bound of the comparison of the doubled side by the slope at tilt `0` plus
    half of a bound of the curvature, read at the two means. -/
theorem swapDefect4D_le_of_tiltZeroSlopeBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b β δ : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) {L : ℕ} [NeZero L]
    (h : TiltZeroSlopeBound G s b β δ L) :
    swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L + δ := by
  obtain ⟨a, c_hi, hcurv, hmean⟩ := h
  obtain ⟨h0, hup, _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b L
  have h2 := (hup hcurv).2 hβ hb
  rw [h0] at h2
  linarith

/-- **`MUV6b` (`swapDefect4D_step_between_of_tiltSlope_zero_and_tiltCurvature`). THE SLOPE AT
    TILT `0` GIVES THE STEP UP TO HALF OF THE CURVATURE, FROM BOTH SIDES.** For a continuous
    plaquette function, couplings `β, b ≥ 0` and every sharpness `a`: if the curvature of the
    tilt lies between `-c_lo` and `c_hi` on `[0, 1]`, the comparison of the side `2 L` at `β`
    lies between the comparison of the side `L` at `b` plus the slope at tilt `0` minus
    `c_lo / 2` and the same plus `c_hi / 2`. -/
theorem swapDefect4D_step_between_of_tiltSlope_zero_and_tiltCurvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {b β c_lo c_hi : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (L : ℕ) [NeZero L]
    (hlo : ∀ τ ∈ Set.Icc (0 : ℝ) 1, -c_lo ≤ tiltCurvature G s a β b L τ)
    (hhi : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ c_hi) :
    swapDefect4D G s b L + tiltSlope G s a β b L 0 - (1 / 2 : ℝ) * c_lo ≤
        swapDefect4D G s β (2 * L) ∧
      swapDefect4D G s β (2 * L) ≤
        swapDefect4D G s b L + tiltSlope G s a β b L 0 + (1 / 2 : ℝ) * c_hi := by
  obtain ⟨_, hup, hdn⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b L
  refine ⟨?_, (hup hhi).2 hβ hb⟩
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -tiltDefect G s a β b L t)
      (-tiltSlope G s a β b L x) x := fun x ↦ (hasDerivAt_tiltDefect G hs a β b L x).neg
  have haff : -tiltDefect G s a β b L 1 ≤
      -tiltDefect G s a β b L 0 + -tiltSlope G s a β b L 0 + (1 / 2 : ℝ) * c_lo :=
    le_add_of_deriv_le_affine (f := fun t : ℝ ↦ -tiltDefect G s a β b L t)
      (f' := fun x : ℝ ↦ -tiltSlope G s a β b L x) (a := -tiltSlope G s a β b L 0)
      (v := (1 / 2 : ℝ) * c_lo) hder (fun x hx ↦ by
        have h1 := hdn hlo x hx
        linarith)
  rw [tiltDefect_one G hs a hβ hb L, tiltDefect_zero G s a β b L] at haff
  linarith

/-- **`MUV6c` (`tiltZeroSlopeBound_of_endpointSlope_and_curvature`). THE HYPOTHESES OF ROOT 955's
    STEP WITH POSITIVE SLACK GIVE THE BOUND.** A bound `c_hi ≥ 0` of the curvature of the tilt
    on `[0, 1]` and the difference of the two means plus `c_hi` at most `ε` give the bound at
    tilt `0` with the loss `ε`. No converse is proved: in the bound at tilt `0` the number
    `c_hi` may be negative and enters by its half. -/
theorem tiltZeroSlopeBound_of_endpointSlope_and_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} {a b β c_hi ε : ℝ} {L : ℕ} [NeZero L] (hc : 0 ≤ c_hi)
    (hmean : 2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) + c_hi ≤ ε)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ c_hi) :
    TiltZeroSlopeBound G s b β ε L :=
  ⟨a, c_hi, hcurv, by linarith⟩

/-- **`MUV6c` (`tiltZeroSlopeBound_of_endpointSlopeAndCurvatureAtLastCold`). ROOT 1327's FORM
    GIVES THE BOUND WITH THE LOSS `0`.** FROM `EndpointSlopeAndCurvatureAtLastCold L β₀ g`: at
    every side `N` whose last cold coupling `b` is at or above `β₀`, the bound at tilt `0`
    with the loss `0` for the step from `b` to `b + g b`. -/
theorem tiltZeroSlopeBound_of_endpointSlopeAndCurvatureAtLastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ}
    (h : EndpointSlopeAndCurvatureAtLastCold L β₀ g) (N : ℕ) [NeZero N]
    (hN : β₀ ≤ lastColdOf G L N) :
    TiltZeroSlopeBound G L.carrier.wilsonPlaq (lastColdOf G L N)
      (lastColdOf G L N + g (lastColdOf G L N)) 0 N := by
  obtain ⟨a, c_hi, hc, hmean, hcurv⟩ := h N hN
  exact tiltZeroSlopeBound_of_endpointSlope_and_curvature hc hmean hcurv

/-- **`MUV6d` (`tiltSlope_zero_nonpos_of_uvColdTiltSandwich`). WHAT THE SANDWICH OF ROOT 942
    ASKS AT TILT `0`.** FROM the sandwich by cold tilts above `β_uv`: at every side `N` whose
    last cold coupling `b` is at or above `β_uv`, some sharpness has, under Wilson's weight at
    `b`, twice the mean of the remainder of the half box minus the mean of the remainder of
    the full box at most `0`, for the step from `b` to `b + Δ₂(b) - C_rem / b²`. -/
theorem tiltSlope_zero_nonpos_of_uvColdTiltSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} (h : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem)
    (N : ℕ) [NeZero N] (hN : β_uv ≤ lastColdOf G L N) :
    ∃ a_lo : ℝ,
      2 * ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxHalf4D N)
          (remHalf G L.carrier.wilsonPlaq a_lo
            (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
              C_rem / (lastColdOf G L N) ^ (2 : ℕ))
            (lastColdOf G L N) N) -
        ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxFull4D N)
          (remFull G L.carrier.wilsonPlaq a_lo
            (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
              C_rem / (lastColdOf G L N) ^ (2 : ℕ))
            (lastColdOf G L N) N) ≤ 0 := by
  obtain ⟨_, ⟨a_lo, ha_lo⟩, _⟩ :=
    ((uvColdTiltSandwich_iff_wholeTilt_and_upperEndpoint L F β_uv C_rem).mp h).2 N hN
  refine ⟨a_lo, ?_⟩
  have h1 := ha_lo 0 ⟨le_rfl, zero_le_one⟩
  rw [(tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature L.carrier.continuous_wilsonPlaq a_lo
    (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
      C_rem / (lastColdOf G L N) ^ (2 : ℕ)) (lastColdOf G L N) N).1] at h1
  exact h1

/-- **`MUV6d` (`not_uvColdTiltSandwich_of_tiltSlope_zero_pos`). ONE POSITIVE SLOPE AT TILT `0`
    REFUTES THE SANDWICH.** If at one side `N` whose last cold coupling `b` is at or above
    `β_uv` every sharpness has, under Wilson's weight at `b`, twice the mean of the remainder
    of the half box above the mean of the remainder of the full box, for the step from `b` to
    `b + Δ₂(b) - C_rem / b²`, then the sandwich by cold tilts above `β_uv` with the constant
    `C_rem` is false. -/
theorem not_uvColdTiltSandwich_of_tiltSlope_zero_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} (N : ℕ) [NeZero N] (hN : β_uv ≤ lastColdOf G L N)
    (hpos : ∀ a : ℝ, 0 <
      2 * ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxHalf4D N)
          (remHalf G L.carrier.wilsonPlaq a
            (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
              C_rem / (lastColdOf G L N) ^ (2 : ℕ))
            (lastColdOf G L N) N) -
        ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxFull4D N)
          (remFull G L.carrier.wilsonPlaq a
            (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
              C_rem / (lastColdOf G L N) ^ (2 : ℕ))
            (lastColdOf G L N) N)) :
    ¬ UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem := by
  intro h
  obtain ⟨a_lo, ha⟩ := tiltSlope_zero_nonpos_of_uvColdTiltSandwich L F h N hN
  exact absurd ha (not_le.mpr (hpos a_lo))

/-- **`MUV6e` (`TiltZeroSlopeRoute`). THE ROUTE OF THE BOUNDS AT TILT `0`.** One coupling `x₀ > 0`
    whose box of the base side `M` is under the bar by `Δ`, and, at every rung `k` of the orbit
    of `x₀` under the explicit two-loop step, the bound at tilt `0` of the step from the `k`-th
    coupling on the side `2 ^ k M` to the next coupling on the doubled side, with losses `δ`
    whose partial sums are at most `Δ`. -/
def TiltZeroSlopeRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M : ℕ) : Prop :=
  ∃ (x₀ Δ : ℝ) (δ : ℕ → ℝ), 0 < x₀ ∧
    (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) ∧
    swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + Δ ≤ 1 / 80 ∧
    ∀ (k : ℕ) [NeZero (dyadicConfBase M k)],
      TiltZeroSlopeBound G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀)
        ((carrierTwoLoopStep F)^[k + 1] x₀) (δ k) (dyadicConfBase M k)

/-- **`MUV6e` (`oneSided_matching_of_tiltZeroSlopeBounds`). THE MATCHING ALONG AN ORBIT.** On a
    base side `M > 0` and from a coupling `x₀ > 0`: if at every rung `k` the step from the
    `k`-th coupling of the orbit of the explicit two-loop step on the side `2 ^ k M` to the
    next coupling on the doubled side has the bound at tilt `0` with the loss `δ k`, then the
    comparison of each box of the orbit is at most the comparison of the box before it plus
    `δ k`: the one-sided matching of root 1260's `ERF1`. -/
theorem oneSided_matching_of_tiltZeroSlopeBounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ : ℝ} (hx₀ : 0 < x₀) {δ : ℕ → ℝ}
    (hstep : ∀ (k : ℕ) [NeZero (dyadicConfBase M k)],
      TiltZeroSlopeBound G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀)
        ((carrierTwoLoopStep F)^[k + 1] x₀) (δ k) (dyadicConfBase M k)) (k : ℕ) :
    swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
        (dyadicConfBase M (k + 1)) ≤
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) +
        δ k := by
  have : NeZero (dyadicConfBase M k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
  have hside : dyadicConfBase M (k + 1) = 2 * dyadicConfBase M k := by
    unfold dyadicConfBase
    ring
  rw [hside]
  exact swapDefect4D_le_of_tiltZeroSlopeBound F.continuous_wilsonPlaq
    (iterate_carrierTwoLoopStep_pos F hx₀ (k + 1)).le (iterate_carrierTwoLoopStep_pos F hx₀ k).le
    (hstep k)

/-- **`MUV6e` (`matchingRoute_of_tiltZeroSlopeRoute`). THE ROUTE GIVES ROUTE A.** On a base side
    `M > 0` the route of the bounds at tilt `0` gives Route A of root 1264 (`MatchingRoute F M`),
    with the same coupling, the same margin and the same losses. -/
theorem matchingRoute_of_tiltZeroSlopeRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) (h : TiltZeroSlopeRoute F M) :
    MatchingRoute F M := by
  obtain ⟨x₀, Δ, δ, hx₀, hsum, hentry, hstep⟩ := h
  exact ⟨x₀, Δ, δ, hx₀, hsum, hentry, oneSided_matching_of_tiltZeroSlopeBounds F hM hx₀ hstep⟩

/-- **`MUV6f` (`carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement`).** The explicit two-loop
    step of root 1235 is the coupling plus the Caswell-Jones increment of root 942. -/
theorem carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (y : ℝ) :
    carrierTwoLoopStep F y = y + caswellJonesDyadicIncrement F y := by
  change y + faithfulOneLoopSlope F * Real.log 2 +
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y =
    y + (faithfulOneLoopSlope F * Real.log 2 +
      ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) / y)
  ring

/-- **`MUV6f` (`tiltSlope_zero_twoLoopStep_eq_sameCoupling_add_defectSlope_add_condFluctDress`).
    THE SLOPE AT TILT `0` OF ONE TWO-LOOP STEP IN THREE TERMS.** For a faithful carrier, every
    sharpness `a`, every coupling `y` and every side `L`: the slope at tilt `0` of the step from
    `y` on the side `L` to the explicit two-loop step of `y` on the side `2 L` is the slope at
    tilt `0` of the step from `y` to `y` (the doubling at one coupling), plus the Caswell-Jones
    increment `Δ₂(y)` times `defectSlope` at `y` (twice the mean action of the half box minus
    the mean action of the full box), plus twice the mean on the half box minus the mean on
    the full box, under Wilson's weight at `y`, of the integral over `[y, y + Δ₂(y)]` of the
    conditional fluctuation mean of the plaquette sum minus the plaquette sum. It is root
    962's identity at the shift `Δ₂(y)`. At `y > 0`, `defectSlope` is the derivative of the
    comparison of the side `L` in the coupling (`hasDerivAt_swapDefect4D` of the module
    `SwapDefectSlope4D`); for the carrier of a compact connected simple Lie group and `L ≥ 2`,
    root 467's `simple_defectSlope_eq_vorticity` writes it as `y d / (4 c_R dim)` times twice
    the sum over the links of the half box of the mean squared link vorticity minus that sum
    for the full box. -/
theorem tiltSlope_zero_twoLoopStep_eq_sameCoupling_add_defectSlope_add_condFluctDress
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (a y : ℝ) (L : ℕ) [NeZero L] :
    tiltSlope G F.wilsonPlaq a (carrierTwoLoopStep F y) y L 0 =
      tiltSlope G F.wilsonPlaq a y y L 0 +
      caswellJonesDyadicIncrement F y * Klitys.defectSlope F.wilsonPlaq y L +
      (2 * ymExpect4D G F.wilsonPlaq y (boxHalf4D L)
            (fun V ↦ ∫ β' in y..(y + caswellJonesDyadicIncrement F y),
              (condFluctExpect G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                F.wilsonPlaq a β' (Klitys.plaqSum F.wilsonPlaq) V -
                  Klitys.plaqSum F.wilsonPlaq V)) -
        ymExpect4D G F.wilsonPlaq y (boxFull4D L)
          (fun W ↦ ∫ β' in y..(y + caswellJonesDyadicIncrement F y),
            (condFluctExpect G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              F.wilsonPlaq a β' (Klitys.plaqSum F.wilsonPlaq) W -
                Klitys.plaqSum F.wilsonPlaq W))) := by
  rw [carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement]
  exact tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress
    F.continuous_wilsonPlaq a y (caswellJonesDyadicIncrement F y) L

/-- For `u, c > 0`: `1 / (u + c) ^ 2 + 1 / (c (u + c)) ≤ 1 / (c u)`. -/
private lemma inv_sq_step_muv {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    1 / (u + c) ^ 2 + 1 / (c * (u + c)) ≤ 1 / (c * u) := by
  have huc : 0 < u + c := by linarith
  rw [div_add_div _ _ (pow_pos huc 2).ne' (mul_pos hc huc).ne',
    div_le_div_iff₀ (mul_pos (pow_pos huc 2) (mul_pos hc huc)) (mul_pos hc hu)]
  nlinarith [mul_pos (pow_pos hc 3) huc]

/-- For `x, c > 0` the partial sums of `1 / (x + j c) ^ 2` are at most `1 / x ^ 2 + 1 / (c x)`. -/
private lemma sum_range_inv_sq_le_muv {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (x + (j : ℝ) * c) ^ 2 ≤ 1 / x ^ 2 + 1 / (c * x) := by
  have hpos : ∀ n : ℕ, 0 < x + (n : ℝ) * c := fun n ↦
    add_pos_of_pos_of_nonneg hx (mul_nonneg (Nat.cast_nonneg n) hc.le)
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / (x + (j : ℝ) * c) ^ 2 +
      1 / (c * (x + (n : ℝ) * c)) ≤ 1 / x ^ 2 + 1 / (c * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := inv_sq_step_muv (hpos n) hc
      have hcast : x + ((n + 1 : ℕ) : ℝ) * c = x + (n : ℝ) * c + c := by
        push_cast
        ring
      rw [Finset.sum_range_succ, hcast]
      linarith
  rcases k with _ | n
  · have h1 : 0 ≤ 1 / x ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (c * x) := by positivity
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  · have h := key n
    have h0 : 0 ≤ 1 / (c * (x + (n : ℝ) * c)) :=
      div_nonneg zero_le_one (mul_pos hc (hpos n)).le
    linarith

/-- **`MUV6g` (`sum_range_invSq_along_twoLoopOrbit_le`). INVERSE-SQUARE LOSSES ALONG THE ORBIT.**
    For a faithful carrier, a coupling `x₀ > 0` and `C ≥ 0`: the partial sums of `C / y_j ^ 2`
    along the orbit `y_j` of `x₀` under the explicit two-loop step are at most
    `C (1 / x₀ ^ 2 + 1 / (c₁ log 2 · x₀))`, `c₁` the one-loop slope of the carrier: the `j`-th
    point of the orbit is at least `x₀ + j c₁ log 2` (root 1260's `ERF1`). -/
theorem sum_range_invSq_along_twoLoopOrbit_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {x₀ C : ℝ} (hx₀ : 0 < x₀) (hC : 0 ≤ C) (k : ℕ) :
    ∑ j ∈ Finset.range k, C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2 ≤
      C * (1 / x₀ ^ 2 + 1 / (faithfulOneLoopSlope F * Real.log 2 * x₀)) := by
  have hc : 0 < faithfulOneLoopSlope F * Real.log 2 := by
    have h1 : 0 < faithfulOneLoopSlope F := by
      unfold faithfulOneLoopSlope
      have := F.hc_R_pos
      positivity
    exact mul_pos h1 (Real.log_pos (by norm_num))
  have hterm : ∀ j : ℕ, C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2 ≤
      C / (x₀ + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) ^ 2 := fun j ↦ by
    have hlow := add_mul_le_iterate_carrierTwoLoopStep F hx₀ j
    have hpos : 0 < x₀ + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2) :=
      add_pos_of_pos_of_nonneg hx₀ (mul_nonneg (Nat.cast_nonneg j) hc.le)
    exact div_le_div_of_nonneg_left hC (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hlow 2)
  have hsum : ∑ j ∈ Finset.range k,
        C / (x₀ + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) ^ 2 =
      C * ∑ j ∈ Finset.range k,
        1 / (x₀ + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ div_eq_mul_one_div C _
  calc ∑ j ∈ Finset.range k, C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2
      ≤ ∑ j ∈ Finset.range k,
          C / (x₀ + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = C * ∑ j ∈ Finset.range k,
          1 / (x₀ + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) ^ 2 := hsum
    _ ≤ C * (1 / x₀ ^ 2 + 1 / (faithfulOneLoopSlope F * Real.log 2 * x₀)) :=
        mul_le_mul_of_nonneg_left (sum_range_inv_sq_le_muv hx₀ hc k) hC

/-- The partial sums of the inverse-square losses of the rungs from `k₀` on are at most
    `C (1 / y ^ 2 + 1 / (c₁ log 2 · y))` at the `k₀`-th point `y` of the orbit. -/
private lemma sum_range_ite_invSq_le_muv
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {x₀ C : ℝ} (hx₀ : 0 < x₀) (hC : 0 ≤ C) (k₀ k : ℕ) :
    ∑ j ∈ Finset.range k,
        (if k₀ ≤ j then C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2 else 0) ≤
      C * (1 / ((carrierTwoLoopStep F)^[k₀] x₀) ^ 2 +
        1 / (faithfulOneLoopSlope F * Real.log 2 * (carrierTwoLoopStep F)^[k₀] x₀)) := by
  have hy : 0 < (carrierTwoLoopStep F)^[k₀] x₀ := iterate_carrierTwoLoopStep_pos F hx₀ k₀
  have hB : 0 ≤ C * (1 / ((carrierTwoLoopStep F)^[k₀] x₀) ^ 2 +
      1 / (faithfulOneLoopSlope F * Real.log 2 * (carrierTwoLoopStep F)^[k₀] x₀)) := by
    have h := sum_range_invSq_along_twoLoopOrbit_le F hy hC 0
    rw [Finset.range_zero, Finset.sum_empty] at h
    exact h
  rcases le_total k k₀ with hk | hk
  · have hz : ∑ j ∈ Finset.range k,
        (if k₀ ≤ j then C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by
        have := Finset.mem_range.mp hj
        omega)
    rw [hz]
    exact hB
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hz : ∑ j ∈ Finset.range k₀,
        (if k₀ ≤ j then C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by
        have := Finset.mem_range.mp hj
        omega)
    have hs : ∑ i ∈ Finset.range n,
        (if k₀ ≤ k₀ + i then C / ((carrierTwoLoopStep F)^[k₀ + i] x₀) ^ 2 else 0) =
        ∑ i ∈ Finset.range n,
          C / ((carrierTwoLoopStep F)^[i] ((carrierTwoLoopStep F)^[k₀] x₀)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ite_eq_left (Nat.le_add_right k₀ i), Nat.add_comm k₀ i, Function.iterate_add_apply]
    rw [Finset.sum_range_add, hz, hs, zero_add]
    exact sum_range_invSq_along_twoLoopOrbit_le F hy hC n

/-- **`MUV6g` (`tiltZeroSlopeRoute_of_slopes_and_invSq_curvature`). THE ROUTE FROM FINITELY MANY
    RUNGS, THE SLOPES AT TILT `0` AND AN INVERSE-SQUARE CURVATURE BEYOND THEM.** For a faithful
    carrier, a base side `M`, a coupling `x₀ > 0`, a rung `k₀` and a constant `C ≥ 0`, with
    `y_k` the orbit of `x₀` under the explicit two-loop step: suppose that at every rung
    `k < k₀` the step from `y_k` on the side `2 ^ k M` to `y_{k+1}` on the doubled side has the
    bound at tilt `0` with the loss `σ k`; that at every rung `k ≥ k₀` some sharpness has the
    slope at tilt `0` of that step at most `σ k` and the curvature of its tilt at most
    `C / y_k ^ 2` on `[0, 1]`; that the partial sums of `σ` are at most `S₀`; and that the box
    of the side `M` at `x₀` is under the bar by
    `S₀ + (C / 2) (1 / y_k₀ ^ 2 + 1 / (c₁ log 2 · y_k₀))`. Then the route of the bounds at tilt
    `0` holds on the base `M`. The curvature of all the rungs from `k₀` on costs at most
    `(C / 2) (1 / y_k₀ ^ 2 + 1 / (c₁ log 2 · y_k₀))`; of the slopes at tilt `0` of those rungs
    only bounded partial sums are asked. Root 962 gives the curvature at most `C_curv / b ^ 2`,
    free of the side and of the tilt, FROM a decay of the covariances of the cell terms of the
    two remainders. -/
theorem tiltZeroSlopeRoute_of_slopes_and_invSq_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (k₀ : ℕ) {x₀ S₀ C : ℝ} {σ : ℕ → ℝ}
    (hx₀ : 0 < x₀) (hC : 0 ≤ C)
    (hσ : ∀ k : ℕ, ∑ j ∈ Finset.range k, σ j ≤ S₀)
    (hentry : swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + S₀ +
        C / 2 * (1 / ((carrierTwoLoopStep F)^[k₀] x₀) ^ 2 +
          1 / (faithfulOneLoopSlope F * Real.log 2 * (carrierTwoLoopStep F)^[k₀] x₀)) ≤
      1 / 80)
    (hearly : ∀ (k : ℕ) [NeZero (dyadicConfBase M k)], k < k₀ →
      TiltZeroSlopeBound G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀)
        ((carrierTwoLoopStep F)^[k + 1] x₀) (σ k) (dyadicConfBase M k))
    (htail : ∀ (k : ℕ) [NeZero (dyadicConfBase M k)], k₀ ≤ k → ∃ a : ℝ,
      tiltSlope G F.wilsonPlaq a ((carrierTwoLoopStep F)^[k + 1] x₀)
          ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) 0 ≤ σ k ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        tiltCurvature G F.wilsonPlaq a ((carrierTwoLoopStep F)^[k + 1] x₀)
            ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) τ ≤
          C / ((carrierTwoLoopStep F)^[k] x₀) ^ 2) :
    TiltZeroSlopeRoute F M := by
  refine ⟨x₀, S₀ + C / 2 * (1 / ((carrierTwoLoopStep F)^[k₀] x₀) ^ 2 +
      1 / (faithfulOneLoopSlope F * Real.log 2 * (carrierTwoLoopStep F)^[k₀] x₀)),
    fun k ↦ σ k + (1 / 2 : ℝ) *
      (if k₀ ≤ k then C / ((carrierTwoLoopStep F)^[k] x₀) ^ 2 else 0), hx₀, fun k ↦ ?_,
    by linarith, fun k _ ↦ ?_⟩
  · change ∑ j ∈ Finset.range k, (σ j + (1 / 2 : ℝ) *
        (if k₀ ≤ j then C / ((carrierTwoLoopStep F)^[j] x₀) ^ 2 else 0)) ≤ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hσ k
    have h2 := sum_range_ite_invSq_le_muv F hx₀ hC k₀ k
    have h3 : C / 2 * (1 / ((carrierTwoLoopStep F)^[k₀] x₀) ^ 2 +
          1 / (faithfulOneLoopSlope F * Real.log 2 * (carrierTwoLoopStep F)^[k₀] x₀)) =
        (1 / 2 : ℝ) * (C * (1 / ((carrierTwoLoopStep F)^[k₀] x₀) ^ 2 +
          1 / (faithfulOneLoopSlope F * Real.log 2 * (carrierTwoLoopStep F)^[k₀] x₀))) := by
      ring
    linarith
  · by_cases hk : k₀ ≤ k
    · obtain ⟨a, hsl, hcurv⟩ := htail k hk
      refine ⟨a, C / ((carrierTwoLoopStep F)^[k] x₀) ^ 2, hcurv, ?_⟩
      change _ ≤ σ k + (1 / 2 : ℝ) *
        (if k₀ ≤ k then C / ((carrierTwoLoopStep F)^[k] x₀) ^ 2 else 0)
      rw [ite_eq_left hk, ← (tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature
        F.continuous_wilsonPlaq a ((carrierTwoLoopStep F)^[k + 1] x₀)
        ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k)).1]
      linarith
    · have h := hearly k (not_le.mp hk)
      change TiltZeroSlopeBound G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀)
        ((carrierTwoLoopStep F)^[k + 1] x₀)
        (σ k + (1 / 2 : ℝ) *
          (if k₀ ≤ k then C / ((carrierTwoLoopStep F)^[k] x₀) ^ 2 else 0))
        (dyadicConfBase M k)
      rw [ite_eq_right hk, mul_zero, add_zero]
      exact h

/-- **`MUV6h` (`simple_tiltZeroSlopeRoute_of_bounds_along_orbit`). FOR EVERY COMPACT CONNECTED
    SIMPLE LIE GROUP WHOSE CARRIER IS FAITHFUL THE ENTRY BOX OF THE ROUTE IS PROVED.** On every
    base side `M ≥ 13728` and from every coupling `0 < x₀ ≤ 1 / (24 d)`, `d` the dimension of
    the carrier: the bounds at tilt `0` at every rung of the orbit of `x₀`, with losses whose
    partial sums are at most `31 / 2800`, give the route. The entry box is root 1260's
    `ERF11`. -/
theorem simple_tiltZeroSlopeRoute_of_bounds_along_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {M : ℕ} (hM : 13728 ≤ M) {x₀ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ dobrushinColdCeiling L.repDim)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ 31 / 2800)
    (hstep : ∀ (k : ℕ) [NeZero (dyadicConfBase M k)],
      TiltZeroSlopeBound G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k] x₀)
        ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k + 1] x₀)
        (δ k) (dyadicConfBase M k)) :
    TiltZeroSlopeRoute (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M := by
  have h0 : dyadicConfBase M 0 = M := by simp [dyadicConfBase]
  refine ⟨x₀, 31 / 2800, δ, hx₀, hΔ, ?_, hstep⟩
  rw [h0]
  exact simple_entry_box_of_oneLink L hx₀.le hx₀' hM

/-- **`MUV6i` (`groundedTheory_of_tiltZeroSlopeRoute`). THE GROUNDED THEORY WITH THE GAP FROM THE
    ROUTE.** For a compact connected simple Lie group whose carrier is faithful: FROM the route
    of the bounds at tilt `0` on a base side `M > 0` and the four statements on the fields: a
    grounded theory whose gap is `log (20 / 17) / ℓ_conf` (root 1264's Piece 7 at Route A). -/
theorem groundedTheory_of_tiltZeroSlopeRoute
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M)
    (hroute : TiltZeroSlopeRoute (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M)
    (hfields : FieldStatements L hfaith ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf :=
  groundedTheory_of_either_route L hfaith hℓ hM (M₀ := 1)
    (gapPremise_of_matchingRoute L 1 (matchingRoute_of_tiltZeroSlopeRoute _ hM hroute)) hfields

/-- **`MUV6i` (`completeTheory_of_tiltZeroSlopeRoute`). THE COMPLETE THEORY FROM THE ROUTE.** For
    a simply connected compact connected simple Lie group whose carrier is faithful: FROM the
    route of the bounds at tilt `0` on a base side `M > 0`, the four statements on the fields
    and the statement on the tower: the grounded theory, the complete theory and the complete
    theory of a faithful carrier (root 1264's Piece 8 at Route A). -/
theorem completeTheory_of_tiltZeroSlopeRoute
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M)
    (hroute : TiltZeroSlopeRoute (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) :=
  completeTheory_of_either_route L hfaith hℓ hM (M₀ := 1)
    (gapPremise_of_matchingRoute L 1 (matchingRoute_of_tiltZeroSlopeRoute _ hM hroute)) hfields
    htower

/-- **`MUV6j` (`clayStatements4D_of_tiltZeroSlopeRoute_per_group`). THE STATEMENT OF THE TARGET
    FOR EVERY GROUP FROM THE ROUTE.** Suppose every compact connected simple Lie group `(G, L)`
    has a simply connected compact connected simple cover with a faithful carrier, a
    homomorphism from the cover to `G` with finite kernel, a length `ℓ_conf > 0`, a base side
    `M > 0` on which the carrier of the cover has the route of the bounds at tilt `0`, and, at
    every cold faithful two-loop schedule of the cover, a two-loop schedule of the group
    matched to it at every rung and an exponent `K_min` such that, on every torus exponent that
    tends to infinity and is at least `K_min`, the Layer 2A bundle, the Layer 3A transfer and
    the Layer 3B statement hold at that schedule. Then the uniform-carrier statement and the
    statement of the target hold. It is root 1283's `OCA10` with the route in the place of the
    one cold box above a threshold, the two size conditions and the sandwich; the condition of
    `OCA10` that the plaquette function of the carrier is the cover's own is not asked. -/
theorem clayStatements4D_of_tiltZeroSlopeRoute_per_group
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_hℓ : 0 < ℓ_conf) (M : ℕ) (_hM : 0 < M),
        TiltZeroSlopeRoute F_sc M ∧
        ∀ (M₁ : ℕ) [NeZero M₁] (β_sc₁ : ℝ), 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
          ∀ (δβ_sc₁ : ℕ → ℝ), (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ (β_cross : ℝ) (δβ_G : ℕ → ℝ) (Δβ_1loop : ℝ) (K_min : ℕ → ℕ),
            2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
            (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) ∧
            Tendsto δβ_G atTop (𝓝 0) ∧
            (∀ m : ℕ,
              killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
                faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) ∧
            (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
              CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) ∧
            (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
              ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
                ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                  ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                  ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                    y ∈ ballN k
                      ((twoLoopTorusSide M₁ K m : ℝ) *
                        TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m / 4) →
                    let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
                    let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
                    let Z_G := canonicalCubeScale (killingRatio L)
                      (TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m
                    let Z_sc := killingAmplitudeRatio F_sc L *
                      canonicalCubeScale F_sc.c_R
                        (TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m
                    |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                        (TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m)
                        (rescaledCubeField L.carrier Z_G β_G
                          (cube4 (twoLoopTorusSide M₁ K m))) k y -
                      siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                        (TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m)
                        (faithfulRescaledCubeField F_sc Z_sc β_sc
                          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
            (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
              Layer3BSubExpMGFAtScheduleHyp (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L
                ℓ_conf Δβ_1loop M₁ β_cross δβ_G
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K)) :
    ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D := by
  refine clayStatements4D_of_one_cold_schedule_per_group fun G _ _ _ _ _ _ _ _ L => ?_
  obtain ⟨G_sc, i1, i2, i3, i4, i5, i6, i7, i8, i9, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, M, hM, hroute, hrest⟩ := hall G L
  have hseq : ColdSequenceWithSummableTwoLoopSteps F_sc M :=
    coldSequence_of_matchingRoute F_sc hM (matchingRoute_of_tiltZeroSlopeRoute F_sc hM hroute)
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, h6⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence F_sc hseq
  have hM₁ : NeZero (dyadicConfBase M m₀) := ⟨(dyadicConfBase_pos hM m₀).ne'⟩
  obtain ⟨β_cross, δβ_G, Δβ_1loop, K_min, hβc, hδG_lo, hδG_zero, hmatch, h2A, h3A, h3B⟩ :=
    hrest (dyadicConfBase M m₀) β₀ h1 δβ h2 h3 h6
  exact ⟨G_sc, i1, i2, i3, i4, i5, i6, i7, i8, i9, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, dyadicConfBase M m₀, hM₁, β₀, h1, δβ, h2, β_cross, hβc, δβ_G, hδG_lo,
    hδG_zero, Δβ_1loop, K_min, h6, hmatch, h2A, h3A, h3B⟩

end MUV6StepFromTheSlopeAtTiltZero

/-! ## Section 7 (`MUV7`). The slope at the last cold couplings -/

section MUV7SlopeAtTheLastColdCouplings

open Aperanton.UnboundedCold
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-- **`MUV7` (`vorticityShift`). THE VORTICITY SHIFT OF A SIDE.** Twice the sum over the links of
    the half box of the mean squared link vorticity of root 467, minus that sum for the full
    box, both under Wilson's weight at the coupling `β`. -/
def vorticityShift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : ℕ) [NeZero N] : ℝ :=
  2 * ∑ e : Link4D (boxHalf4D N),
      ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D N) (linkVorticitySqOnGroup L e) -
    ∑ e : Link4D (boxFull4D N),
      ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D N) (linkVorticitySqOnGroup L e)

/-- **`MUV7a` (`defectSlope_eq_vorticityShift`).** For a compact connected simple Lie group, a
    side `N ≥ 2` and every real coupling: the slope of the comparison is
    `β d / (4 c_K dim)` times the vorticity shift (root 467's
    `simple_defectSlope_eq_vorticity`, read at the definition above). -/
theorem defectSlope_eq_vorticityShift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ) :
    Klitys.defectSlope L.carrier.wilsonPlaq β N =
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) * vorticityShift L β N :=
  simple_defectSlope_eq_vorticity L hN β

/-- **`MUV7b` (`defectSlope_nonneg_at_lastColdOf`). THE SIGN AT THE BAR.** For a compact
    connected simple Lie group and every side `N > 0`: at the last cold coupling of the side
    the slope of the comparison is nonnegative. The comparison is `1 / 80` there and above
    `1 / 80` at every larger coupling. -/
theorem defectSlope_nonneg_at_lastColdOf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    0 ≤ Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L N) N := by
  refine Klitys.deriv_nonneg_of_le_right
    (Klitys.hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq (lastColdOf_pos G L hN) hN)
    fun β hβ ↦ ?_
  have h1 := hot_above_lastColdOf G L hN hβ
  have h2 := lastColdOf_bar G L hN
  change swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N ≤
    swapDefect4D G L.carrier.wilsonPlaq β N
  linarith

/-- **`MUV7b` (`defectSlope_and_vorticityShift_have_one_sign`). ONE SIGN.** For a compact
    connected simple Lie group, a side `N ≥ 2` and a coupling `β > 0`: the slope of the
    comparison and the vorticity shift are positive together, negative together and zero
    together. In the identity of root 467 the vorticity shift is the slope up to a positive
    factor: it holds no term of the opposite sign. -/
theorem defectSlope_and_vorticityShift_have_one_sign
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {β : ℝ}
    (hβ : 0 < β) :
    (0 < Klitys.defectSlope L.carrier.wilsonPlaq β N ↔ 0 < vorticityShift L β N) ∧
      (Klitys.defectSlope L.carrier.wilsonPlaq β N < 0 ↔ vorticityShift L β N < 0) ∧
      (Klitys.defectSlope L.carrier.wilsonPlaq β N = 0 ↔ vorticityShift L β N = 0) := by
  have hd : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hk : 0 < killingRatio L := killingRatio_pos L
  have hlie : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  have hc : 0 < β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) := by positivity
  rw [defectSlope_eq_vorticityShift L hN β]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ mul_pos hc h⟩, ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hc h⟩,
    ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩⟩
  · by_contra hV
    have h1 := mul_nonneg hc.le (neg_nonneg.mpr (not_lt.mp hV))
    linarith
  · by_contra hV
    have h1 := mul_nonneg hc.le (not_lt.mp hV)
    linarith
  · rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hc.ne'
    · exact h0

/-- **`MUV7b` (`vorticityShift_nonneg_at_lastColdOf`).** For a compact connected simple Lie
    group and every side `N ≥ 2`: at the last cold coupling of the side, twice the sum of the
    mean squared link vorticities of the half box is at least that sum for the full box. -/
theorem vorticityShift_nonneg_at_lastColdOf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    0 ≤ vorticityShift L (lastColdOf G L N) N := by
  have hN0 : 0 < N := by omega
  have hs := defectSlope_nonneg_at_lastColdOf L hN0
  by_contra hneg
  exact absurd hs (not_le.mpr
    ((defectSlope_and_vorticityShift_have_one_sign L hN (lastColdOf_pos G L hN0)).2.1.mpr
      (not_le.mp hneg)))

/-- **`MUV7c` (`le_taylor_of_hasDerivAt_of_le`). A FUNCTION AHEAD OF A POINT, FROM ITS SLOPE THERE
    AND A BOUND OF ITS SECOND DERIVATIVE.** For real functions `f`, `f'`, `f''` and `δ ≥ 0`: if
    `f` has the derivative `f'` and `f'` the derivative `f''` at every point of `[b, b + δ]`, and
    `f'' ≤ K` there, then `f (b + δ) ≤ f b + f' b δ + (K / 2) δ²`. -/
theorem le_taylor_of_hasDerivAt_of_le {f f' f'' : ℝ → ℝ} {b K δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ Set.Icc b (b + δ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc b (b + δ), HasDerivAt f' (f'' x) x)
    (hK : ∀ x ∈ Set.Icc b (b + δ), f'' x ≤ K) :
    f (b + δ) ≤ f b + f' b * δ + K / 2 * δ ^ 2 := by
  have hψ : ∀ x ∈ Set.Icc b (b + δ),
      HasDerivAt (fun y : ℝ ↦ f' y - f' b - K * (y - b)) (f'' x - K) x := by
    intro x hx
    have h1 := (hf' x hx).sub_const (f' b)
    have hid : HasDerivAt (fun y : ℝ ↦ y - b) 1 x := (hasDerivAt_id' x).sub_const b
    have h2 : HasDerivAt (fun y : ℝ ↦ K * (y - b)) (K * 1) x := hid.const_mul K
    exact (h1.sub h2).congr_deriv (by ring)
  have hψ_anti : AntitoneOn (fun y : ℝ ↦ f' y - f' b - K * (y - b)) (Set.Icc b (b + δ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hψ x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hψ x (interior_subset hx)).deriv]
    have := hK x (interior_subset hx)
    linarith
  have hbmem : b ∈ Set.Icc b (b + δ) := ⟨le_rfl, by linarith⟩
  have hψ_nonpos : ∀ x ∈ Set.Icc b (b + δ), f' x - f' b - K * (x - b) ≤ 0 := by
    intro x hx
    have h : f' x - f' b - K * (x - b) ≤ f' b - f' b - K * (b - b) := hψ_anti hbmem hx hx.1
    have e : f' b - f' b - K * (b - b) = 0 := by ring
    linarith
  have hφ : ∀ x ∈ Set.Icc b (b + δ), HasDerivAt
      (fun y : ℝ ↦ f y - f' b * (y - b) - K / 2 * (y - b) ^ 2)
      (f' x - f' b - K * (x - b)) x := by
    intro x hx
    have hid : HasDerivAt (fun y : ℝ ↦ y - b) 1 x := (hasDerivAt_id' x).sub_const b
    have h2 : HasDerivAt (fun y : ℝ ↦ f' b * (y - b)) (f' b * 1) x := hid.const_mul (f' b)
    have h3 : HasDerivAt (fun y : ℝ ↦ K / 2 * ((y - b) * (y - b)))
        (K / 2 * (1 * (x - b) + (x - b) * 1)) x := (hid.mul hid).const_mul (K / 2)
    refine ((((hf x hx).sub h2).sub h3).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    change f y - f' b * (y - b) - K / 2 * (y - b) ^ 2 =
      f y - f' b * (y - b) - K / 2 * ((y - b) * (y - b))
    ring
  have hφ_anti : AntitoneOn (fun y : ℝ ↦ f y - f' b * (y - b) - K / 2 * (y - b) ^ 2)
      (Set.Icc b (b + δ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hφ x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hφ x (interior_subset hx)).deriv]
    exact hψ_nonpos x (interior_subset hx)
  have hright : b + δ ∈ Set.Icc b (b + δ) := ⟨by linarith, le_rfl⟩
  have hcmp : f (b + δ) - f' b * (b + δ - b) - K / 2 * (b + δ - b) ^ 2 ≤
      f b - f' b * (b - b) - K / 2 * (b - b) ^ 2 := hφ_anti hbmem hright (by linarith)
  have e1 : b + δ - b = δ := by ring
  have e2 : f b - f' b * (b - b) - K / 2 * (b - b) ^ 2 = f b := by ring
  rw [e1, e2] at hcmp
  linarith

/-- **`MUV7c` (`swapDefect4D_le_taylor_of_curvature_forward`). THE COMPARISON AHEAD OF A
    COUPLING, FROM THE SLOPE THERE AND A BOUND OF THE CURVATURE.** For every compact group and
    every continuous plaquette function, a side `N > 0`, a coupling `b > 0` and `δ ≥ 0`: if the
    curvature `2 Var_half(S) - Var_full(S)` of the comparison is at most `K` on `[b, b + δ]`,
    then the comparison at `b + δ` is at most its value at `b` plus `δ` times its slope at `b`
    plus `(K / 2) δ²`. It is `le_taylor_of_hasDerivAt_of_le` at the comparison, its slope and
    its curvature. -/
theorem swapDefect4D_le_taylor_of_curvature_forward
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {N : ℕ} (hN : 0 < N) {b K δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hcurv : ∀ x ∈ Set.Icc b (b + δ), Klitys.defectCurvature s x N ≤ K) :
    swapDefect4D G s (b + δ) N ≤
      swapDefect4D G s b N + Klitys.defectSlope s b N * δ + K / 2 * δ ^ 2 :=
  le_taylor_of_hasDerivAt_of_le (f := fun β : ℝ ↦ swapDefect4D G s β N)
    (f' := fun β : ℝ ↦ Klitys.defectSlope s β N) (f'' := fun β : ℝ ↦ Klitys.defectCurvature s β N)
    hδ (fun _ hx ↦ Klitys.hasDerivAt_swapDefect4D hs (lt_of_lt_of_le hb hx.1) hN)
    (fun x _ ↦ Klitys.hasDerivAt_defectSlope hs x N) hcurv

/-- **`MUV7c` (`swapDefect4D_double_le_bar_of_slope_and_curvature`). THE STEP NAMES NO PROPERTY OF
    THE GROUP.** For every compact group and every continuous unitary representation `R`, with
    the plaquette function `Re tr R`: if the box of the side `N > 0` is cold at a coupling
    `b > 0`, the curvature of the comparison of the side `N` is at most `K` on `[b, b + δ]`,
    `δ ≥ 0`, and the slope `s` at `b` has `s δ + (K / 2) δ² ≤ 1 / 1200`, then the box of the
    side `2 N` is cold at `b + δ`. The statement asks nothing of the group beyond the standing
    instances (a compact Hausdorff second countable topological group with its Borel sets): it
    does not tell a commutative group from a simple one. What the step is fed, the slope and
    the curvature, is what can differ between two groups. -/
theorem swapDefect4D_double_le_bar_of_slope_and_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : ℕ} (hN : 0 < N) {b K δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hbar : swapDefect4D G (charPlaq G R) b N ≤ 1 / 80)
    (hcurv : ∀ x ∈ Set.Icc b (b + δ), Klitys.defectCurvature (charPlaq G R) x N ≤ K)
    (hgain : Klitys.defectSlope (charPlaq G R) b N * δ + K / 2 * δ ^ 2 ≤ 1 / 1200) :
    swapDefect4D G (charPlaq G R) (b + δ) (2 * N) ≤ 1 / 80 := by
  refine Klitys.swapDefect4D_double_of_le_seventy_five G R (b + δ) N ?_
  have h := swapDefect4D_le_taylor_of_curvature_forward (continuous_charPlaq G R) hN hb hδ hcurv
  linarith

/-- **`MUV7c` (`lastColdOf_add_le_double_of_slope_at_bar_and_curvature`). ONE DOUBLING FROM THE
    SLOPE AT THE BAR AND THE CURVATURE AHEAD OF IT.** For a compact connected simple Lie group,
    a side `N > 0` with last cold coupling `b`, and `δ ≥ 0`: if the curvature of the comparison
    of the side `N` is at most `K` on `[b, b + δ]` and the slope `s` at `b` has
    `s δ + (K / 2) δ² ≤ 1 / 1200`, then `b + δ` is at most the last cold coupling of the side
    `2 N`. -/
theorem lastColdOf_add_le_double_of_slope_at_bar_and_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {K δ : ℝ} (hδ : 0 ≤ δ)
    (hcurv : ∀ x ∈ Set.Icc (lastColdOf G L N) (lastColdOf G L N + δ),
      Klitys.defectCurvature L.carrier.wilsonPlaq x N ≤ K)
    (hgain : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L N) N * δ +
      K / 2 * δ ^ 2 ≤ 1 / 1200) :
    lastColdOf G L N + δ ≤ lastColdOf G L (2 * N) := by
  refine Klitys.lastColdOf_add_le_double G L hN ?_
  have h := swapDefect4D_le_taylor_of_curvature_forward L.carrier.continuous_wilsonPlaq hN
    (lastColdOf_pos G L hN) hδ hcurv
  rw [lastColdOf_bar G L hN] at h
  linarith

/-- **`MUV7c` (`slope_or_curvature_large_of_failed_gain`). WHAT A DOUBLING THAT DOES NOT GAIN `δ`
    FORCES.** For a compact connected simple Lie group, a side `N > 0` with last cold coupling
    `b`, and `δ ≥ 0`: if the curvature of the comparison of the side `N` is at most `K` on
    `[b, b + δ]` and the last cold coupling of the side `2 N` is below `b + δ`, then the slope
    `s` at `b` has `s δ + (K / 2) δ² > 1 / 1200`; so `s δ > 1 / 2400` or `K δ² > 1 / 1200`. -/
theorem slope_or_curvature_large_of_failed_gain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {K δ : ℝ} (hδ : 0 ≤ δ)
    (hcurv : ∀ x ∈ Set.Icc (lastColdOf G L N) (lastColdOf G L N + δ),
      Klitys.defectCurvature L.carrier.wilsonPlaq x N ≤ K)
    (hfail : lastColdOf G L (2 * N) < lastColdOf G L N + δ) :
    1 / 1200 < Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L N) N * δ +
        K / 2 * δ ^ 2 ∧
      (1 / 2400 < Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L N) N * δ ∨
        1 / 1200 < K * δ ^ 2) := by
  have h1 : 1 / 1200 < Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L N) N * δ +
      K / 2 * δ ^ 2 := by
    by_contra hle
    have h := lastColdOf_add_le_double_of_slope_at_bar_and_curvature L hN hδ hcurv
      (not_lt.mp hle)
    linarith
  refine ⟨h1, ?_⟩
  by_contra hno
  have h2 := not_lt.mp fun h ↦ hno (Or.inl h)
  have h3 := not_lt.mp fun h ↦ hno (Or.inr h)
  have e : K / 2 * δ ^ 2 = K * δ ^ 2 / 2 := by ring
  rw [e] at h1
  linarith

/-- **`MUV7c` (`lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature`). FINITELY MANY DOUBLINGS.**
    For a compact connected simple Lie group, a base side `M > 0` and `n` doublings: if at
    every rung `k < n`, with `b_k` the last cold coupling of the side `2 ^ k M`, the curvature
    of the comparison of that side is at most `K k` on `[b_k, b_k + δ k]`, `δ k ≥ 0`, and the
    slope `s_k` at `b_k` has `s_k δ k + (K k / 2) (δ k)² ≤ 1 / 1200`, then the last cold
    coupling of the side `2 ^ n M` is at least `b_0 + δ 0 + ... + δ (n - 1)`. -/
theorem lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (n : ℕ) {K δ : ℕ → ℝ}
    (hδ : ∀ k < n, 0 ≤ δ k)
    (hcurv : ∀ k < n, ∀ x ∈ Set.Icc (lastColdOf G L (2 ^ k * M))
        (lastColdOf G L (2 ^ k * M) + δ k),
      Klitys.defectCurvature L.carrier.wilsonPlaq x (2 ^ k * M) ≤ K k)
    (hgain : ∀ k < n,
      Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (2 ^ k * M) * δ k +
        K k / 2 * δ k ^ 2 ≤ 1 / 1200) :
    lastColdOf G L M + ∑ k ∈ Finset.range n, δ k ≤ lastColdOf G L (2 ^ n * M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < 2 ^ n * M := Nat.mul_pos (pow_pos two_pos n) hM
    have h1 := ih (fun k hk ↦ hδ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hcurv k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hgain k (Nat.lt_succ_of_lt hk))
    have h2 := lastColdOf_add_le_double_of_slope_at_bar_and_curvature L hpos
      (hδ n (Nat.lt_succ_self n)) (hcurv n (Nat.lt_succ_self n)) (hgain n (Nat.lt_succ_self n))
    have e : 2 ^ (n + 1) * M = 2 * (2 ^ n * M) := by ring
    rw [e, Finset.sum_range_succ]
    linarith

/-- **`MUV7c` (`lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature`). THE SIDES `2, 4, 8`
    AND `3, 6`.** For a compact connected simple Lie group, with `b_N` the last cold coupling
    of the side `N`: numbers `δ_N ≥ 0` and bounds `K_N` of the curvature of the comparison of
    the side `N` on `[b_N, b_N + δ_N]` at `N = 2, 4, 3`, and the slopes `s_N` at `b_N` with
    `s_N δ_N + (K_N / 2) δ_N² ≤ 1 / 1200`, give `b_2 + δ_2 + δ_4 ≤ b_8` and `b_3 + δ_3 ≤ b_6`.
    These are the doublings between the sides `2, 3, 4, 6, 8`: two on the base side `2` and one
    on the base side `3`. -/
theorem lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {K₂ K₄ K₃ δ₂ δ₄ δ₃ : ℝ}
    (hδ₂ : 0 ≤ δ₂) (hδ₄ : 0 ≤ δ₄) (hδ₃ : 0 ≤ δ₃)
    (hc₂ : ∀ x ∈ Set.Icc (lastColdOf G L 2) (lastColdOf G L 2 + δ₂),
      Klitys.defectCurvature L.carrier.wilsonPlaq x 2 ≤ K₂)
    (hc₄ : ∀ x ∈ Set.Icc (lastColdOf G L 4) (lastColdOf G L 4 + δ₄),
      Klitys.defectCurvature L.carrier.wilsonPlaq x 4 ≤ K₄)
    (hc₃ : ∀ x ∈ Set.Icc (lastColdOf G L 3) (lastColdOf G L 3 + δ₃),
      Klitys.defectCurvature L.carrier.wilsonPlaq x 3 ≤ K₃)
    (hg₂ : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L 2) 2 * δ₂ +
      K₂ / 2 * δ₂ ^ 2 ≤ 1 / 1200)
    (hg₄ : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L 4) 4 * δ₄ +
      K₄ / 2 * δ₄ ^ 2 ≤ 1 / 1200)
    (hg₃ : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L 3) 3 * δ₃ +
      K₃ / 2 * δ₃ ^ 2 ≤ 1 / 1200) :
    lastColdOf G L 2 + δ₂ + δ₄ ≤ lastColdOf G L 8 ∧
      lastColdOf G L 3 + δ₃ ≤ lastColdOf G L 6 := by
  have h2 : lastColdOf G L 2 + δ₂ ≤ lastColdOf G L (2 * 2) :=
    lastColdOf_add_le_double_of_slope_at_bar_and_curvature L (by norm_num) hδ₂ hc₂ hg₂
  have h4 : lastColdOf G L 4 + δ₄ ≤ lastColdOf G L (2 * 4) :=
    lastColdOf_add_le_double_of_slope_at_bar_and_curvature L (by norm_num) hδ₄ hc₄ hg₄
  have h3 : lastColdOf G L 3 + δ₃ ≤ lastColdOf G L (2 * 3) :=
    lastColdOf_add_le_double_of_slope_at_bar_and_curvature L (by norm_num) hδ₃ hc₃ hg₃
  have e2 : (2 * 2 : ℕ) = 4 := by norm_num
  have e4 : (2 * 4 : ℕ) = 8 := by norm_num
  have e3 : (2 * 3 : ℕ) = 6 := by norm_num
  rw [e2] at h2
  rw [e4] at h4
  rw [e3] at h3
  exact ⟨by linarith, h3⟩

/-- **`MUV7d` (`isGreatest_lastColdOf`).** For a compact connected simple Lie group and a side
    `N > 0`, the last cold coupling is the greatest coupling at which the box of the side `N` is
    cold. -/
theorem isGreatest_lastColdOf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    IsGreatest {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80} (lastColdOf G L N) :=
  ⟨lastColdOf_mem G L hN, fun _ hβ ↦ le_lastColdOf G L hN hβ⟩

/-- **`MUV7d` (`unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`). COLD BOXES AT
    UNBOUNDED COUPLINGS FROM THE SLOPE AT THE BAR AND THE CURVATURE AHEAD OF IT, FOR EVERY
    FUNCTION WITH THE DOUBLING LAW.** For a function `A` of the coupling and the side with the
    doubling law at the bar `1 / 75` (a box at most `1 / 75` has its doubled box cold at the same
    coupling), a base side `M > 0`, and couplings `b_k`, each the greatest coupling at which the
    box of the side `2 ^ k M` is cold: if `A` has the derivative `A'` and `A'` the derivative
    `A''` in the coupling at every coupling at or above `b_k` at the side `2 ^ k M`, and, with
    `c, κ > 0` and `Am = max (2400 c) (35 κ)`, at every rung `k` the slope `A'` at `b_k` is at
    most `c (k + 1)` and `A''` is at most `κ² (k + 1)²` on `[b_k, b_k + 1 / (Am (k + 1))]`, then
    `A` has cold boxes at unbounded couplings. The statement names no group and no lattice: of
    `A` it uses the doubling law, the last cold couplings and the two derivatives. -/
theorem unboundedCold_of_log_slope_and_logSq_curvature_of_doubling
    {A A' A'' : ℝ → ℕ → ℝ}
    (hdoub : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 75 → A β (2 * N) ≤ 1 / 80)
    {M : ℕ} (hM : 0 < M) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, IsGreatest {β : ℝ | A β (2 ^ k * M) ≤ 1 / 80} (b k))
    (hA : ∀ (k : ℕ) (x : ℝ), b k ≤ x →
      HasDerivAt (fun β : ℝ ↦ A β (2 ^ k * M)) (A' x (2 ^ k * M)) x)
    (hA' : ∀ (k : ℕ) (x : ℝ), b k ≤ x →
      HasDerivAt (fun β : ℝ ↦ A' β (2 ^ k * M)) (A'' x (2 ^ k * M)) x)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hslope : ∀ k : ℕ, A' (b k) (2 ^ k * M) ≤ c * ((k : ℝ) + 1))
    (hcurv : ∀ k : ℕ, ∀ x ∈ Set.Icc (b k)
        (b k + 1 / (max (2400 * c) (35 * κ) * ((k : ℝ) + 1))),
      A'' x (2 ^ k * M) ≤ κ ^ 2 * ((k : ℝ) + 1) ^ 2) :
    UnboundedCold A := by
  obtain ⟨Am, hAdef⟩ : ∃ Am : ℝ, Am = max (2400 * c) (35 * κ) := ⟨_, rfl⟩
  rw [← hAdef] at hcurv
  have hA1 : 2400 * c ≤ Am := by rw [hAdef]; exact le_max_left _ _
  have hA2 : 35 * κ ≤ Am := by rw [hAdef]; exact le_max_right _ _
  have hApos : 0 < Am := lt_of_lt_of_le (by positivity) hA1
  have ht : 0 < 1 / Am := one_div_pos.mpr hApos
  have hct : c * (1 / Am) ≤ 1 / 2400 := by
    rw [mul_one_div, div_le_div_iff₀ hApos (by norm_num)]
    linarith
  have hκt : κ * (1 / Am) ≤ 1 / 35 := by
    rw [mul_one_div, div_le_div_iff₀ hApos (by norm_num)]
    linarith
  have hκt0 : 0 ≤ κ * (1 / Am) := by positivity
  have hsq : (κ * (1 / Am)) ^ 2 ≤ (1 / 35 : ℝ) ^ 2 := pow_le_pow_left₀ hκt0 hκt 2
  have hgain : ∀ k : ℕ, b k + 1 / (Am * ((k : ℝ) + 1)) ≤ b (k + 1) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hδpos : 0 < 1 / (Am * ((k : ℝ) + 1)) := by positivity
    have hkδ : ((k : ℝ) + 1) * (1 / (Am * ((k : ℝ) + 1))) = 1 / Am := by
      field_simp
    have h1 : A' (b k) (2 ^ k * M) * (1 / (Am * ((k : ℝ) + 1))) ≤
        c * ((k : ℝ) + 1) * (1 / (Am * ((k : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right (hslope k) hδpos.le
    have e1 : c * ((k : ℝ) + 1) * (1 / (Am * ((k : ℝ) + 1))) = c * (1 / Am) := by
      rw [mul_assoc, hkδ]
    have e2 : κ ^ 2 * ((k : ℝ) + 1) ^ 2 / 2 * (1 / (Am * ((k : ℝ) + 1))) ^ 2 =
        (κ * (((k : ℝ) + 1) * (1 / (Am * ((k : ℝ) + 1))))) ^ 2 / 2 := by ring
    rw [e1] at h1
    have hstep : A' (b k) (2 ^ k * M) * (1 / (Am * ((k : ℝ) + 1))) +
        κ ^ 2 * ((k : ℝ) + 1) ^ 2 / 2 * (1 / (Am * ((k : ℝ) + 1))) ^ 2 ≤ 1 / 1200 := by
      rw [e2, hkδ]
      have hnum : (1 / 2400 : ℝ) + (1 / 35) ^ 2 / 2 ≤ 1 / 1200 := by norm_num
      linarith
    have htay := le_taylor_of_hasDerivAt_of_le (f := fun β : ℝ ↦ A β (2 ^ k * M))
      (f' := fun β : ℝ ↦ A' β (2 ^ k * M)) (f'' := fun β : ℝ ↦ A'' β (2 ^ k * M))
      hδpos.le (fun x hx ↦ hA k x hx.1) (fun x hx ↦ hA' k x hx.1) (hcurv k)
    have htay' : A (b k + 1 / (Am * ((k : ℝ) + 1))) (2 ^ k * M) ≤
        A (b k) (2 ^ k * M) + A' (b k) (2 ^ k * M) * (1 / (Am * ((k : ℝ) + 1))) +
          κ ^ 2 * ((k : ℝ) + 1) ^ 2 / 2 * (1 / (Am * ((k : ℝ) + 1))) ^ 2 := htay
    have hbar : A (b k) (2 ^ k * M) ≤ 1 / 80 := (hb k).1
    have h75 : A (b k + 1 / (Am * ((k : ℝ) + 1))) (2 ^ k * M) ≤ 1 / 75 := by linarith
    have h2 := hdoub _ _ h75
    have e : 2 * (2 ^ k * M) = 2 ^ (k + 1) * M := by ring
    rw [e] at h2
    exact (hb (k + 1)).2 h2
  have htel : ∀ k : ℕ, b 0 + ∑ j ∈ Finset.range k, 1 / (Am * ((j : ℝ) + 1)) ≤ b k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hgain n
      linarith
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop ht
  have hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, 1 / (Am * ((j : ℝ) + 1)))
      atTop atTop := by
    refine h2.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_mul_one_div]
  have htend : Tendsto b atTop atTop :=
    tendsto_atTop_mono htel (tendsto_atTop_add_const_left _ _ hdiv)
  intro B
  obtain ⟨k, hk⟩ := (htend.eventually_ge_atTop B).exists
  exact ⟨b k, hk, 2 ^ k * M, Nat.mul_pos (pow_pos two_pos k) hM, (hb k).1⟩

/-- **`MUV7d` (`unboundedCold_of_log_slope_at_bar_and_logSq_curvature`). COLD BOXES AT UNBOUNDED
    COUPLINGS FROM THE SLOPE AT THE BAR AND THE CURVATURE AHEAD OF IT.** For a compact connected
    simple Lie group, a base side `M > 0` and constants `c, κ > 0`, with `b_k` the last cold
    coupling of the side `2 ^ k M` and `A = max (2400 c) (35 κ)`: if at every rung `k` the slope
    of the comparison at `b_k` is at most `c (k + 1)` and its curvature is at most
    `κ² (k + 1)²` on `[b_k, b_k + 1 / (A (k + 1))]`, then cold boxes exist at unbounded
    couplings. The slope is asked at one coupling of each side. It is
    `unboundedCold_of_log_slope_and_logSq_curvature_of_doubling` at the comparison of the
    group. -/
theorem unboundedCold_of_log_slope_at_bar_and_logSq_curvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ)
    (hslope : ∀ k : ℕ,
      Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (2 ^ k * M) ≤
        c * ((k : ℝ) + 1))
    (hcurv : ∀ k : ℕ, ∀ x ∈ Set.Icc (lastColdOf G L (2 ^ k * M))
        (lastColdOf G L (2 ^ k * M) + 1 / (max (2400 * c) (35 * κ) * ((k : ℝ) + 1))),
      Klitys.defectCurvature L.carrier.wilsonPlaq x (2 ^ k * M) ≤ κ ^ 2 * ((k : ℝ) + 1) ^ 2) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_log_slope_and_logSq_curvature_of_doubling
    (A := swapDefect4D G L.carrier.wilsonPlaq)
    (A' := fun β N ↦ Klitys.defectSlope L.carrier.wilsonPlaq β N)
    (A'' := fun β N ↦ Klitys.defectCurvature L.carrier.wilsonPlaq β N)
    (Klitys.general_double_of_le_seventy_five G L) hM
    (b := fun k ↦ lastColdOf G L (2 ^ k * M))
    (fun k ↦ isGreatest_lastColdOf G L (Nat.mul_pos (pow_pos two_pos k) hM))
    (fun k _ hx ↦ Klitys.hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq
      (lt_of_lt_of_le (lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos k) hM)) hx)
      (Nat.mul_pos (pow_pos two_pos k) hM))
    (fun k x _ ↦ Klitys.hasDerivAt_defectSlope L.carrier.continuous_wilsonPlaq x (2 ^ k * M))
    hc hκ hslope hcurv

/-- **`MUV7e` (`unboundedCold_of_envelope_vorticityShift`). THE BAND FORM, IN THE VORTICITY
    SHIFT, WITH A CONTINUOUS ENVELOPE.** For a compact connected simple Lie group, a base side
    `M ≥ 2` and a continuous `F_env`: if at every rung `k` and every coupling `β` at or above
    the last cold coupling of the side `2 ^ k M` at which the comparison of that side is at
    most `1 / 75`, `β d / (4 c_K dim)` times the vorticity shift is at most
    `F_env β (k + 1)`, then cold boxes exist at unbounded couplings. It is root 701's
    `unboundedCold_of_continuous_envelope_linear_slopes` read through root 467's identity; it
    holds root 467's `unboundedCold_of_linear_vorticity_shift` at a constant envelope. -/
theorem unboundedCold_of_envelope_vorticityShift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 2 ≤ M) {F_env : ℝ → ℝ}
    (hF : Continuous F_env)
    (hvort : ∀ (k : ℕ) [NeZero (2 ^ k * M)] (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        vorticityShift L β (2 ^ k * M) ≤ F_env β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hMpos : 0 < M := by omega
  refine unboundedCold_of_continuous_envelope_linear_slopes G L hMpos hF fun k β hβ h75 ↦ ?_
  have h2k : 2 ≤ 2 ^ k * M :=
    calc 2 = 1 * 2 := by ring
      _ ≤ 2 ^ k * M := Nat.mul_le_mul (Nat.one_le_pow k 2 two_pos) hM
  have : NeZero (2 ^ k * M) := ⟨by omega⟩
  rw [defectSlope_eq_vorticityShift L h2k β]
  exact hvort k β hβ h75

/-- **`MUV7f` (`hasDerivAt_scaling_comparison_at_level`). THE SLOPE OF A COMPARISON THAT SCALES.**
    For a function `f` (a profile) and a function `a` of the coupling (a mass in units of the
    lattice), take the comparison `β ↦ f (N a(β))` of the side `N`. At a coupling `β` with
    `N a(β) = x` and `a(β) ≠ 0`, where `f` has the derivative `f'` at `x` and `a` the
    derivative `a'` at `β`, its derivative is `(x f') (a' / a(β))`: the derivative of the
    profile in the logarithm of its argument at the level `x`, which names no side, times the
    logarithmic derivative of the mass. At the sides whose boxes stand at one level the slope
    depends on the side only through the coupling. -/
theorem hasDerivAt_scaling_comparison_at_level {f a : ℝ → ℝ} {f' a' β x : ℝ} {N : ℕ}
    (hx : (N : ℝ) * a β = x) (hf : HasDerivAt f f' x) (ha : HasDerivAt a a' β)
    (ha0 : a β ≠ 0) :
    HasDerivAt (fun b : ℝ ↦ f ((N : ℝ) * a b)) (x * f' * (a' / a β)) β := by
  subst hx
  have h1 : HasDerivAt (fun b : ℝ ↦ (N : ℝ) * a b) ((N : ℝ) * a') β := ha.const_mul _
  refine (hf.comp β h1).congr_deriv ?_
  rw [mul_div_assoc', eq_div_iff ha0]
  ring

/-- **`MUV7f` (`scalingModelDefect`).** The comparison of a function `a` of the coupling (a mass
    in units of the lattice): `(1 / 80) exp (1 - N a(β))`, a function of the side times the
    mass. Root 1366's `asympFreeModelDefect c₁` is the case `a = twoLoopSpacing c₁`. -/
def scalingModelDefect (a : ℝ → ℝ) (β : ℝ) (N : ℕ) : ℝ :=
  (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * a β)

/-- **`MUV7f` (`scalingModelDefect_le_bar_iff`).** The box `(β, N)` of the model is cold exactly
    when `N a(β) ≥ 1`. -/
theorem scalingModelDefect_le_bar_iff (a : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    scalingModelDefect a β N ≤ 1 / 80 ↔ 1 ≤ (N : ℝ) * a β := by
  unfold scalingModelDefect
  constructor
  · intro h
    have h1 : Real.exp (1 - (N : ℝ) * a β) ≤ 1 := by linarith
    have h2 := Real.exp_le_one_iff.mp h1
    linarith
  · intro h
    have h1 : Real.exp (1 - (N : ℝ) * a β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

/-- **`MUV7f` (`hasDerivAt_scalingModelDefect`).** Where `a` has the derivative `a'`, the model
    has the derivative `-(N a')` times its value. -/
theorem hasDerivAt_scalingModelDefect {a : ℝ → ℝ} {a' β : ℝ} (ha : HasDerivAt a a' β) (N : ℕ) :
    HasDerivAt (fun b : ℝ ↦ scalingModelDefect a b N)
      (scalingModelDefect a β N * (-((N : ℝ) * a'))) β := by
  unfold scalingModelDefect
  have h1 : HasDerivAt (fun b : ℝ ↦ 1 - (N : ℝ) * a b) (-((N : ℝ) * a')) β :=
    (ha.const_mul (N : ℝ)).const_sub 1
  exact ((h1.exp).const_mul (1 / 80 : ℝ)).congr_deriv (by ring)

/-- **`MUV7f` (`hasDerivAt_scalingModelDefect_at_bar`). THE SLOPE OF THE MODEL AT THE BAR IS THE
    LOGARITHMIC DERIVATIVE OF THE MASS.** At a box on the bar, `N a(β) = 1`, the derivative of
    the model in the coupling is `(1 / 80) (-a' / a(β))`. -/
theorem hasDerivAt_scalingModelDefect_at_bar {a : ℝ → ℝ} {a' β : ℝ} (ha : HasDerivAt a a' β)
    {N : ℕ} (hbar : (N : ℝ) * a β = 1) :
    HasDerivAt (fun b : ℝ ↦ scalingModelDefect a b N) ((1 / 80 : ℝ) * (-a' / a β)) β := by
  have ha0 : a β ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hbar
    exact zero_ne_one hbar
  have hNe : (N : ℝ) = 1 / a β := eq_div_of_mul_eq ha0 hbar
  have hval : scalingModelDefect a β N = 1 / 80 := by
    unfold scalingModelDefect
    rw [hbar, sub_self, Real.exp_zero, mul_one]
  refine (hasDerivAt_scalingModelDefect ha N).congr_deriv ?_
  rw [hval, hNe]
  ring

/-- **`MUV7g` (`hasDerivAt_twoLoopSpacing`).** For `c₁ > 0` and `y > 0` the two-loop spacing
    `(y / c₁) ^ (51 / 121) exp (-y / c₁)` of root 1366 has the derivative
    `((51 / 121) / y - 1 / c₁)` times its value. -/
theorem hasDerivAt_twoLoopSpacing {c₁ y : ℝ} (hc₁ : 0 < c₁) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ t)
      (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y *
        ((51 / 121 : ℝ) / y - 1 / c₁)) y := by
  change HasDerivAt (fun t : ℝ ↦ (t / c₁) ^ (51 / 121 : ℝ) * Real.exp (-t / c₁))
    ((y / c₁) ^ (51 / 121 : ℝ) * Real.exp (-y / c₁) * ((51 / 121 : ℝ) / y - 1 / c₁)) y
  have hpos : 0 < y / c₁ := div_pos hy hc₁
  have hq : HasDerivAt (fun t : ℝ ↦ t / c₁) (1 / c₁) y := (hasDerivAt_id' y).div_const c₁
  have h1 : HasDerivAt (fun t : ℝ ↦ (t / c₁) ^ (51 / 121 : ℝ))
      (1 / c₁ * (51 / 121 : ℝ) * (y / c₁) ^ ((51 / 121 : ℝ) - 1)) y :=
    hq.rpow_const (Or.inl hpos.ne')
  have hneg : HasDerivAt (fun t : ℝ ↦ -t / c₁) (-1 / c₁) y :=
    ((hasDerivAt_id' y).neg).div_const c₁
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / c₁))
      (Real.exp (-y / c₁) * (-1 / c₁)) y := hneg.exp
  refine (h1.mul h2).congr_deriv ?_
  have hrp : (y / c₁) ^ ((51 / 121 : ℝ) - 1) = (y / c₁) ^ (51 / 121 : ℝ) / (y / c₁) :=
    Real.rpow_sub_one hpos.ne' _
  rw [hrp]
  have hy0 : y ≠ 0 := hy.ne'
  have hc0 : c₁ ≠ 0 := hc₁.ne'
  generalize (y / c₁) ^ (51 / 121 : ℝ) = R
  generalize Real.exp (-y / c₁) = E
  field_simp
  ring

/-- **`MUV7g` (`asympFreeModel_slope_at_bar_and_on_the_band`). THE FIRST CONTROL: FOR THE MODEL
    OF ROOT 1366 THE SLOPE IS BOUNDED ON THE BAND, AT EVERY SIDE.** For `c₁ > 0`, a coupling
    `y > 0` and a side `N`, with `x = N twoLoopSpacing c₁ y`: the model
    `asympFreeModelDefect c₁` has at `y` the derivative
    `asympFreeModelDefect c₁ y N * x * (1 / c₁ - (51 / 121) / y)`; at a box on the bar
    (`x = 1`) this is `(1 / 80) (1 / c₁ - (51 / 121) / y)`; and at every box with `x ≤ 1`
    whose reading is at most `1 / 75` it is at most `1 / (75 c₁)`, a bound free of the side. -/
theorem asympFreeModel_slope_at_bar_and_on_the_band {c₁ y : ℝ} (hc₁ : 0 < c₁) (hy : 0 < y)
    (N : ℕ) :
    HasDerivAt
        (fun b : ℝ ↦ Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ b N)
        (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N *
          ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y) *
          (1 / c₁ - (51 / 121 : ℝ) / y)) y ∧
      ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y = 1 →
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N *
            ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y) *
            (1 / c₁ - (51 / 121 : ℝ) / y) =
          (1 / 80 : ℝ) * (1 / c₁ - (51 / 121 : ℝ) / y)) ∧
      ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y ≤ 1 →
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N ≤ 1 / 75 →
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N *
            ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y) *
            (1 / c₁ - (51 / 121 : ℝ) / y) ≤ 1 / (75 * c₁)) := by
  have hmodel : ∀ b : ℝ,
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ b N =
        scalingModelDefect
          (fun t : ℝ ↦ Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ t) b N :=
    fun _ ↦ rfl
  have hsp_pos : 0 < Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y := by
    change 0 < (y / c₁) ^ (51 / 121 : ℝ) * Real.exp (-y / c₁)
    exact mul_pos (Real.rpow_pos_of_pos (div_pos hy hc₁) _) (Real.exp_pos _)
  have hA_pos : 0 < Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N := by
    change 0 < (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) *
      Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y)
    positivity
  refine ⟨?_, fun hbar ↦ ?_, fun hx1 hA ↦ ?_⟩
  · have h := hasDerivAt_scalingModelDefect (hasDerivAt_twoLoopSpacing hc₁ hy) N
    have hfun : (fun b : ℝ ↦
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ b N) =
        fun b : ℝ ↦ scalingModelDefect
          (fun t : ℝ ↦ Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ t) b N :=
      funext hmodel
    rw [hfun, hmodel y]
    exact h.congr_deriv (by ring)
  · have hval : Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N =
        1 / 80 := by
      change (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) *
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y) = 1 / 80
      rw [hbar, sub_self, Real.exp_zero, mul_one]
    rw [hval, hbar, mul_one]
  · have hx0 : 0 ≤ (N : ℝ) *
        Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y :=
      mul_nonneg (Nat.cast_nonneg N) hsp_pos.le
    have hinv : 0 < 1 / c₁ := one_div_pos.mpr hc₁
    have hu : 1 / c₁ - (51 / 121 : ℝ) / y ≤ 1 / c₁ := by
      have : 0 < (51 / 121 : ℝ) / y := by positivity
      linarith
    calc Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N *
          ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y) *
          (1 / c₁ - (51 / 121 : ℝ) / y)
        ≤ Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N *
          ((N : ℝ) * Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁ y) *
          (1 / c₁) := mul_le_mul_of_nonneg_left hu (mul_nonneg hA_pos.le hx0)
      _ ≤ Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁ y N * 1 *
          (1 / c₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 hA_pos.le) hinv.le
      _ ≤ 1 / 75 * 1 * (1 / c₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA zero_le_one) hinv.le
      _ = 1 / (75 * c₁) := by ring

/-- **`MUV7g` (`unboundedCold_asympFreeModel`).** For `c₁ > 0` the model of root 1366 has cold
    boxes at unbounded couplings (its cold orbit, root 1366). -/
theorem unboundedCold_asympFreeModel {c₁ : ℝ} (hc₁ : 0 < c₁) :
    UnboundedCold (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.asympFreeModelDefect c₁) := by
  obtain ⟨M, hM, hcold⟩ :=
    Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.existsColdOrbit_asymptotically_free_model
      hc₁ (x := 1) one_pos
  intro B
  obtain ⟨y, hy, N, hN, hA⟩ :=
    Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.unboundedCold_of_coldAlongTheOrbit
      hc₁ one_pos hM hcold B
  exact ⟨y, hy, N, hN, hA⟩

/-- **`MUV7h` (`criticalModelDefect`).** The comparison of a mass that vanishes linearly at a
    coupling `β_c`: `(1 / 80) exp (1 - N max (β_c - β) 0)`. -/
def criticalModelDefect (βc β : ℝ) (N : ℕ) : ℝ :=
  scalingModelDefect (fun b : ℝ ↦ max (βc - b) 0) β N

/-- **`MUV7h` (`criticalModelDefect_le_bar_iff`).** For `N > 0` the box `(β, N)` of the model is
    cold exactly when `β ≤ β_c - 1 / N`. -/
theorem criticalModelDefect_le_bar_iff (βc β : ℝ) {N : ℕ} (hN : 0 < N) :
    criticalModelDefect βc β N ≤ 1 / 80 ↔ β ≤ βc - 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold criticalModelDefect
  rw [scalingModelDefect_le_bar_iff]
  change 1 ≤ (N : ℝ) * max (βc - β) 0 ↔ β ≤ βc - 1 / (N : ℝ)
  constructor
  · intro h
    by_cases hle : βc - β ≤ 0
    · rw [max_eq_right hle, mul_zero] at h
      linarith
    · rw [max_eq_left (not_le.mp hle).le] at h
      have h1 : 1 / (N : ℝ) ≤ βc - β := by
        rw [div_le_iff₀ hNr]
        linarith
      linarith
  · intro h
    have h1 : 1 / (N : ℝ) ≤ βc - β := by linarith
    have h2 : 1 ≤ (βc - β) * (N : ℝ) := (div_le_iff₀ hNr).mp h1
    have h3 : (N : ℝ) * (βc - β) ≤ (N : ℝ) * max (βc - β) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hNr.le
    linarith

/-- **`MUV7h` (`criticalModel_isGreatest_cold`).** For `N > 0` the last cold coupling of the
    side `N` of the model is `β_c - 1 / N`. -/
theorem criticalModel_isGreatest_cold (βc : ℝ) {N : ℕ} (hN : 0 < N) :
    IsGreatest {β : ℝ | criticalModelDefect βc β N ≤ 1 / 80} (βc - 1 / (N : ℝ)) :=
  ⟨(criticalModelDefect_le_bar_iff βc _ hN).mpr le_rfl,
    fun β hβ ↦ (criticalModelDefect_le_bar_iff βc β hN).mp hβ⟩

/-- **`MUV7h` (`not_unboundedCold_criticalModel`).** The model has no cold box at a coupling at
    or above `β_c`: it has no cold boxes at unbounded couplings. -/
theorem not_unboundedCold_criticalModel (βc : ℝ) :
    ¬ UnboundedCold (criticalModelDefect βc) := by
  intro h
  obtain ⟨β, hβ, N, hN, hcold⟩ := h βc
  have h1 := (criticalModelDefect_le_bar_iff βc β hN).mp hcold
  have h2 : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  linarith

/-- **`MUV7h` (`hasDerivAt_criticalModel_at_lastCold`). THE SECOND CONTROL: THE SLOPE AT THE LAST
    COLD COUPLING IS THE FIRST POWER OF THE SIDE.** For `N > 0` the model has at its last cold
    coupling `β_c - 1 / N` of the side `N` the derivative `N / 80`. -/
theorem hasDerivAt_criticalModel_at_lastCold (βc : ℝ) {N : ℕ} (hN : 0 < N) :
    HasDerivAt (fun b : ℝ ↦ criticalModelDefect βc b N) ((N : ℝ) / 80)
      (βc - 1 / (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNr
  have hlt : βc - 1 / (N : ℝ) < βc := by linarith
  have ha : HasDerivAt (fun b : ℝ ↦ max (βc - b) 0) (-1) (βc - 1 / (N : ℝ)) := by
    have h1 : HasDerivAt (fun b : ℝ ↦ βc - b) (-1) (βc - 1 / (N : ℝ)) :=
      (hasDerivAt_id' (βc - 1 / (N : ℝ))).const_sub βc
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with b hb
    exact max_eq_left (by linarith)
  have hval : scalingModelDefect (fun b : ℝ ↦ max (βc - b) 0) (βc - 1 / (N : ℝ)) N =
      1 / 80 := by
    have e : max (βc - (βc - 1 / (N : ℝ))) 0 = 1 / (N : ℝ) := by
      rw [max_eq_left (by linarith)]
      ring
    change (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * max (βc - (βc - 1 / (N : ℝ))) 0) = 1 / 80
    rw [e, mul_one_div_cancel hNr.ne', sub_self, Real.exp_zero, mul_one]
  refine (hasDerivAt_scalingModelDefect ha N).congr_deriv ?_
  rw [hval]
  ring

/-- **`MUV7h` (`criticalModel_reciprocal_slopes_le`).** For a base side `M > 0` the reciprocals
    of the slopes `2 ^ k M / 80` of the model at the last cold couplings of the sides
    `2 ^ k M` have partial sums at most `160 / M`. -/
theorem criticalModel_reciprocal_slopes_le {M : ℕ} (hM : 0 < M) (m : ℕ) :
    ∑ k ∈ Finset.range m, 1 / (((2 ^ k * M : ℕ) : ℝ) / 80) ≤ 160 / (M : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm : ∀ k : ℕ, 1 / (((2 ^ k * M : ℕ) : ℝ) / 80) = 80 / (M : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    rw [_root_.one_div_pow]
    field_simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  calc 80 / (M : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k
      ≤ 80 / (M : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) (by positivity)
    _ = 160 / (M : ℝ) := by ring

/-- **`MUV7i` (`HotFrom`). A PHASE BOUNDARY AT OR BELOW `β_c`.** `HotFrom A β_c`: the box of
    every side `N > 0` is hot, `A β N > 1 / 80`, at every coupling `β ≥ β_c`. In this section a
    function `A` of the coupling and the side has a phase boundary when `HotFrom A β_c` holds at
    some `β_c`. -/
def HotFrom (A : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N → 1 / 80 < A β N

/-- **`MUV7i` (`not_unboundedCold_of_hotFrom`).** A function with a phase boundary has no cold
    boxes at unbounded couplings. -/
theorem not_unboundedCold_of_hotFrom {A : ℝ → ℕ → ℝ} {βc : ℝ} (h : HotFrom A βc) :
    ¬ UnboundedCold A := by
  intro hU
  obtain ⟨β, hβ, N, hN, hcold⟩ := hU βc
  exact absurd hcold (not_le.mpr (h β hβ N hN))

/-- **`MUV7i` (`exists_hotFrom_iff_not_unboundedCold`). A PHASE BOUNDARY IS THE FAILURE OF COLD
    BOXES AT UNBOUNDED COUPLINGS.** For every function `A` of the coupling and the side:
    `HotFrom A β_c` holds at some `β_c` exactly when `A` has no cold boxes at unbounded couplings.
    For the comparison of a compact connected simple Lie group with no cold boxes at unbounded
    couplings, root 701's `sharp_critical_coupling_of_not_unboundedCold` gives such a `β_c` that
    is the limit of the last cold couplings of the sides `2 ^ k M`, with cold boxes at couplings
    below it as close to it as asked. -/
theorem exists_hotFrom_iff_not_unboundedCold (A : ℝ → ℕ → ℝ) :
    (∃ βc : ℝ, HotFrom A βc) ↔ ¬ UnboundedCold A := by
  constructor
  · rintro ⟨βc, h⟩
    exact not_unboundedCold_of_hotFrom h
  · intro hnot
    have hnot' : ¬ ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ A β N ≤ 1 / 80 := hnot
    obtain ⟨B, hB⟩ := not_forall.mp hnot'
    refine ⟨B, fun β hβ N hN ↦ ?_⟩
    by_contra hle
    exact hB ⟨β, hβ, N, hN, not_lt.mp hle⟩

/-- **`MUV7i` (`exists_isGreatest_cold_of_hotFrom`). BELOW A PHASE BOUNDARY EVERY SIDE WITH A COLD
    BOX HAS A LAST COLD COUPLING.** For a function `A` with `HotFrom A β_c` and a side `N > 0` at
    which `A` is continuous in the coupling and cold at some coupling: there is a greatest
    coupling at which the box of the side `N` is cold, and it is below `β_c`. -/
theorem exists_isGreatest_cold_of_hotFrom {A : ℝ → ℕ → ℝ} {βc : ℝ} (hpb : HotFrom A βc) {N : ℕ}
    (hN : 0 < N) (hcont : Continuous fun β : ℝ ↦ A β N) {β₀ : ℝ} (h0 : A β₀ N ≤ 1 / 80) :
    ∃ b : ℝ, IsGreatest {β : ℝ | A β N ≤ 1 / 80} b ∧ b < βc := by
  have hclosed : IsClosed {β : ℝ | A β N ≤ 1 / 80} := isClosed_le hcont continuous_const
  have hlt : ∀ β : ℝ, A β N ≤ 1 / 80 → β < βc := by
    intro β hβ
    by_contra hge
    have h1 := hpb β (not_lt.mp hge) N hN
    linarith
  have hbdd : BddAbove {β : ℝ | A β N ≤ 1 / 80} := ⟨βc, fun β hβ ↦ (hlt β hβ).le⟩
  have hmem : sSup {β : ℝ | A β N ≤ 1 / 80} ∈ {β : ℝ | A β N ≤ 1 / 80} :=
    hclosed.csSup_mem ⟨β₀, h0⟩ hbdd
  exact ⟨sSup {β : ℝ | A β N ≤ 1 / 80}, ⟨hmem, fun β hβ ↦ le_csSup hbdd hβ⟩, hlt _ hmem⟩

/-- **`MUV7i` (`lastColdOf_lt_of_hotFrom`).** For a compact connected simple Lie group with
    `HotFrom` at `β_c`, the last cold coupling of every side `N > 0` is below `β_c`. -/
theorem lastColdOf_lt_of_hotFrom
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {βc : ℝ}
    (hpb : HotFrom (swapDefect4D G L.carrier.wilsonPlaq) βc) : lastColdOf G L N < βc := by
  by_contra hge
  have h1 := hpb (lastColdOf G L N) (not_lt.mp hge) N hN
  have h2 := lastColdOf_bar G L hN
  linarith

/-- **`MUV7i` (`lastColdOf_add_sum_gains_lt_of_hotFrom`). WHAT FINITELY MANY DOUBLINGS SAY OF A
    PHASE BOUNDARY.** For a compact connected simple Lie group, a base side `M > 0` and `n` doublings
    with the bounds of `lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature` at the rungs `k < n`
    (a curvature at most `K k` on `[b_k, b_k + δ k]`, `δ k ≥ 0`, and a slope `s_k` at `b_k` with
    `s_k δ k + (K k / 2) (δ k)² ≤ 1 / 1200`): every `β_c` with `HotFrom` at `β_c` is above
    `b_0 + δ 0 + ... + δ (n - 1)`. -/
theorem lastColdOf_add_sum_gains_lt_of_hotFrom
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (n : ℕ) {K δ : ℕ → ℝ}
    (hδ : ∀ k < n, 0 ≤ δ k)
    (hcurv : ∀ k < n, ∀ x ∈ Set.Icc (lastColdOf G L (2 ^ k * M))
        (lastColdOf G L (2 ^ k * M) + δ k),
      Klitys.defectCurvature L.carrier.wilsonPlaq x (2 ^ k * M) ≤ K k)
    (hgain : ∀ k < n,
      Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (2 ^ k * M) * δ k +
        K k / 2 * δ k ^ 2 ≤ 1 / 1200)
    {βc : ℝ} (hpb : HotFrom (swapDefect4D G L.carrier.wilsonPlaq) βc) :
    lastColdOf G L M + ∑ k ∈ Finset.range n, δ k < βc :=
  lt_of_le_of_lt (lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature L hM n hδ hcurv hgain)
    (lastColdOf_lt_of_hotFrom G L (Nat.mul_pos (pow_pos two_pos n) hM) hpb)

/-- **`MUV7i` (`lastColdOf_test_ladders_lt_of_hotFrom`). THE SIDES `2, 4, 8` AND `3, 6` AGAINST A
    PHASE BOUNDARY.** For a compact connected simple Lie group, with `b_N` the last cold coupling
    of the side `N` and the bounds of `lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature`
    at the sides `2, 4, 3`: every `β_c` with `HotFrom` at `β_c` is above `b_2 + δ_2 + δ_4` and
    above `b_3 + δ_3`. -/
theorem lastColdOf_test_ladders_lt_of_hotFrom
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {K₂ K₄ K₃ δ₂ δ₄ δ₃ : ℝ}
    (hδ₂ : 0 ≤ δ₂) (hδ₄ : 0 ≤ δ₄) (hδ₃ : 0 ≤ δ₃)
    (hc₂ : ∀ x ∈ Set.Icc (lastColdOf G L 2) (lastColdOf G L 2 + δ₂),
      Klitys.defectCurvature L.carrier.wilsonPlaq x 2 ≤ K₂)
    (hc₄ : ∀ x ∈ Set.Icc (lastColdOf G L 4) (lastColdOf G L 4 + δ₄),
      Klitys.defectCurvature L.carrier.wilsonPlaq x 4 ≤ K₄)
    (hc₃ : ∀ x ∈ Set.Icc (lastColdOf G L 3) (lastColdOf G L 3 + δ₃),
      Klitys.defectCurvature L.carrier.wilsonPlaq x 3 ≤ K₃)
    (hg₂ : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L 2) 2 * δ₂ +
      K₂ / 2 * δ₂ ^ 2 ≤ 1 / 1200)
    (hg₄ : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L 4) 4 * δ₄ +
      K₄ / 2 * δ₄ ^ 2 ≤ 1 / 1200)
    (hg₃ : Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L 3) 3 * δ₃ +
      K₃ / 2 * δ₃ ^ 2 ≤ 1 / 1200)
    {βc : ℝ} (hpb : HotFrom (swapDefect4D G L.carrier.wilsonPlaq) βc) :
    lastColdOf G L 2 + δ₂ + δ₄ < βc ∧ lastColdOf G L 3 + δ₃ < βc := by
  obtain ⟨h8, h6⟩ := lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature L hδ₂ hδ₄ hδ₃
    hc₂ hc₄ hc₃ hg₂ hg₄ hg₃
  exact ⟨lt_of_le_of_lt h8 (lastColdOf_lt_of_hotFrom G L (by norm_num) hpb),
    lt_of_le_of_lt h6 (lastColdOf_lt_of_hotFrom G L (by norm_num) hpb)⟩

/-- **`MUV7j` (`frequently_slope_or_curvature_gt_of_hotFrom`). WITH A PHASE BOUNDARY THE BOUND OF
    THE SLOPE AT THE BAR OR THE BOUND OF THE CURVATURE FAILS AT INFINITELY MANY RUNGS.** For a
    function `A` with the doubling law at the bar `1 / 75`, a base side `M > 0`, the greatest cold
    couplings `b_k` of the sides `2 ^ k M` and the two derivatives at or above them, as in
    `unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`: if `HotFrom A β_c` holds at
    some `β_c`, then for every `c, κ > 0`, at infinitely many rungs `k`, the slope at `b_k` is
    above `c (k + 1)` or `A''` is above `κ² (k + 1)²` somewhere on
    `[b_k, b_k + 1 / (max (2400 c) (35 κ) (k + 1))]`. It is the statement named above, read at
    the base side `2 ^ k₀ M` with the constants `c (k₀ + 1)` and `κ (k₀ + 1)`, at every `k₀`. -/
theorem frequently_slope_or_curvature_gt_of_hotFrom
    {A A' A'' : ℝ → ℕ → ℝ}
    (hdoub : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 75 → A β (2 * N) ≤ 1 / 80)
    {M : ℕ} (hM : 0 < M) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, IsGreatest {β : ℝ | A β (2 ^ k * M) ≤ 1 / 80} (b k))
    (hA : ∀ (k : ℕ) (x : ℝ), b k ≤ x →
      HasDerivAt (fun β : ℝ ↦ A β (2 ^ k * M)) (A' x (2 ^ k * M)) x)
    (hA' : ∀ (k : ℕ) (x : ℝ), b k ≤ x →
      HasDerivAt (fun β : ℝ ↦ A' β (2 ^ k * M)) (A'' x (2 ^ k * M)) x)
    {βc : ℝ} (hpb : HotFrom A βc) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) < A' (b k) (2 ^ k * M) ∨
      ∃ x ∈ Set.Icc (b k) (b k + 1 / (max (2400 * c) (35 * κ) * ((k : ℝ) + 1))),
        κ ^ 2 * ((k : ℝ) + 1) ^ 2 < A'' x (2 ^ k * M) := by
  by_contra hfr
  rw [Filter.not_frequently] at hfr
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hfr
  have ht : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
  have hshift : ∀ j : ℕ, 2 ^ j * (2 ^ k₀ * M) = 2 ^ (j + k₀) * M := fun j ↦ by
    rw [pow_add]; ring
  have hjk : ∀ j : ℕ, ((j + k₀ : ℕ) : ℝ) + 1 ≤ ((k₀ : ℝ) + 1) * ((j : ℝ) + 1) := fun j ↦ by
    have h0 : (0 : ℝ) ≤ (j : ℝ) * (k₀ : ℝ) := mul_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg k₀)
    have e : ((k₀ : ℝ) + 1) * ((j : ℝ) + 1) = ((j + k₀ : ℕ) : ℝ) + 1 + (j : ℝ) * (k₀ : ℝ) := by
      push_cast
      ring
    rw [e]
    linarith
  have hjk0 : ∀ j : ℕ, (0 : ℝ) ≤ ((j + k₀ : ℕ) : ℝ) + 1 := fun j ↦ by positivity
  have hgood : ∀ j : ℕ,
      A' (b (j + k₀)) (2 ^ (j + k₀) * M) ≤ c * (((j + k₀ : ℕ) : ℝ) + 1) ∧
      ∀ x ∈ Set.Icc (b (j + k₀))
          (b (j + k₀) + 1 / (max (2400 * c) (35 * κ) * (((j + k₀ : ℕ) : ℝ) + 1))),
        A'' x (2 ^ (j + k₀) * M) ≤ κ ^ 2 * (((j + k₀ : ℕ) : ℝ) + 1) ^ 2 := by
    intro j
    have h := not_or.mp (hk₀ (j + k₀) (Nat.le_add_left k₀ j))
    exact ⟨not_lt.mp h.1, fun x hx ↦ not_lt.mp fun hlt ↦ h.2 ⟨x, hx, hlt⟩⟩
  have hAm : 0 < max (2400 * c) (35 * κ) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hmax : max (2400 * (c * ((k₀ : ℝ) + 1))) (35 * (κ * ((k₀ : ℝ) + 1))) =
      ((k₀ : ℝ) + 1) * max (2400 * c) (35 * κ) := by
    have e1 : 2400 * (c * ((k₀ : ℝ) + 1)) = ((k₀ : ℝ) + 1) * (2400 * c) := by ring
    have e2 : 35 * (κ * ((k₀ : ℝ) + 1)) = ((k₀ : ℝ) + 1) * (35 * κ) := by ring
    rw [e1, e2, mul_max_of_nonneg _ _ ht.le]
  refine not_unboundedCold_of_hotFrom hpb
    (unboundedCold_of_log_slope_and_logSq_curvature_of_doubling (A' := A') (A'' := A'') hdoub
      (Nat.mul_pos (pow_pos two_pos k₀) hM) (b := fun j ↦ b (j + k₀))
      (fun j ↦ by rw [hshift j]; exact hb (j + k₀))
      (fun j x hx ↦ by rw [hshift j]; exact hA (j + k₀) x hx)
      (fun j x hx ↦ by rw [hshift j]; exact hA' (j + k₀) x hx)
      (mul_pos hc ht) (mul_pos hκ ht) (fun j ↦ ?_) (fun j x hx ↦ ?_))
  · rw [hshift j]
    calc A' (b (j + k₀)) (2 ^ (j + k₀) * M) ≤ c * (((j + k₀ : ℕ) : ℝ) + 1) := (hgood j).1
      _ ≤ c * (((k₀ : ℝ) + 1) * ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hjk j) hc.le
      _ = c * ((k₀ : ℝ) + 1) * ((j : ℝ) + 1) := by ring
  · rw [hshift j]
    rw [hmax] at hx
    have hx1 : b (j + k₀) ≤ x := hx.1
    have hx2 : x ≤ b (j + k₀) +
        1 / (((k₀ : ℝ) + 1) * max (2400 * c) (35 * κ) * ((j : ℝ) + 1)) := hx.2
    have hwin : 1 / (((k₀ : ℝ) + 1) * max (2400 * c) (35 * κ) * ((j : ℝ) + 1)) ≤
        1 / (max (2400 * c) (35 * κ) * (((j + k₀ : ℕ) : ℝ) + 1)) := by
      apply one_div_le_one_div_of_le (mul_pos hAm (by positivity))
      calc max (2400 * c) (35 * κ) * (((j + k₀ : ℕ) : ℝ) + 1)
          ≤ max (2400 * c) (35 * κ) * (((k₀ : ℝ) + 1) * ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hjk j) hAm.le
        _ = ((k₀ : ℝ) + 1) * max (2400 * c) (35 * κ) * ((j : ℝ) + 1) := by ring
    have hx' : x ∈ Set.Icc (b (j + k₀))
        (b (j + k₀) + 1 / (max (2400 * c) (35 * κ) * (((j + k₀ : ℕ) : ℝ) + 1))) :=
      ⟨hx1, by linarith⟩
    calc A'' x (2 ^ (j + k₀) * M) ≤ κ ^ 2 * (((j + k₀ : ℕ) : ℝ) + 1) ^ 2 := (hgood j).2 x hx'
      _ ≤ κ ^ 2 * (((k₀ : ℝ) + 1) * ((j : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hjk0 j) (hjk j) 2) (sq_nonneg κ)
      _ = (κ * ((k₀ : ℝ) + 1)) ^ 2 * ((j : ℝ) + 1) ^ 2 := by ring

/-- A continuous function that is below `1 / 80` at `0` has its greatest coupling at or below
    `1 / 80` above `0`. -/
private lemma pos_of_isGreatest_cold {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 < 1 / 80)
    {b : ℝ} (hb : IsGreatest {β : ℝ | f β ≤ 1 / 80} b) : 0 < b := by
  have hopen : IsOpen {β : ℝ | f β < 1 / 80} := isOpen_lt hf continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hcold : f (ε / 2) < 1 / 80 := hball hin
  have hle : ε / 2 ≤ b := hb.2 hcold.le
  linarith

/-- **`MUV7j` (`swapDefect4D_frequently_slope_or_curvature_gt_of_hotFrom`). THE SAME FOR THE
    COMPARISON OF EVERY COMPACT GROUP.** For every compact group and every continuous unitary
    representation `R`, with the plaquette function `Re tr R`, and a base side `M > 0`: if the
    comparison has `HotFrom` at some `β_c`, then every side `2 ^ k M` has a greatest coupling
    `b_k` at which its box is cold, and for every `c, κ > 0`, at infinitely many rungs `k`, the
    slope at `b_k` is above `c (k + 1)` or the curvature is above `κ² (k + 1)²` somewhere on
    `[b_k, b_k + 1 / (max (2400 c) (35 κ) (k + 1))]`. The statement asks nothing of the group
    beyond the standing instances: it holds for a commutative group as for a simple one. -/
theorem swapDefect4D_frequently_slope_or_curvature_gt_of_hotFrom
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {M : ℕ} (hM : 0 < M)
    {βc : ℝ} (hpb : HotFrom (swapDefect4D G (charPlaq G R)) βc) {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) :
    ∃ b : ℕ → ℝ,
      (∀ k : ℕ,
        IsGreatest {β : ℝ | swapDefect4D G (charPlaq G R) β (2 ^ k * M) ≤ 1 / 80} (b k)) ∧
      ∃ᶠ k : ℕ in atTop,
        c * ((k : ℝ) + 1) < Klitys.defectSlope (charPlaq G R) (b k) (2 ^ k * M) ∨
        ∃ x ∈ Set.Icc (b k) (b k + 1 / (max (2400 * c) (35 * κ) * ((k : ℝ) + 1))),
          κ ^ 2 * ((k : ℝ) + 1) ^ 2 <
            Klitys.defectCurvature (charPlaq G R) x (2 ^ k * M) := by
  have hNpos : ∀ k : ℕ, 0 < 2 ^ k * M := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
  have hzero : ∀ k : ℕ, swapDefect4D G (charPlaq G R) 0 (2 ^ k * M) < 1 / 80 := fun k ↦ by
    rw [swapDefect4D_beta_zero]
    norm_num
  have hex : ∀ k : ℕ, ∃ b : ℝ,
      IsGreatest {β : ℝ | swapDefect4D G (charPlaq G R) β (2 ^ k * M) ≤ 1 / 80} b ∧ b < βc :=
    fun k ↦ exists_isGreatest_cold_of_hotFrom hpb (hNpos k)
      (Aperanton.Psychrotes.continuous_swapDefect4D_charPlaq R (2 ^ k * M)) (hzero k).le
  choose b hb using hex
  have hpos : ∀ k : ℕ, 0 < b k := fun k ↦
    pos_of_isGreatest_cold (Aperanton.Psychrotes.continuous_swapDefect4D_charPlaq R (2 ^ k * M))
      (hzero k) (hb k).1
  exact ⟨b, fun k ↦ (hb k).1, frequently_slope_or_curvature_gt_of_hotFrom
    (A := swapDefect4D G (charPlaq G R))
    (A' := fun β N ↦ Klitys.defectSlope (charPlaq G R) β N)
    (A'' := fun β N ↦ Klitys.defectCurvature (charPlaq G R) β N)
    (Klitys.swapDefect4D_double_of_le_seventy_five G R) hM (fun k ↦ (hb k).1)
    (fun k _ hx ↦ Klitys.hasDerivAt_swapDefect4D (continuous_charPlaq G R)
      (lt_of_lt_of_le (hpos k) hx) (hNpos k))
    (fun k x _ ↦ Klitys.hasDerivAt_defectSlope (continuous_charPlaq G R) x (2 ^ k * M))
    hpb hc hκ⟩

/-- **`MUV7j` (`lastColdOf_frequently_slope_or_curvature_gt_of_hotFrom`). THE SAME AT THE LAST
    COLD COUPLINGS OF A SIMPLE GROUP.** For a compact connected simple Lie group whose comparison
    has `HotFrom` at some `β_c`, and a base side `M > 0`: for every `c, κ > 0`, at infinitely
    many rungs `k` a hypothesis of `unboundedCold_of_log_slope_at_bar_and_logSq_curvature` fails
    at the rung `k`: the slope at the last cold coupling `b_k` of the side `2 ^ k M` is above
    `c (k + 1)`, or the curvature is above `κ² (k + 1)²` somewhere on
    `[b_k, b_k + 1 / (max (2400 c) (35 κ) (k + 1))]`. -/
theorem lastColdOf_frequently_slope_or_curvature_gt_of_hotFrom
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {βc : ℝ}
    (hpb : HotFrom (swapDefect4D G L.carrier.wilsonPlaq) βc) {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) :
    ∃ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) <
        Klitys.defectSlope L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (2 ^ k * M) ∨
      ∃ x ∈ Set.Icc (lastColdOf G L (2 ^ k * M))
          (lastColdOf G L (2 ^ k * M) + 1 / (max (2400 * c) (35 * κ) * ((k : ℝ) + 1))),
        κ ^ 2 * ((k : ℝ) + 1) ^ 2 < Klitys.defectCurvature L.carrier.wilsonPlaq x (2 ^ k * M) :=
  frequently_slope_or_curvature_gt_of_hotFrom
    (A := swapDefect4D G L.carrier.wilsonPlaq)
    (A' := fun β N ↦ Klitys.defectSlope L.carrier.wilsonPlaq β N)
    (A'' := fun β N ↦ Klitys.defectCurvature L.carrier.wilsonPlaq β N)
    (Klitys.general_double_of_le_seventy_five G L) hM
    (b := fun k ↦ lastColdOf G L (2 ^ k * M))
    (fun k ↦ isGreatest_lastColdOf G L (Nat.mul_pos (pow_pos two_pos k) hM))
    (fun k _ hx ↦ Klitys.hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq
      (lt_of_lt_of_le (lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos k) hM)) hx)
      (Nat.mul_pos (pow_pos two_pos k) hM))
    (fun k x _ ↦ Klitys.hasDerivAt_defectSlope L.carrier.continuous_wilsonPlaq x (2 ^ k * M))
    hpb hc hκ

/-- **`MUV7k` (`frequently_band_slope_gt_envelope_of_hotFrom`). WITH A PHASE BOUNDARY THE BAND
    FORM FAILS AT INFINITELY MANY RUNGS.** For a compact connected simple Lie group whose
    comparison has `HotFrom` at some `β_c`, a base side `M > 0` and a continuous `F_env`: at
    infinitely many rungs `k` there is a coupling `β` at or above the last cold coupling of the
    side `2 ^ k M` at which the comparison of that side is at most `1 / 75` and its slope is
    above `F_env β (k + 1)`. It is root 701's
    `unboundedCold_of_continuous_envelope_linear_slopes`, read at the base side `2 ^ k₀ M` with
    the envelope `(k₀ + 1) max (F_env β) 0`, at every `k₀`. -/
theorem frequently_band_slope_gt_envelope_of_hotFrom
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {βc : ℝ}
    (hpb : HotFrom (swapDefect4D G L.carrier.wilsonPlaq) βc) {F_env : ℝ → ℝ}
    (hF : Continuous F_env) :
    ∃ᶠ k : ℕ in atTop, ∃ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β ∧
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 ∧
      F_env β * ((k : ℝ) + 1) < Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) := by
  by_contra hfr
  rw [Filter.not_frequently] at hfr
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hfr
  have hshift : ∀ j : ℕ, 2 ^ j * (2 ^ k₀ * M) = 2 ^ (j + k₀) * M := fun j ↦ by
    rw [pow_add]; ring
  refine not_unboundedCold_of_hotFrom hpb
    (unboundedCold_of_continuous_envelope_linear_slopes G L
      (Nat.mul_pos (pow_pos two_pos k₀) hM)
      (F_env := fun β ↦ ((k₀ : ℝ) + 1) * max (F_env β) 0)
      (continuous_const.mul (hF.max continuous_const)) fun j β h1 h2 ↦ ?_)
  rw [hshift j] at h1 h2 ⊢
  have hle : Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ (j + k₀) * M) ≤
      F_env β * (((j + k₀ : ℕ) : ℝ) + 1) := by
    by_contra hgt
    exact hk₀ (j + k₀) (Nat.le_add_left k₀ j) ⟨β, h1, h2, not_le.mp hgt⟩
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hk0 : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  have hcast : ((j + k₀ : ℕ) : ℝ) = (j : ℝ) + (k₀ : ℝ) := by push_cast; ring
  rw [hcast] at hle
  change Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ (j + k₀) * M) ≤
    ((k₀ : ℝ) + 1) * max (F_env β) 0 * ((j : ℝ) + 1)
  have hjk : (j : ℝ) + (k₀ : ℝ) + 1 ≤ ((k₀ : ℝ) + 1) * ((j : ℝ) + 1) := by
    have e : ((k₀ : ℝ) + 1) * ((j : ℝ) + 1) = (j : ℝ) + (k₀ : ℝ) + 1 + (j : ℝ) * (k₀ : ℝ) := by
      ring
    rw [e]
    linarith [mul_nonneg hj0 hk0]
  rcases le_total 0 (F_env β) with hF0 | hF0
  · rw [max_eq_left hF0]
    calc Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ (j + k₀) * M)
        ≤ F_env β * ((j : ℝ) + (k₀ : ℝ) + 1) := hle
      _ ≤ F_env β * (((k₀ : ℝ) + 1) * ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hjk hF0
      _ = ((k₀ : ℝ) + 1) * F_env β * ((j : ℝ) + 1) := by ring
  · rw [max_eq_right hF0]
    have hneg : F_env β * ((j : ℝ) + (k₀ : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hF0 (by positivity)
    calc Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ (j + k₀) * M)
        ≤ F_env β * ((j : ℝ) + (k₀ : ℝ) + 1) := hle
      _ ≤ 0 := hneg
      _ = ((k₀ : ℝ) + 1) * 0 * ((j : ℝ) + 1) := by ring

/-- **`MUV7k` (`frequently_vorticityShift_gt_envelope_of_hotFrom`). THE SAME IN THE VORTICITY
    SHIFT.** For a compact connected simple Lie group whose comparison has `HotFrom` at some
    `β_c`, a base side `M ≥ 2` and a continuous `F_env`: at infinitely many rungs `k` there is a
    coupling `β` at or above the last cold coupling of the side `2 ^ k M` at which the comparison
    of that side is at most `1 / 75` and `β d / (4 c_K dim)` times the vorticity shift is above
    `F_env β (k + 1)`: the hypothesis of `unboundedCold_of_envelope_vorticityShift` fails at that
    rung. -/
theorem frequently_vorticityShift_gt_envelope_of_hotFrom
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 2 ≤ M) {βc : ℝ}
    (hpb : HotFrom (swapDefect4D G L.carrier.wilsonPlaq) βc) {F_env : ℝ → ℝ}
    (hF : Continuous F_env) :
    ∃ᶠ k : ℕ in atTop, ∀ [NeZero (2 ^ k * M)], ∃ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β ∧
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 ∧
      F_env β * ((k : ℝ) + 1) <
        β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
          vorticityShift L β (2 ^ k * M) := by
  refine (frequently_band_slope_gt_envelope_of_hotFrom G L (M := M) (by omega) hpb hF).mono
    fun k hk ↦ ?_
  intro _
  obtain ⟨β, h1, h2, h3⟩ := hk
  have h2k : 2 ≤ 2 ^ k * M :=
    calc 2 = 1 * 2 := by ring
      _ ≤ 2 ^ k * M := Nat.mul_le_mul (Nat.one_le_pow k 2 two_pos) hM
  refine ⟨β, h1, h2, ?_⟩
  rw [← defectSlope_eq_vorticityShift L h2k β]
  exact h3

/-- **`MUV7l` (`criticalModel_hotFrom`).** The critical model has `HotFrom` at `β_c`. -/
theorem criticalModel_hotFrom (βc : ℝ) : HotFrom (criticalModelDefect βc) βc := by
  intro β hβ N hN
  by_contra hle
  have h1 := (criticalModelDefect_le_bar_iff βc β hN).mp (not_lt.mp hle)
  have h2 : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  linarith

/-- **`MUV7l` (`criticalModel_double_of_le_seventy_five`).** The critical model has the doubling
    law at the bar `1 / 75`. -/
theorem criticalModel_double_of_le_seventy_five (βc β : ℝ) (N : ℕ)
    (h : criticalModelDefect βc β N ≤ 1 / 75) : criticalModelDefect βc β (2 * N) ≤ 1 / 80 := by
  have h' : (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * max (βc - β) 0) ≤ 1 / 75 := h
  have h16 : (16 / 15 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hexp : Real.exp (1 - (N : ℝ) * max (βc - β) 0) ≤ Real.exp (1 / 2) := by linarith
  have h1 : 1 - (N : ℝ) * max (βc - β) 0 ≤ 1 / 2 := Real.exp_le_exp.mp hexp
  change (1 / 80 : ℝ) * Real.exp (1 - ((2 * N : ℕ) : ℝ) * max (βc - β) 0) ≤ 1 / 80
  have h2 : Real.exp (1 - ((2 * N : ℕ) : ℝ) * max (βc - β) 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    push_cast
    linarith
  linarith

private lemma nat_mul_succ_le_two_mul_two_pow (k : ℕ) : k * (k + 1) ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [e, pow_succ]
    omega

/-- For a base side `M > 0`, a real `c` and `D > 0`: `c (k + 1) < 2 ^ k M / D` from some `k` on. -/
private lemma eventually_linear_lt_two_pow_mul_div {M : ℕ} (hM : 0 < M) (c : ℝ) {D : ℝ}
    (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) < (2 : ℝ) ^ k * (M : ℝ) / D := by
  refine Filter.eventually_atTop.mpr ⟨⌈2 * D * c⌉₊ + 1, fun k hk ↦ ?_⟩
  have hceil : 2 * D * c ≤ (⌈2 * D * c⌉₊ : ℝ) := Nat.le_ceil _
  have hk' : ((⌈2 * D * c⌉₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast at hk'
  have hkc : 2 * D * c < (k : ℝ) := by linarith
  have hpow : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ k := by
    exact_mod_cast nat_mul_succ_le_two_mul_two_pow k
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h3 : 2 * D * c * ((k : ℝ) + 1) < (k : ℝ) * ((k : ℝ) + 1) :=
    mul_lt_mul_of_pos_right hkc hkpos
  have h4 : (2 : ℝ) ^ k * 1 ≤ (2 : ℝ) ^ k * (M : ℝ) := mul_le_mul_of_nonneg_left hM1 h2k.le
  have e : 2 * D * c * ((k : ℝ) + 1) = 2 * (c * ((k : ℝ) + 1) * D) := by ring
  rw [e] at h3
  rw [lt_div_iff₀ hD]
  linarith

/-- **`MUV7l` (`criticalModel_eventually_slope_at_lastCold_gt`). THE BOUND OF THE SLOPE AT THE BAR
    FAILS FOR THE CRITICAL MODEL AT EVERY LARGE RUNG.** For a base side `M > 0` and every real
    `c`: from some rung on, the slope of the critical model at the last cold coupling
    `β_c - 1 / (2 ^ k M)` of the side `2 ^ k M` is above `c (k + 1)`. -/
theorem criticalModel_eventually_slope_at_lastCold_gt (βc : ℝ) {M : ℕ} (hM : 0 < M) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) <
      deriv (fun b : ℝ ↦ criticalModelDefect βc b (2 ^ k * M))
        (βc - 1 / ((2 ^ k * M : ℕ) : ℝ)) := by
  refine (eventually_linear_lt_two_pow_mul_div hM c (by norm_num : (0 : ℝ) < 80)).mono
    fun k hk ↦ ?_
  rw [(hasDerivAt_criticalModel_at_lastCold βc (Nat.mul_pos (pow_pos two_pos k) hM)).deriv]
  have hcast : ((2 ^ k * M : ℕ) : ℝ) = (2 : ℝ) ^ k * (M : ℝ) := by push_cast; ring
  rw [hcast]
  exact hk

private lemma exp_one_div_forty_sub_one_bounds :
    (1 / 40 : ℝ) ≤ Real.exp (1 / 40) - 1 ∧ Real.exp (1 / 40) - 1 < 1 := by
  refine ⟨by linarith [Real.add_one_le_exp (1 / 40 : ℝ)], ?_⟩
  have h : Real.exp (1 / 40) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr log_two_gt_div_forty
  rw [Real.exp_log (by norm_num)] at h
  linarith

/-- **`MUV7l` (`analyticControlLastCold`).** `(exp (1 / 40) - 1) ^ (1 / (2 N))`: the last cold
    coupling of the side `N` of the function `analyticControl` of `UnboundedColdCouplings4D`
    (`analyticControl_isGreatest_lastCold`). -/
def analyticControlLastCold (N : ℕ) : ℝ :=
  (Real.exp (1 / 40) - 1) ^ ((1 : ℝ) / (2 * (N : ℝ)))

/-- **`MUV7l` (`analyticControlLastCold_pos`).** `analyticControlLastCold N > 0`. -/
theorem analyticControlLastCold_pos (N : ℕ) : 0 < analyticControlLastCold N :=
  Real.rpow_pos_of_pos (by linarith [exp_one_div_forty_sub_one_bounds.1]) _

/-- **`MUV7l` (`analyticControlLastCold_lt_one`).** For `N > 0`, `analyticControlLastCold N < 1`. -/
theorem analyticControlLastCold_lt_one {N : ℕ} (hN : 0 < N) : analyticControlLastCold N < 1 :=
  Real.rpow_lt_one (by linarith [exp_one_div_forty_sub_one_bounds.1])
    exp_one_div_forty_sub_one_bounds.2
    (div_pos one_pos (mul_pos two_pos (Nat.cast_pos.mpr hN)))

/-- **`MUV7l` (`analyticControlLastCold_pow`).** For `N > 0`,
    `analyticControlLastCold N ^ (2 N) = exp (1 / 40) - 1`. -/
theorem analyticControlLastCold_pow {N : ℕ} (hN : 0 < N) :
    analyticControlLastCold N ^ (2 * N) = Real.exp (1 / 40) - 1 := by
  have hq : 0 ≤ Real.exp (1 / 40) - 1 := by linarith [exp_one_div_forty_sub_one_bounds.1]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold analyticControlLastCold
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  have e : (1 : ℝ) / (2 * (N : ℝ)) * ((2 * N : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [e, Real.rpow_one]

/-- **`MUV7l` (`analyticControl_eq_of_nonneg`).** For `β ≥ 0` and `N > 0`,
    `analyticControl β N = (1 / 2) log (1 + β ^ (2 N))`. -/
theorem analyticControl_eq_of_nonneg {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    analyticControl β N = (1 / 2 : ℝ) * Real.log (1 + β ^ (2 * N)) := by
  unfold analyticControl analyticProfile
  rw [max_eq_left hβ, div_one, actrl_of_pos _ hN]

/-- **`MUV7l` (`analyticControl_isGreatest_lastCold`).** For `N > 0` the greatest coupling at which
    the box of the side `N` of the analytic control is cold is `(exp (1 / 40) - 1) ^ (1 / (2 N))`,
    below `1`. -/
theorem analyticControl_isGreatest_lastCold {N : ℕ} (hN : 0 < N) :
    IsGreatest {β : ℝ | analyticControl β N ≤ 1 / 80} (analyticControlLastCold N) := by
  have hb0 := analyticControlLastCold_pos N
  have hpow := analyticControlLastCold_pow hN
  refine ⟨?_, fun β hβ ↦ ?_⟩
  · change analyticControl (analyticControlLastCold N) N ≤ 1 / 80
    rw [analyticControl_eq_of_nonneg hb0.le hN, hpow]
    have e : (1 : ℝ) + (Real.exp (1 / 40) - 1) = Real.exp (1 / 40) := by ring
    rw [e, Real.log_exp]
    norm_num
  · have hβ' : analyticControl β N ≤ 1 / 80 := hβ
    rcases le_or_gt β 0 with h0 | h0
    · linarith
    · rw [analyticControl_eq_of_nonneg h0.le hN] at hβ'
      have hpos : (0 : ℝ) < 1 + β ^ (2 * N) := by positivity
      have h1 : 1 + β ^ (2 * N) ≤ Real.exp (1 / 40) :=
        (Real.log_le_iff_le_exp hpos).mp (by linarith)
      have h2 : β ^ (2 * N) ≤ analyticControlLastCold N ^ (2 * N) := by
        rw [hpow]
        linarith
      exact (pow_le_pow_iff_left₀ h0.le hb0.le (by omega)).mp h2

/-- **`MUV7l` (`analyticControl_hotFrom_one`).** `analyticControl` has `HotFrom` at the coupling
    `1`. -/
theorem analyticControl_hotFrom_one : HotFrom analyticControl 1 :=
  fun _ hβ _ hN ↦ analyticControl_hot_of_one_le hβ hN

/-- **`MUV7l` (`hasDerivAt_analyticControl`).** For `β > 0` and `N > 0`, `analyticControl` has
    in the coupling the derivative `N β ^ (2 N - 1) / (1 + β ^ (2 N))`. -/
theorem hasDerivAt_analyticControl {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    HasDerivAt (fun b : ℝ ↦ analyticControl b N)
      ((N : ℝ) * β ^ (2 * N - 1) / (1 + β ^ (2 * N))) β := by
  refine (hasDerivAt_actrl β hN).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with b hb
  unfold analyticControl analyticProfile
  rw [max_eq_left (le_of_lt hb), div_one]

/-- **`MUV7l` (`deriv_analyticControl_at_lastCold_ge`). THE SLOPE OF `analyticControl` AT ITS LAST
    COLD COUPLING IS AT LEAST THE SIDE OVER `41`.** For `N > 0` the derivative of
    `analyticControl` in the coupling at `analyticControlLastCold N` is at least `N / 41`. -/
theorem deriv_analyticControl_at_lastCold_ge {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / 41 ≤ deriv (fun b : ℝ ↦ analyticControl b N) (analyticControlLastCold N) := by
  have hq := exp_one_div_forty_sub_one_bounds
  have hb0 := analyticControlLastCold_pos N
  have hb1 := (analyticControlLastCold_lt_one hN).le
  have hpow := analyticControlLastCold_pow hN
  rw [(hasDerivAt_analyticControl hb0 hN).deriv]
  have hmono : analyticControlLastCold N ^ (2 * N) ≤ analyticControlLastCold N ^ (2 * N - 1) :=
    pow_le_pow_of_le_one hb0.le hb1 (Nat.sub_le _ _)
  rw [hpow] at hmono ⊢
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : (N : ℝ) * (Real.exp (1 / 40) - 1) ≤
      (N : ℝ) * analyticControlLastCold N ^ (2 * N - 1) := mul_le_mul_of_nonneg_left hmono hN0
  have h2 : (N : ℝ) * (1 / 40) ≤ (N : ℝ) * (Real.exp (1 / 40) - 1) :=
    mul_le_mul_of_nonneg_left hq.1 hN0
  rw [div_le_div_iff₀ (by norm_num) (by linarith [hq.1])]
  calc (N : ℝ) * (1 + (Real.exp (1 / 40) - 1))
      = (N : ℝ) + (N : ℝ) * (Real.exp (1 / 40) - 1) := by ring
    _ ≤ 40 * ((N : ℝ) * (Real.exp (1 / 40) - 1)) + (N : ℝ) * (Real.exp (1 / 40) - 1) := by
        linarith
    _ = 41 * ((N : ℝ) * (Real.exp (1 / 40) - 1)) := by ring
    _ ≤ 41 * ((N : ℝ) * analyticControlLastCold N ^ (2 * N - 1)) := by linarith
    _ = (N : ℝ) * analyticControlLastCold N ^ (2 * N - 1) * 41 := by ring

/-- **`MUV7l` (`analyticControl_eventually_slope_at_lastCold_gt`). THE BOUND OF THE SLOPE AT THE
    BAR FAILS FOR `analyticControl` AT EVERY LARGE RUNG.** For a base side `M > 0` and every real
    `c`: from some rung on, the slope of `analyticControl` at the last cold coupling of the side
    `2 ^ k M` is above `c (k + 1)`. -/
theorem analyticControl_eventually_slope_at_lastCold_gt {M : ℕ} (hM : 0 < M) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) <
      deriv (fun b : ℝ ↦ analyticControl b (2 ^ k * M)) (analyticControlLastCold (2 ^ k * M)) := by
  refine (eventually_linear_lt_two_pow_mul_div hM c (by norm_num : (0 : ℝ) < 41)).mono
    fun k hk ↦ ?_
  have h1 := deriv_analyticControl_at_lastCold_ge (Nat.mul_pos (pow_pos two_pos k) hM)
  have hcast : ((2 ^ k * M : ℕ) : ℝ) = (2 : ℝ) ^ k * (M : ℝ) := by push_cast; ring
  rw [hcast] at h1
  linarith

/-- **`MUV7l` (`analyticControl_eventually_slope_at_lastCold_gt_envelope`). THE BAND FORM FAILS
    FOR `analyticControl` AT EVERY LARGE RUNG.** For a base side `M > 0` and a continuous
    `F_env`: from some rung on, the slope of `analyticControl` at the last cold coupling `b_k` of
    the side `2 ^ k M`, a coupling at which it is `1 / 80`, is above `F_env b_k (k + 1)`. -/
theorem analyticControl_eventually_slope_at_lastCold_gt_envelope {M : ℕ} (hM : 0 < M)
    {F_env : ℝ → ℝ} (hF : Continuous F_env) :
    ∀ᶠ k : ℕ in atTop, F_env (analyticControlLastCold (2 ^ k * M)) * ((k : ℝ) + 1) <
      deriv (fun b : ℝ ↦ analyticControl b (2 ^ k * M)) (analyticControlLastCold (2 ^ k * M)) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hF.continuousOn
  refine (analyticControl_eventually_slope_at_lastCold_gt hM C₀).mono fun k hk ↦ ?_
  have hpos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hmem : analyticControlLastCold (2 ^ k * M) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(analyticControlLastCold_pos _).le, (analyticControlLastCold_lt_one hpos).le⟩
  have hFle : F_env (analyticControlLastCold (2 ^ k * M)) ≤ C₀ :=
    hC₀ (Set.mem_image_of_mem F_env hmem)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  calc F_env (analyticControlLastCold (2 ^ k * M)) * ((k : ℝ) + 1)
      ≤ C₀ * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right hFle hk1
    _ < _ := hk

/-- **`MUV7l` (`analyticControl_counterexample`). THE COUNTEREXAMPLE: A FUNCTION WITH EVERY LAW OF
    THE BUNDLE, A PHASE BOUNDARY, AND A SLOPE AT THE BAR ABOVE EVERY LINEAR BOUND.** For every
    base side `M > 0` the function `analyticControl` of `UnboundedColdCouplings4D`,
    `(1 / 2) log (1 + β ^ (2 N))` at `β ≥ 0`, has: the doubling law at the bar `1 / 75`; the
    twelve laws of `LastColdRateControl.SoftLaws`, each a theorem of the library for the
    comparison of Wilson's SU(2) theory; a real-analytic dependence on the coupling at every
    `β > 0`; `HotFrom` at `1`; the greatest cold coupling `analyticControlLastCold (2 ^ k M)` of
    every side `2 ^ k M`; a derivative and a second derivative at every coupling at or above it;
    for every real `c`, from some rung on, a slope at that coupling above `c (k + 1)`; and no
    cold boxes at unbounded couplings. So the laws and the derivatives that
    `unboundedCold_of_log_slope_and_logSq_curvature_of_doubling` asks hold for it, the bound of
    the slope at the bar that the statement asks fails at every large rung for every `c`, and
    the conclusion fails. Its curvature is not computed here. -/
theorem analyticControl_counterexample {M : ℕ} (hM : 0 < M) :
    (∀ (β : ℝ) (N : ℕ), analyticControl β N ≤ 1 / 75 → analyticControl β (2 * N) ≤ 1 / 80) ∧
    LastColdRateControl.SoftLaws analyticControl ∧
    (∀ {β : ℝ}, 0 < β → ∀ N : ℕ, AnalyticAt ℝ (fun b : ℝ ↦ analyticControl b N) β) ∧
    HotFrom analyticControl 1 ∧
    (∀ k : ℕ, IsGreatest {β : ℝ | analyticControl β (2 ^ k * M) ≤ 1 / 80}
      (analyticControlLastCold (2 ^ k * M))) ∧
    (∀ (k : ℕ) (x : ℝ), analyticControlLastCold (2 ^ k * M) ≤ x →
      HasDerivAt (fun β : ℝ ↦ analyticControl β (2 ^ k * M))
        (deriv (fun b : ℝ ↦ analyticControl b (2 ^ k * M)) x) x) ∧
    (∀ (k : ℕ) (x : ℝ), analyticControlLastCold (2 ^ k * M) ≤ x →
      HasDerivAt (deriv (fun b : ℝ ↦ analyticControl b (2 ^ k * M)))
        (deriv (deriv (fun b : ℝ ↦ analyticControl b (2 ^ k * M))) x) x) ∧
    (∀ c : ℝ, ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) <
      deriv (fun b : ℝ ↦ analyticControl b (2 ^ k * M)) (analyticControlLastCold (2 ^ k * M))) ∧
    ¬ UnboundedCold analyticControl := by
  have hpos : ∀ k : ℕ, 0 < 2 ^ k * M := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
  refine ⟨softLaws_analyticControl.double75, softLaws_analyticControl,
    fun hβ N ↦ analyticAt_analyticControl hβ N, analyticControl_hotFrom_one,
    fun k ↦ analyticControl_isGreatest_lastCold (hpos k), fun k x hx ↦ ?_, fun k x hx ↦ ?_,
    fun c ↦ analyticControl_eventually_slope_at_lastCold_gt hM c,
    analyticControl_not_unboundedCold⟩
  · exact (analyticAt_analyticControl
      (lt_of_lt_of_le (analyticControlLastCold_pos _) hx) _).differentiableAt.hasDerivAt
  · exact (analyticAt_analyticControl
      (lt_of_lt_of_le (analyticControlLastCold_pos _) hx) _).deriv.differentiableAt.hasDerivAt

/-- **`MUV7m` (`flatBarModelDefect`).** `1 / 80 + (N (β - β_c) + 1)³`, a function of the coupling
    and the side. -/
def flatBarModelDefect (βc β : ℝ) (N : ℕ) : ℝ :=
  1 / 80 + ((N : ℝ) * (β - βc) + 1) ^ 3

/-- **`MUV7m` (`flatBarModelSlope`).** `3 N (N (β - β_c) + 1)²`. -/
def flatBarModelSlope (βc β : ℝ) (N : ℕ) : ℝ :=
  3 * (N : ℝ) * ((N : ℝ) * (β - βc) + 1) ^ 2

/-- **`MUV7m` (`flatBarModelCurvature`).** `6 N² (N (β - β_c) + 1)`. -/
def flatBarModelCurvature (βc β : ℝ) (N : ℕ) : ℝ :=
  6 * (N : ℝ) ^ 2 * ((N : ℝ) * (β - βc) + 1)

/-- **`MUV7m` (`hasDerivAt_flatBarModelDefect`).** The flat-bar model has the derivative
    `flatBarModelSlope` in the coupling, at every coupling and every side. -/
theorem hasDerivAt_flatBarModelDefect (βc β : ℝ) (N : ℕ) :
    HasDerivAt (fun b : ℝ ↦ flatBarModelDefect βc b N) (flatBarModelSlope βc β N) β := by
  have hu : HasDerivAt (fun b : ℝ ↦ (N : ℝ) * (b - βc) + 1) ((N : ℝ) * 1) β :=
    (((hasDerivAt_id' β).sub_const βc).const_mul (N : ℝ)).add_const 1
  have h2 : HasDerivAt (fun b : ℝ ↦ ((N : ℝ) * (b - βc) + 1) * ((N : ℝ) * (b - βc) + 1))
      ((N : ℝ) * 1 * ((N : ℝ) * (β - βc) + 1) + ((N : ℝ) * (β - βc) + 1) * ((N : ℝ) * 1)) β :=
    hu.mul hu
  have h3 : HasDerivAt
      (fun b : ℝ ↦ 1 / 80 + ((N : ℝ) * (b - βc) + 1) * ((N : ℝ) * (b - βc) + 1) *
        ((N : ℝ) * (b - βc) + 1))
      (((N : ℝ) * 1 * ((N : ℝ) * (β - βc) + 1) + ((N : ℝ) * (β - βc) + 1) * ((N : ℝ) * 1)) *
          ((N : ℝ) * (β - βc) + 1) +
        ((N : ℝ) * (β - βc) + 1) * ((N : ℝ) * (β - βc) + 1) * ((N : ℝ) * 1)) β :=
    (h2.mul hu).const_add (1 / 80 : ℝ)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · unfold flatBarModelSlope
    ring
  · change flatBarModelDefect βc y N = 1 / 80 +
      ((N : ℝ) * (y - βc) + 1) * ((N : ℝ) * (y - βc) + 1) * ((N : ℝ) * (y - βc) + 1)
    unfold flatBarModelDefect
    ring

/-- **`MUV7m` (`hasDerivAt_flatBarModelSlope`).** `flatBarModelSlope` has the derivative
    `flatBarModelCurvature` in the coupling, at every coupling and every side. -/
theorem hasDerivAt_flatBarModelSlope (βc β : ℝ) (N : ℕ) :
    HasDerivAt (fun b : ℝ ↦ flatBarModelSlope βc b N) (flatBarModelCurvature βc β N) β := by
  have hu : HasDerivAt (fun b : ℝ ↦ (N : ℝ) * (b - βc) + 1) ((N : ℝ) * 1) β :=
    (((hasDerivAt_id' β).sub_const βc).const_mul (N : ℝ)).add_const 1
  have h1 : HasDerivAt (fun b : ℝ ↦ ((N : ℝ) * (b - βc) + 1) * ((N : ℝ) * (b - βc) + 1))
      ((N : ℝ) * 1 * ((N : ℝ) * (β - βc) + 1) + ((N : ℝ) * (β - βc) + 1) * ((N : ℝ) * 1)) β :=
    hu.mul hu
  have h2 : HasDerivAt
      (fun b : ℝ ↦ 3 * (N : ℝ) * (((N : ℝ) * (b - βc) + 1) * ((N : ℝ) * (b - βc) + 1)))
      (3 * (N : ℝ) * ((N : ℝ) * 1 * ((N : ℝ) * (β - βc) + 1) +
        ((N : ℝ) * (β - βc) + 1) * ((N : ℝ) * 1))) β :=
    h1.const_mul (3 * (N : ℝ))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · unfold flatBarModelCurvature
    ring
  · change flatBarModelSlope βc y N =
      3 * (N : ℝ) * (((N : ℝ) * (y - βc) + 1) * ((N : ℝ) * (y - βc) + 1))
    unfold flatBarModelSlope
    ring

/-- **`MUV7m` (`flatBarModel_double_of_le_seventy_five`).** The flat-bar model has the doubling
    law at the bar `1 / 75`. -/
theorem flatBarModel_double_of_le_seventy_five (βc β : ℝ) (N : ℕ)
    (h : flatBarModelDefect βc β N ≤ 1 / 75) : flatBarModelDefect βc β (2 * N) ≤ 1 / 80 := by
  unfold flatBarModelDefect at h ⊢
  have hu : (N : ℝ) * (β - βc) + 1 ≤ 1 / 2 := by
    by_contra hgt
    have h1 : (1 / 8 : ℝ) < ((N : ℝ) * (β - βc) + 1) ^ 3 :=
      calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
        _ < ((N : ℝ) * (β - βc) + 1) ^ 3 :=
          pow_lt_pow_left₀ (not_le.mp hgt) (by norm_num) (by norm_num)
    linarith
  have e : ((2 * N : ℕ) : ℝ) * (β - βc) + 1 = 2 * ((N : ℝ) * (β - βc) + 1) - 1 := by
    push_cast
    ring
  rw [e]
  have hv : 2 * ((N : ℝ) * (β - βc) + 1) - 1 ≤ 0 := by linarith
  have e3 : (2 * ((N : ℝ) * (β - βc) + 1) - 1) ^ 3 =
      (2 * ((N : ℝ) * (β - βc) + 1) - 1) * (2 * ((N : ℝ) * (β - βc) + 1) - 1) ^ 2 := by ring
  have hcube : (2 * ((N : ℝ) * (β - βc) + 1) - 1) ^ 3 ≤ 0 := by
    rw [e3]
    exact mul_nonpos_of_nonpos_of_nonneg hv (sq_nonneg _)
  linarith

/-- **`MUV7m` (`flatBarModel_hotFrom`).** The flat-bar model has `HotFrom` at `β_c`. -/
theorem flatBarModel_hotFrom (βc : ℝ) : HotFrom (flatBarModelDefect βc) βc := by
  intro β hβ N _
  unfold flatBarModelDefect
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hu : (1 : ℝ) ≤ (N : ℝ) * (β - βc) + 1 := by
    have := mul_nonneg hN0 (sub_nonneg.mpr hβ)
    linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) * (β - βc) + 1) ^ 3 := one_le_pow₀ hu
  linarith

private lemma flatBar_level_at_lastCold (βc : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * (βc - 1 / (N : ℝ) - βc) + 1 = 0 := by
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have e : (N : ℝ) * (βc - 1 / (N : ℝ) - βc) + 1 = 1 - (N : ℝ) * (1 / (N : ℝ)) := by ring
  rw [e, mul_one_div_cancel hNr, sub_self]

/-- **`MUV7m` (`flatBarModel_isGreatest_cold`).** For `N > 0` the greatest coupling at which the
    box of the side `N` of the flat-bar model is cold is `β_c - 1 / N`. -/
theorem flatBarModel_isGreatest_cold (βc : ℝ) {N : ℕ} (hN : 0 < N) :
    IsGreatest {β : ℝ | flatBarModelDefect βc β N ≤ 1 / 80} (βc - 1 / (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨?_, fun β hβ ↦ ?_⟩
  · change flatBarModelDefect βc (βc - 1 / (N : ℝ)) N ≤ 1 / 80
    unfold flatBarModelDefect
    rw [flatBar_level_at_lastCold βc hN]
    norm_num
  · have hβ' : flatBarModelDefect βc β N ≤ 1 / 80 := hβ
    unfold flatBarModelDefect at hβ'
    have hu : (N : ℝ) * (β - βc) + 1 ≤ 0 := by
      by_contra hgt
      have := pow_pos (not_le.mp hgt) 3
      linarith
    have h1 : 1 / (N : ℝ) ≤ βc - β := by
      rw [div_le_iff₀ hNr]
      linarith
    linarith

/-- **`MUV7m` (`flatBarModelSlope_at_lastCold`). A PHASE BOUNDARY WITH THE SLOPE `0` AT EVERY LAST
    COLD COUPLING.** For `N > 0` the slope of the flat-bar model at its last cold coupling
    `β_c - 1 / N` of the side `N` is `0`. -/
theorem flatBarModelSlope_at_lastCold (βc : ℝ) {N : ℕ} (hN : 0 < N) :
    flatBarModelSlope βc (βc - 1 / (N : ℝ)) N = 0 := by
  unfold flatBarModelSlope
  rw [flatBar_level_at_lastCold βc hN]
  ring

/-- **`MUV7m` (`flatBarModel_frequently_curvature_gt`). FOR THE FLAT-BAR MODEL IT IS THE CURVATURE
    THAT IS ABOVE THE BOUND.** For a base side `M > 0` and every `c, κ > 0`: at infinitely many
    rungs `k`, the second derivative of the flat-bar model at the side `2 ^ k M` is above
    `κ² (k + 1)²` somewhere on `[b_k, b_k + 1 / (max (2400 c) (35 κ) (k + 1))]`,
    `b_k = β_c - 1 / (2 ^ k M)`; its slope at `b_k` is `0` at every rung
    (`flatBarModelSlope_at_lastCold`). So in `frequently_slope_or_curvature_gt_of_hotFrom` the
    first of the two alternatives alone does not hold for every function. A bound of the slope
    at the last cold couplings holds for this function, which has `HotFrom` at `β_c`, and a
    bound of the slope at every box on the bar holds for the model of root 1366, which has cold
    boxes at unbounded couplings: the slope at those couplings alone does not decide between
    the two. -/
theorem flatBarModel_frequently_curvature_gt (βc : ℝ) {M : ℕ} (hM : 0 < M) {c κ : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) :
    ∃ᶠ k : ℕ in atTop, ∃ x ∈ Set.Icc (βc - 1 / ((2 ^ k * M : ℕ) : ℝ))
        (βc - 1 / ((2 ^ k * M : ℕ) : ℝ) + 1 / (max (2400 * c) (35 * κ) * ((k : ℝ) + 1))),
      κ ^ 2 * ((k : ℝ) + 1) ^ 2 < flatBarModelCurvature βc x (2 ^ k * M) := by
  have hpos : ∀ k : ℕ, 0 < 2 ^ k * M := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
  have h := frequently_slope_or_curvature_gt_of_hotFrom (A := flatBarModelDefect βc)
    (A' := flatBarModelSlope βc) (A'' := flatBarModelCurvature βc)
    (flatBarModel_double_of_le_seventy_five βc) hM
    (b := fun k ↦ βc - 1 / ((2 ^ k * M : ℕ) : ℝ))
    (fun k ↦ flatBarModel_isGreatest_cold βc (hpos k))
    (fun k x _ ↦ hasDerivAt_flatBarModelDefect βc x (2 ^ k * M))
    (fun k x _ ↦ hasDerivAt_flatBarModelSlope βc x (2 ^ k * M))
    (flatBarModel_hotFrom βc) hc hκ
  refine h.mono fun k hk ↦ ?_
  rcases hk with hslope | hcurv
  · exfalso
    have hs : c * ((k : ℝ) + 1) <
        flatBarModelSlope βc (βc - 1 / ((2 ^ k * M : ℕ) : ℝ)) (2 ^ k * M) := hslope
    rw [flatBarModelSlope_at_lastCold βc (hpos k)] at hs
    have : (0 : ℝ) < c * ((k : ℝ) + 1) := by positivity
    linarith
  · exact hcurv

end MUV7SlopeAtTheLastColdCouplings

/-! ## Section 8 (`MUV8`). The gap of a box against the inverse-square threshold -/

section MUV8BoxGapAgainstTheInverseSquareThreshold

open Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
open Aperanton.ZeroModeCommutatorSimonBartaGap4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

/-- **`MUV8a` (`heatBath4D_inverseSquare_threshold_bracket`). THE THRESHOLD BETWEEN TWO INVERSE
    SQUARES.** For every `n ≥ 1` the threshold `16384 / ((2 n + 1) (2 n + 2))` of root 1334 lies
    between `(4096 / 3) / n²` and `4096 / n²`; the lower bound is an equality at `n = 1`. -/
theorem heatBath4D_inverseSquare_threshold_bracket {n : ℕ} (hn : 1 ≤ n) :
    (4096 / 3 : ℝ) / (n : ℝ) ^ 2 ≤ heatBath4D_inverseSquare_threshold n ∧
      heatBath4D_inverseSquare_threshold n < 4096 / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hden : 0 < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by positivity
  have hsq : 0 < (n : ℝ) ^ 2 := by positivity
  unfold heatBath4D_inverseSquare_threshold
  constructor
  · rw [div_le_div_iff₀ hsq hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ) + 2)]
  · rw [div_lt_div_iff₀ hden hsq]
    nlinarith

/-- For `x > 0` and `C > 0`: if `W / C ≤ x ^ (2 - α)` then `W / x² ≤ C / x ^ α`. -/
private lemma invSq_le_powerLaw_muv {W C α x : ℝ} (hC : 0 < C) (hx : 0 < x)
    (hW : W / C ≤ x ^ (2 - α)) : W / x ^ (2 : ℕ) ≤ C / x ^ α := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hx2 : 0 < x ^ (2 : ℕ) := pow_pos hx 2
  have hsplit : x ^ (2 - α) = x ^ (2 : ℕ) / x ^ α := by
    rw [Real.rpow_sub hx, Real.rpow_two]
  rw [hsplit, div_le_div_iff₀ hC hxα] at hW
  rw [div_le_div_iff₀ hx2 hxα]
  linarith

/-- **`MUV8b` (`heatBath4D_inverseSquare_threshold_lt_of_powerLaw`). A BOX GAP ABOVE A POWER LAW
    PASSES THE THRESHOLD.** For `n ≥ 1`, `C > 0` and a real exponent `α`: a number `γ` with
    `γ ≥ C / n ^ α` is above the threshold of root 1334 at the side `n` as soon as
    `n ^ (2 - α) ≥ 4096 / C`. -/
theorem heatBath4D_inverseSquare_threshold_lt_of_powerLaw {n : ℕ} (hn : 1 ≤ n) {C α γ : ℝ}
    (hC : 0 < C) (hγ : C / (n : ℝ) ^ α ≤ γ) (hcross : 4096 / C ≤ (n : ℝ) ^ (2 - α)) :
    heatBath4D_inverseSquare_threshold n < γ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact lt_of_lt_of_le (heatBath4D_inverseSquare_threshold_bracket hn).2
    ((invSq_le_powerLaw_muv hC hn0 hcross).trans hγ)

/-- **`MUV8b` (`heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side`). THE SIDE OF THE
    CROSSING.** For an exponent `α < 2`, `C > 0` and a side `n ≥ 1` with
    `n ≥ (4096 / C) ^ (1 / (2 - α))`: every `γ ≥ C / n ^ α` is above the threshold at `n`. -/
theorem heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side {n : ℕ} (hn : 1 ≤ n)
    {C α γ : ℝ} (hC : 0 < C) (hα : α < 2) (hγ : C / (n : ℝ) ^ α ≤ γ)
    (hside : (4096 / C) ^ (1 / (2 - α)) ≤ (n : ℝ)) :
    heatBath4D_inverseSquare_threshold n < γ := by
  refine heatBath4D_inverseSquare_threshold_lt_of_powerLaw hn hC hγ ?_
  have hs : 0 < 2 - α := by linarith
  have hW : 0 ≤ 4096 / C := by positivity
  have h1 : ((4096 / C) ^ (1 / (2 - α))) ^ (2 - α) ≤ (n : ℝ) ^ (2 - α) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hW _) hside hs.le
  rwa [← Real.rpow_mul hW, one_div_mul_cancel hs.ne', Real.rpow_one] at h1

/-- **`MUV8b` (`exists_side_heatBath4D_inverseSquare_threshold_lt_of_powerLaw`). AN EXPONENT BELOW
    `2` CROSSES THE THRESHOLD.** For `C > 0` and `α < 2` there is a side `n₀ ≥ 1`, the larger of
    `1` and the ceiling of `(4096 / C) ^ (1 / (2 - α))`, such that at every side `n ≥ n₀` every
    `γ ≥ C / n ^ α` is above the threshold of root 1334. -/
theorem exists_side_heatBath4D_inverseSquare_threshold_lt_of_powerLaw {C α : ℝ} (hC : 0 < C)
    (hα : α < 2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ γ : ℝ, C / (n : ℝ) ^ α ≤ γ →
      heatBath4D_inverseSquare_threshold n < γ := by
  refine ⟨max 1 ⌈(4096 / C) ^ (1 / (2 - α))⌉₊, le_max_left _ _, fun n hn γ hγ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  refine heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side hn1 hC hα hγ ?_
  have h1 : (4096 / C) ^ (1 / (2 - α)) ≤ (⌈(4096 / C) ^ (1 / (2 - α))⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈(4096 / C) ^ (1 / (2 - α))⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hn
  linarith

/-- **`MUV8b` (`heatBath4D_inverseSquare_threshold_lt_of_logLaw`). THE EXPONENT `2` WITH A
    LOGARITHM.** For `C > 0` and a side `n ≥ 1` with `n ≥ exp (4096 / C)`: every
    `γ ≥ C log n / n²` is above the threshold at `n`. -/
theorem heatBath4D_inverseSquare_threshold_lt_of_logLaw {n : ℕ} (hn : 1 ≤ n) {C γ : ℝ}
    (hC : 0 < C) (hγ : C * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ γ)
    (hside : Real.exp (4096 / C) ≤ (n : ℝ)) :
    heatBath4D_inverseSquare_threshold n < γ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : 4096 / C ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hside
    rwa [Real.log_exp] at h
  have h4096 : 4096 ≤ C * Real.log (n : ℝ) := by
    have h := (div_le_iff₀ hC).mp hlog
    linarith
  have h1 : (4096 : ℝ) / (n : ℝ) ^ 2 ≤ C * Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right h4096 (by positivity)
  exact lt_of_lt_of_le (heatBath4D_inverseSquare_threshold_bracket hn).2 (h1.trans hγ)

/-- **`MUV8b` (`lt_rpow_of_threshold_lt_powerLaw`). WHAT A POWER LAW ABOVE THE THRESHOLD NEEDS.**
    For `n ≥ 1`, `C > 0` and a real exponent `α`: if `C / n ^ α` is above the threshold of root
    1334 at the side `n`, then `n ^ (2 - α) > (4096 / 3) / C`. With
    `heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side`, when `α < 2` the first side at
    which the power law is above the threshold is above `((4096 / 3) / C) ^ (1 / (2 - α))` and
    at most the larger of `1` and the ceiling of `(4096 / C) ^ (1 / (2 - α))`. -/
theorem lt_rpow_of_threshold_lt_powerLaw {n : ℕ} (hn : 1 ≤ n) {C α : ℝ} (hC : 0 < C)
    (h : heatBath4D_inverseSquare_threshold n < C / (n : ℝ) ^ α) :
    4096 / 3 / C < (n : ℝ) ^ (2 - α) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hxα : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  have hx2 : 0 < (n : ℝ) ^ (2 : ℕ) := pow_pos hn0 2
  have h1 := lt_of_le_of_lt (heatBath4D_inverseSquare_threshold_bracket hn).1 h
  rw [div_lt_div_iff₀ hx2 hxα] at h1
  have hsplit : (n : ℝ) ^ (2 - α) = (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ α := by
    rw [Real.rpow_sub hn0, Real.rpow_two]
  rw [hsplit, div_lt_div_iff₀ hC hxα]
  linarith

/-- **`MUV8c` (`le_heatBath4D_inverseSquare_threshold_of_invSq`). A BOX GAP UNDER
    `(4096 / 3) / n²` DOES NOT PASS.** For `n ≥ 1`: a number `γ` with `γ n² ≤ 4096 / 3` is at
    most the threshold of root 1334 at the side `n`. -/
theorem le_heatBath4D_inverseSquare_threshold_of_invSq {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ : γ * (n : ℝ) ^ 2 ≤ 4096 / 3) : γ ≤ heatBath4D_inverseSquare_threshold n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : 0 < (n : ℝ) ^ 2 := by positivity
  exact ((le_div_iff₀ hsq).mpr hγ).trans (heatBath4D_inverseSquare_threshold_bracket hn).1

/-- **`MUV8c` (`le_heatBath4D_inverseSquare_threshold_of_powerLaw_ge_two`).** For `n ≥ 1`, an
    exponent `α ≥ 2` and `0 ≤ C ≤ 4096 / 3`: a number `γ ≤ C / n ^ α` is at most the threshold
    at the side `n`. -/
theorem le_heatBath4D_inverseSquare_threshold_of_powerLaw_ge_two {n : ℕ} (hn : 1 ≤ n)
    {C α γ : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 4096 / 3) (hα : 2 ≤ α) (hγ : γ ≤ C / (n : ℝ) ^ α) :
    γ ≤ heatBath4D_inverseSquare_threshold n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ α := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hα
  have h1 : C / (n : ℝ) ^ α ≤ C / (n : ℝ) ^ (2 : ℕ) :=
    div_le_div_of_nonneg_left hC0 (by positivity) hpow
  have h2 : C / (n : ℝ) ^ (2 : ℕ) ≤ (4096 / 3) / (n : ℝ) ^ (2 : ℕ) :=
    div_le_div_of_nonneg_right hC (by positivity)
  exact hγ.trans (h1.trans (h2.trans (heatBath4D_inverseSquare_threshold_bracket hn).1))

/-- **`MUV8c` (`exists_side_threshold_lt_invSq_iff`). AT THE EXPONENT `2` THE CONSTANT DECIDES, AT
    THE SMALLEST SIDE.** The inverse square `C / n²` is above the threshold of root 1334 at
    some side `n ≥ 1` exactly when `C > 4096 / 3`, and then it is above it at `n = 1`. -/
theorem exists_side_threshold_lt_invSq_iff (C : ℝ) :
    (∃ n : ℕ, 1 ≤ n ∧ heatBath4D_inverseSquare_threshold n < C / (n : ℝ) ^ 2) ↔
      4096 / 3 < C := by
  constructor
  · rintro ⟨n, hn, h⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq : 0 < (n : ℝ) ^ 2 := by positivity
    have h1 := lt_of_le_of_lt (heatBath4D_inverseSquare_threshold_bracket hn).1 h
    have h2 := (div_lt_div_iff₀ hsq hsq).mp h1
    exact lt_of_mul_lt_mul_right h2 hsq.le
  · intro h
    refine ⟨1, le_rfl, ?_⟩
    unfold heatBath4D_inverseSquare_threshold
    norm_num
    linarith

/-- **`MUV8d` (`heatBath4D_inverseSquare_threshold_gt_on_small_sides`). THE THRESHOLD AT THE SMALL
    SIDES.** For `1 ≤ n ≤ 6` the threshold of root 1334 is above `90`; for `1 ≤ n ≤ 63` it is
    above `1`. -/
theorem heatBath4D_inverseSquare_threshold_gt_on_small_sides {n : ℕ} (hn : 1 ≤ n) :
    (n ≤ 6 → (90 : ℝ) < heatBath4D_inverseSquare_threshold n) ∧
      (n ≤ 63 → (1 : ℝ) < heatBath4D_inverseSquare_threshold n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by positivity
  unfold heatBath4D_inverseSquare_threshold
  constructor
  · intro h6
    have h6' : (n : ℝ) ≤ 6 := by exact_mod_cast h6
    rw [lt_div_iff₀ hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr h6') (by linarith : (0 : ℝ) ≤ (n : ℝ) + 6)]
  · intro h63
    have h63' : (n : ℝ) ≤ 63 := by exact_mod_cast h63
    rw [lt_div_iff₀ hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr h63') (by linarith : (0 : ℝ) ≤ (n : ℝ) + 63)]

/-- **`MUV8d` (`gap_le_one_of_state_moved_by_one_projection`). A GAP CONSTANT OF A SUM OF
    PROJECTIONS IS AT MOST `1` WHERE ONE STATE IS MOVED BY ONE OF THEM ONLY.** In a real inner
    product space, for a finite family of symmetric idempotent linear maps `P i`: if a state
    `ψ` has `P i ψ = 0` for every `i ≠ i₀` and `P i₀ ψ ≠ 0`, and `φ₀` has `P i φ₀ = 0` for
    every `i`, then every `γ` with `γ ‖ψ - φ₀‖² ≤ ⟨ψ, ∑ i, P i ψ⟩` is at most `1`. -/
theorem gap_le_one_of_state_moved_by_one_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
    (P : ι → (E →ₗ[ℝ] E))
    (hsymm : ∀ i (u v : E), inner ℝ u (P i v) = inner ℝ (P i u) v)
    (hidem : ∀ i (v : E), P i (P i v) = P i v)
    {i₀ : ι} {ψ φ₀ : E} (hψ : ∀ i, i ≠ i₀ → P i ψ = 0) (hmoved : P i₀ ψ ≠ 0)
    (hφ₀ : ∀ i, P i φ₀ = 0) {γ : ℝ}
    (hγ : γ * ‖ψ - φ₀‖ ^ 2 ≤ inner ℝ ψ (∑ i, P i ψ)) : γ ≤ 1 := by
  classical
  have hsum : inner ℝ ψ (∑ i, P i ψ) = inner ℝ ψ (P i₀ ψ) := by
    rw [inner_sum, Finset.sum_eq_single i₀]
    · intro i _ hi
      rw [hψ i hi, inner_zero_right]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hproj : ∀ w : E, inner ℝ w (P i₀ w) = ‖P i₀ w‖ ^ 2 := by
    intro w
    have h := hsymm i₀ w (P i₀ w)
    rw [hidem i₀ w] at h
    rw [h, real_inner_self_eq_norm_sq]
  have hw : P i₀ (ψ - φ₀) = P i₀ ψ := by rw [map_sub, hφ₀ i₀, sub_zero]
  have hpos : 0 < ‖P i₀ (ψ - φ₀)‖ := by
    rw [hw]
    exact norm_pos_iff.mpr hmoved
  have hcs : inner ℝ (ψ - φ₀) (P i₀ (ψ - φ₀)) ≤ ‖ψ - φ₀‖ * ‖P i₀ (ψ - φ₀)‖ :=
    real_inner_le_norm _ _
  rw [hproj (ψ - φ₀)] at hcs
  have hle : ‖P i₀ (ψ - φ₀)‖ ≤ ‖ψ - φ₀‖ := by
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [hcs]
  have hwpos : 0 < ‖ψ - φ₀‖ := lt_of_lt_of_le hpos hle
  have hE : inner ℝ ψ (∑ i, P i ψ) = ‖P i₀ (ψ - φ₀)‖ ^ 2 := by rw [hsum, hproj ψ, hw]
  rw [hE] at hγ
  have h2 : ‖P i₀ (ψ - φ₀)‖ ^ 2 ≤ ‖ψ - φ₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h3 : γ * ‖ψ - φ₀‖ ^ 2 ≤ 1 * ‖ψ - φ₀‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right h3 (pow_pos hwpos 2)

/-- **`MUV8d` (`heatBath4D_box_gap_lt_threshold_of_single_link_state`). IN THE FORM OF THE BOX
    HYPOTHESIS OF ROOT 1334.** For projections `P x μ` on the links of a four-dimensional torus
    that are symmetric and idempotent, a box of the side `2 n` at the corner `a`, a state `ψ`
    moved by exactly one projection of the box, and `φ₀` in the kernel of every projection of
    the box: every `γ` with `γ ‖ψ - φ₀‖² ≤ ⟨ψ, ∑ P ψ⟩`, the sum over the box, is at most `1`,
    and so it is below the threshold of root 1334 at every side `1 ≤ n ≤ 63`. The state `ψ` is
    not asked to have the same energy at every site. -/
theorem heatBath4D_box_gap_lt_threshold_of_single_link_state
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L n : ℕ} [NeZero L]
    (P : (Fin 4 → ZMod L) → Fin 4 → (E →ₗ[ℝ] E))
    (hsymm : ∀ x μ (u v : E), inner ℝ u (P x μ v) = inner ℝ (P x μ u) v)
    (hidem : ∀ x μ (v : E), P x μ (P x μ v) = P x μ v)
    (a : Fin 4 → ZMod L) {u₀ : Fin 4 → Fin (2 * n)} {μ₀ : Fin 4} {ψ φ₀ : E}
    (hψ : ∀ (u : Fin 4 → Fin (2 * n)) (μ : Fin 4), (u, μ) ≠ (u₀, μ₀) →
      P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ ψ = 0)
    (hmoved : P (fun ρ ↦ a ρ + ((u₀ ρ : ℕ) : ZMod L)) μ₀ ψ ≠ 0)
    (hφ₀ : ∀ (u : Fin 4 → Fin (2 * n)) (μ : Fin 4),
      P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ φ₀ = 0)
    {γ : ℝ}
    (hγ : γ * ‖ψ - φ₀‖ ^ 2 ≤
      inner ℝ ψ (∑ u : Fin 4 → Fin (2 * n), ∑ μ : Fin 4,
        P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ ψ)) :
    γ ≤ 1 ∧ (1 ≤ n → n ≤ 63 → γ < heatBath4D_inverseSquare_threshold n) := by
  have h1 : γ ≤ 1 := by
    refine gap_le_one_of_state_moved_by_one_projection
      (ι := (Fin 4 → Fin (2 * n)) × Fin 4)
      (fun p ↦ P (fun ρ ↦ a ρ + ((p.1 ρ : ℕ) : ZMod L)) p.2)
      (fun p u v ↦ hsymm _ _ u v) (fun p v ↦ hidem _ _ v) (i₀ := (u₀, μ₀))
      (fun p hp ↦ hψ p.1 p.2 hp) hmoved (fun p ↦ hφ₀ p.1 p.2) ?_
    rw [Fintype.sum_prod_type]
    exact hγ
  exact ⟨h1, fun hn h63 ↦ lt_of_le_of_lt h1
    ((heatBath4D_inverseSquare_threshold_gt_on_small_sides hn).2 h63)⟩

/-- **`MUV8d` (`sixtyFour_le_of_threshold_lt_of_le_one`).** A number `γ ≤ 1` above the threshold
    of root 1334 at a side `n ≥ 1` has `n ≥ 64`. -/
theorem sixtyFour_le_of_threshold_lt_of_le_one {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ ≤ 1)
    (h : heatBath4D_inverseSquare_threshold n < γ) : 64 ≤ n := by
  by_contra hlt
  have h63 : n ≤ 63 := by omega
  have h1 := (heatBath4D_inverseSquare_threshold_gt_on_small_sides hn).2 h63
  linarith

/-- **`MUV8e` (`heatBath4D_gap_of_box_gap_powerLaw`). THE CRITERION OF ROOT 1334 AT A BOX GAP
    ABOVE A POWER LAW.** In a real inner product space, for projections `P x μ` on the links of
    a four-dimensional torus of side `L ≥ 4 n + 2` that are symmetric, idempotent and commute
    at distance above `1`, and a state `φ` with the same energy `e > 0` at every site whose
    boxes of the side `2 n` have the gap `γ_box`: if `γ_box ≥ C / n ^ α`, `C > 0`, and
    `n ^ (2 - α) ≥ 8192 / C`, then `⟨φ, H φ⟩ > 0` and
    `‖H φ‖² / ⟨φ, H φ⟩ ≥ (81 / 512) C / n ^ α`, with `H` the sum of the projections. It is
    part 1 of `heatBath4D_inverseSquare_box_criterion` with the threshold below half of the
    power law. -/
theorem heatBath4D_gap_of_box_gap_powerLaw
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L n : ℕ} [NeZero L] (hn : 1 ≤ n) (hL : 4 * n + 2 ≤ L)
    (P : (Fin 4 → ZMod L) → Fin 4 → (E →ₗ[ℝ] E))
    (hsymm : ∀ x μ (u v : E), inner ℝ u (P x μ v) = inner ℝ (P x μ u) v)
    (hidem : ∀ x μ (v : E), P x μ (P x μ v) = P x μ v)
    (hcomm : ∀ x y μ ν (v : E),
      (∃ ρ : Fin 4, y ρ - x ρ ∉ ({-1, 0, 1} : Finset (ZMod L))) →
      P x μ (P y ν v) = P y ν (P x μ v))
    (φ : E) {e γ_box C α : ℝ} (he : 0 < e) (hC : 0 < C)
    (hbal : ∀ x : Fin 4 → ZMod L, (∑ μ : Fin 4, inner ℝ φ (P x μ φ)) = e)
    (hbox : ∀ a : Fin 4 → ZMod L, ∃ φ₀ : E,
      (∀ (u : Fin 4 → Fin (2 * n)) (μ : Fin 4),
        P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ φ₀ = 0) ∧
      γ_box * ‖φ - φ₀‖ ^ 2 ≤
        inner ℝ φ (∑ u : Fin 4 → Fin (2 * n), ∑ μ : Fin 4,
          P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ φ))
    (hlaw : C / (n : ℝ) ^ α ≤ γ_box) (hcross : 8192 / C ≤ (n : ℝ) ^ (2 - α)) :
    0 < inner ℝ φ ((∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ) φ) ∧
      (81 / 512 : ℝ) * (C / (n : ℝ) ^ α) ≤
        ‖(∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ) φ‖ ^ 2 /
          inner ℝ φ ((∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ) φ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  have hlaw0 : 0 < C / (n : ℝ) ^ α := div_pos hC hpow
  have hγ0 : 0 ≤ γ_box := hlaw0.le.trans hlaw
  have hhalf : 4096 / (n : ℝ) ^ (2 : ℕ) ≤ (C / 2) / (n : ℝ) ^ α := by
    refine invSq_le_powerLaw_muv (by positivity) hn0 ?_
    have e1 : (4096 : ℝ) / (C / 2) = 8192 / C := by
      rw [div_div_eq_mul_div]
      norm_num
    rw [e1]
    exact hcross
  have hthr : heatBath4D_inverseSquare_threshold n < (C / 2) / (n : ℝ) ^ α :=
    lt_of_lt_of_le (heatBath4D_inverseSquare_threshold_bracket hn).2 hhalf
  have h : 0 < inner ℝ φ ((∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ) φ) ∧
      (81 / 256 : ℝ) * (γ_box - heatBath4D_inverseSquare_threshold n) ≤
        ‖(∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ) φ‖ ^ 2 /
          inner ℝ φ ((∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ) φ) :=
    heatBath4D_inverseSquare_box_criterion.1 hn hL P hsymm hidem hcomm φ he hγ0 hbal hbox
  refine ⟨h.1, le_trans ?_ h.2⟩
  have e2 : (C / 2) / (n : ℝ) ^ α = (1 / 2) * (C / (n : ℝ) ^ α) := by ring
  rw [e2] at hthr
  linarith

/-- The constant of the fenced window of root 591 is positive when its numerator is. -/
private lemma window_gap_pos_muv {c σ a θ ε D : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hnum : ε * D < c * σ ^ 2 * a) :
    0 < (c * σ ^ 2 * a - ε * D) / (1 + 2 * c * σ ^ 2 / θ) :=
  div_pos (sub_pos.mpr hnum) (by positivity)

/-- The numerator of the fenced window from a power law of the floor of the patches. -/
private lemma window_num_of_powerLaw_muv {c s2 a E₀ D C α x : ℝ} (hca : 0 < c * a)
    (hC : 0 < C) (hx : 0 < x) (hlaw : C / x ^ α ≤ s2)
    (hcross : E₀ * D / (c * a) / C < x ^ (2 - α)) :
    E₀ / x ^ (2 : ℕ) * D < c * s2 * a := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hx2 : 0 < x ^ (2 : ℕ) := pow_pos hx 2
  have hsplit : x ^ (2 - α) = x ^ (2 : ℕ) / x ^ α := by
    rw [Real.rpow_sub hx, Real.rpow_two]
  rw [hsplit, div_lt_div_iff₀ hC hxα, div_mul_eq_mul_div, div_lt_iff₀ hca] at hcross
  have h1 : C ≤ s2 * x ^ α := (div_le_iff₀ hxα).mp hlaw
  rw [div_mul_eq_mul_div, div_lt_iff₀ hx2]
  have h3 : E₀ * D * x ^ α < c * s2 * a * x ^ (2 : ℕ) * x ^ α :=
    calc E₀ * D * x ^ α < x ^ (2 : ℕ) * C * (c * a) := hcross
      _ ≤ x ^ (2 : ℕ) * (s2 * x ^ α) * (c * a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx2.le) hca.le
      _ = c * s2 * a * x ^ (2 : ℕ) * x ^ α := by ring
  exact lt_of_mul_lt_mul_right h3 hxα.le

/-- **`MUV8f` (`fencedWindow_gap_pos_of_patch_floor`). THE THRESHOLD OF THE FENCED WINDOW.** The
    constant of root 591's `window_dressedCutMid_poincare_of_fenced_roughSet_tb` is positive
    when the floor `σ_bar` of the patches of the side `m_patch` has
    `(8 / π²)⁴ (1 - (16 (r₀ + 1)⁸ + 2 v) / θ) σ_bar² (m_patch + 1)² >
    8 π² r₀² (r₀ + 1)⁸`: an inverse-square threshold in the side of the patch. -/
theorem fencedWindow_gap_pos_of_patch_floor {r₀ m_patch : ℕ} {σ_bar θ v : ℝ} (hθ : 0 < θ)
    (hfloor : 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) <
      (8 / Real.pi ^ 2) ^ 4 * (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) *
        (σ_bar ^ 2 * ((m_patch : ℝ) + 1) ^ 2)) :
    0 < (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ)) := by
  have hm : 0 < ((m_patch : ℝ) + 1) ^ 2 := by positivity
  refine window_gap_pos_muv (by positivity) hθ ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
  calc 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)
      < (8 / Real.pi ^ 2) ^ 4 * (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) *
        (σ_bar ^ 2 * ((m_patch : ℝ) + 1) ^ 2) := hfloor
    _ = (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) * ((m_patch : ℝ) + 1) ^ 2 := by
      ring

/-- **`MUV8f` (`fencedWindow_gap_pos_of_patch_floor_powerLaw`). A FLOOR OF THE PATCHES ABOVE A
    POWER LAW PASSES THE THRESHOLD OF THE FENCED WINDOW.** With `θ > 16 (r₀ + 1)⁸ + 2 v`: if
    `σ_bar² ≥ C / (m_patch + 1) ^ α`, `C > 0`, and `(m_patch + 1) ^ (2 - α)` exceeds
    `8 π² r₀² (r₀ + 1)⁸ / ((8 / π²)⁴ (1 - (16 (r₀ + 1)⁸ + 2 v) / θ)) / C`, the constant of
    root 591's fenced window is positive. -/
theorem fencedWindow_gap_pos_of_patch_floor_powerLaw {r₀ m_patch : ℕ} {σ_bar θ v C α : ℝ}
    (hθ : 0 < θ) (hC : 0 < C)
    (hdrift : 4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v < θ)
    (hlaw : C / ((m_patch : ℝ) + 1) ^ α ≤ σ_bar ^ 2)
    (hcross : 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
        ((8 / Real.pi ^ 2) ^ 4 * (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ)) / C <
      ((m_patch : ℝ) + 1) ^ (2 - α)) :
    0 < (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ)) := by
  have hx : (0 : ℝ) < (m_patch : ℝ) + 1 := by positivity
  have ha : 0 < 1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ := by
    rw [sub_pos, div_lt_one hθ]
    exact hdrift
  have hc : 0 < (8 / Real.pi ^ 2) ^ 4 := by positivity
  exact window_gap_pos_muv hc hθ
    (window_num_of_powerLaw_muv (mul_pos hc ha) hC hx hlaw hcross)

/-- **`MUV8f` (`fencedWindow_patch_side_ge_of_gap_pos`). THE SIDES OF THE PATCHES AT WHICH THE
    FENCED WINDOW CAN HOLD.** With `r₀ ≥ 2`, `θ > 0`, `v ≥ 0` and a floor `σ_bar` with
    `σ_bar² ≤ 1`: if the constant of root 591's fenced window is positive, the side of the
    patches is at least `2000`. -/
theorem fencedWindow_patch_side_ge_of_gap_pos {r₀ m_patch : ℕ} {σ_bar θ v : ℝ}
    (hr₀ : 2 ≤ r₀) (hθ : 0 < θ) (hv : 0 ≤ v) (hσ : σ_bar ^ 2 ≤ 1)
    (hpos : 0 < (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ))) :
    2000 ≤ m_patch := by
  have hx : (0 : ℝ) < (m_patch : ℝ) + 1 := by positivity
  have hx2 : 0 < ((m_patch : ℝ) + 1) ^ 2 := by positivity
  have hp8 : 0 < Real.pi ^ 8 := by positivity
  have hc : 0 < (8 / Real.pi ^ 2) ^ 4 := by positivity
  have hden : 0 < 1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ := by positivity
  have hnum := (div_pos_iff_of_pos_right hden).mp hpos
  have hR : (3 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ r₀ + 1)
  have hr : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have ha1 : 1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ ≤ 1 := by
    have h0 : 0 ≤ (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ := by positivity
    linarith
  have hfirst : (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
      (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) ≤ (8 / Real.pi ^ 2) ^ 4 := by
    have h1 : (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) ≤
        (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left ha1 (by positivity)
    have h2 : (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 ≤ (8 / Real.pi ^ 2) ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left hσ hc.le
    linarith
  have hsecond : 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2 *
      (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) < (8 / Real.pi ^ 2) ^ 4 := by linarith
  have hc8 : (8 / Real.pi ^ 2) ^ 4 = 4096 / Real.pi ^ 8 := by
    rw [div_pow, ← pow_mul]
    norm_num
  rw [hc8, div_mul_eq_mul_div, div_lt_div_iff₀ hx2 hp8] at hsecond
  have hr2 : (4 : ℝ) ≤ (r₀ : ℝ) ^ 2 := by nlinarith
  have h38 : (3 : ℝ) ^ 8 = 6561 := by norm_num
  have hR8 : (6561 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by
    rw [← h38]
    exact pow_le_pow_left₀ (by norm_num) hR 8
  have hp10 : (3.14 : ℝ) ^ 10 ≤ Real.pi ^ 10 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 10
  have h1 : (4 : ℝ) * 6561 ≤ (r₀ : ℝ) ^ 2 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 :=
    mul_le_mul hr2 hR8 (by norm_num) (by positivity)
  have h2 : (4 : ℝ) * 6561 * (3.14 : ℝ) ^ 10 ≤
      (r₀ : ℝ) ^ 2 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 * Real.pi ^ 10 :=
    mul_le_mul h1 hp10 (by norm_num) (by positivity)
  have h3 : 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) * Real.pi ^ 8 =
      8 * ((r₀ : ℝ) ^ 2 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 * Real.pi ^ 10) := by ring
  rw [h3] at hsecond
  by_contra hlt
  have hm : (m_patch : ℝ) + 1 ≤ 2000 := by
    have h4 : m_patch + 1 ≤ 2000 := by omega
    exact_mod_cast h4
  have hsq : ((m_patch : ℝ) + 1) ^ 2 ≤ 2000 ^ 2 := pow_le_pow_left₀ hx.le hm 2
  have hnum2 : (4096 : ℝ) * 2000 ^ 2 < 8 * (4 * 6561 * (3.14 : ℝ) ^ 10) := by norm_num
  linarith

/-- **`MUV8f` (`window_dressedCutMid_poincare_of_fenced_roughSet_patch_floor`). THE FENCED WINDOW
    FROM THE FLOOR OF THE PATCHES PAST ITS THRESHOLD.** Root 591's
    `window_dressedCutMid_poincare_of_fenced_roughSet_tb` with its hypothesis that the constant
    is positive replaced by the inequality of `fencedWindow_gap_pos_of_patch_floor`; every
    other hypothesis is as there. -/
theorem window_dressedCutMid_poincare_of_fenced_roughSet_patch_floor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m_patch : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch)
    (hmN : ∀ ρ : Fin 4, m_patch < N ρ)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β_floor β_target β : ℝ} (hβ_mem : β ∈ Set.Icc β_floor β_target)
    (c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {σ_bar θ v : ℝ} (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (σ : Site4D N → (Link4D N → G) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ x₀ : Site4D N, Measure.Obs (σ x₀) Kσ)
    (hσ_nn : ∀ (x₀ : Site4D N) (ω : Link4D N → G), 0 ≤ σ x₀ ω)
    (hσ_out : ∀ (x₀ : Site4D N) (ω : Link4D N → G) (τ_p : cubeLinkPatch4D m_patch x₀ → G),
      σ x₀ (patchUpdate ω τ_p) = σ x₀ ω)
    (hpoinc_out : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {h : (cubeLinkPatch4D m_patch x₀ → G) → ℝ} {Kh : ℝ},
      Measure.Obs h Kh →
      (σ x₀ ω) ^ 2 * gibbsVar (probHaar G)
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h ≤
        heatBathDirichlet (probHaar G)
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h)
    (V : Link4D N → (Link4D N → G) → ℝ) {m_v M_v : ℝ}
    (hV : ∀ e : Link4D N, Measure.Weight (V e) m_v M_v)
    (hdrift_R : ∀ (e : Link4D N) (ω : Link4D N → G),
      taperedRootGapAvg (sineTaper4DTorus N m_patch)
        ((Real.cos ((Real.pi / ((m_patch : ℝ) + 1)) / 2) /
          Real.sin ((Real.pi / ((m_patch : ℝ) + 1)) / 2)) ^ 4) σ e ω < σ_bar →
      θ * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar G)
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hdrift_all : ∀ (e : Link4D N) (ω : Link4D N → G),
      -v * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar G)
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hfloor : 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) <
      (8 / Real.pi ^ 2) ^ 4 * (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) *
        (σ_bar ^ 2 * ((m_patch : ℝ) + 1) ^ 2))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    ((((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ))) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f :=
  window_dressedCutMid_poincare_of_fenced_roughSet_tb hr₀ hrm hmN hs hb hβ_mem c_rect hΦ hΦb
    τ u hσ_pos hθ_pos hv_nn σ hσ_obs hσ_nn hσ_out hpoinc_out V hV hdrift_R hdrift_all
    (fencedWindow_gap_pos_of_patch_floor hθ_pos hfloor) hf

/-- **`MUV8g` (`dirichlet_gap_lt_share_of_threshold`).** For every `n ≥ 1` the number
    `2 - 2 cos (π / (2 n + 2))` (the gap of the Dirichlet Laplacian on a line that root 1334's
    `gaussianDirichlet_inverseSquare_marginality_foil` sets against its threshold) is below
    `1 / 1024` of the threshold of root 1334 at the side `n`. -/
theorem dirichlet_gap_lt_share_of_threshold {n : ℕ} (hn : 1 ≤ n) :
    2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2)) <
      (1 / 1024 : ℝ) * heatBath4D_inverseSquare_threshold n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) + 2 := by linarith
  have hden1 : 0 < 2 * (n : ℝ) + 1 := by linarith
  have h1 := (gaussianDirichlet_inverseSquare_marginality_foil hn).2.1
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h2 : Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 < 16 / (2 * (n : ℝ) + 2) ^ 2 :=
    div_lt_div_of_pos_right hpi2 (sq_pos_of_pos hden)
  have h3 : 16 / (2 * (n : ℝ) + 2) ^ 2 ≤ 16 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hden1 hden) (by nlinarith)
  have h4 : (1 / 1024 : ℝ) * heatBath4D_inverseSquare_threshold n =
      16 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by
    unfold heatBath4D_inverseSquare_threshold
    ring
  rw [h4]
  linarith

/-- **`MUV8g` (`threshold_lt_quotient_of_gradient_share`). THE SHARE OF THE GRADIENT PART.** For
    `n ≥ 1` and numbers `E`, `G`, `nrm > 0` (the energy of a state, a part of it, the square of
    its norm): if `G` is at least `2 - 2 cos (π / (2 n + 2))` times `nrm`, at most the fraction
    `σ > 0` of `E`, and `σ` times the threshold of root 1334 is below
    `2 - 2 cos (π / (2 n + 2))`, then the quotient `E / nrm` is above the threshold, and
    `σ < 1 / 1024`. -/
theorem threshold_lt_quotient_of_gradient_share {n : ℕ} (hn : 1 ≤ n) {E G nrm σ : ℝ}
    (hnrm : 0 < nrm) (hσ : 0 < σ)
    (hfloor : (2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2))) * nrm ≤ G)
    (hshare : G ≤ σ * E)
    (hsmall : σ * heatBath4D_inverseSquare_threshold n <
      2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2))) :
    heatBath4D_inverseSquare_threshold n < E / nrm ∧ σ < 1 / 1024 := by
  have hthr_pos : 0 < heatBath4D_inverseSquare_threshold n := by
    unfold heatBath4D_inverseSquare_threshold
    positivity
  constructor
  · rw [lt_div_iff₀ hnrm]
    have h1 : σ * heatBath4D_inverseSquare_threshold n * nrm <
        (2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2))) * nrm :=
      mul_lt_mul_of_pos_right hsmall hnrm
    have h2 : σ * (heatBath4D_inverseSquare_threshold n * nrm) < σ * E := by linarith
    exact lt_of_mul_lt_mul_left h2 hσ.le
  · have h1 := dirichlet_gap_lt_share_of_threshold hn
    have h2 : σ * heatBath4D_inverseSquare_threshold n <
        (1 / 1024 : ℝ) * heatBath4D_inverseSquare_threshold n := lt_trans hsmall h1
    exact lt_of_mul_lt_mul_right h2 hthr_pos.le

/-- **`MUV8g` (`quotient_lt_threshold_of_commutator_free_mode`). A STATE WITH NO SECOND PART.**
    For `n ≥ 1` and numbers `E = G + Q` with `Q = 0` and `nrm > 0`: if `G` is at most
    `π² / (2 n + 2)²` times `nrm`, the quotient `E / nrm` is below the threshold of root 1334
    at the side `n`. -/
theorem quotient_lt_threshold_of_commutator_free_mode {n : ℕ} (hn : 1 ≤ n) {E G Q nrm : ℝ}
    (hnrm : 0 < nrm) (hE : E = G + Q) (hQ : Q = 0)
    (hG : G ≤ Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 * nrm) :
    E / nrm < heatBath4D_inverseSquare_threshold n := by
  have h1 := (gaussianDirichlet_inverseSquare_marginality_foil hn).2.2
  have h2 : E / nrm ≤ Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 := by
    rw [div_le_iff₀ hnrm, hE, hQ, add_zero]
    exact hG
  linarith

/-- **`MUV8h` (`faithfulCarrier_adSq_mulVec_self_eq_zero`). THE COMMUTATOR FORM OF A BACKGROUND
    VANISHES ALONG THE BACKGROUND.** For a real subspace `V` of the `d × d` complex matrices, a
    family `e` of members of `V` in which every member of `V` is expanded by its Frobenius
    coefficients, and `X` in `V`: the matrix `A_X(a, b) = ⟨[X, e_a], [X, e_b]⟩` of root 1335
    sends the vector of the coefficients of `X` to `0`. -/
theorem faithfulCarrier_adSq_mulVec_self_eq_zero {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)} (e : Fin k → V)
    (hspan : ∀ w : V, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ V) :
    (faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X).mulVec
      (fun i ↦ frobInner (e i).1 X) = 0 := by
  have hXeq : X = linComb e (fun i ↦ frobInner (e i).1 X) := hspan ⟨X, hX⟩
  have hcomm : ∑ b : Fin k, frobInner (e b).1 X • (X * (e b).1 - (e b).1 * X) = 0 := by
    have h1 : X * linComb e (fun i ↦ frobInner (e i).1 X) -
        linComb e (fun i ↦ frobInner (e i).1 X) * X =
        ∑ b : Fin k, frobInner (e b).1 X • (X * (e b).1 - (e b).1 * X) := by
      unfold linComb
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    rw [← h1, ← hXeq, sub_self]
  funext a
  change ∑ b : Fin k, faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X a b *
    frobInner (e b).1 X = 0
  have hrow : ∀ b : Fin k,
      faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X a b * frobInner (e b).1 X =
        frobInner (X * (e a).1 - (e a).1 * X)
          (frobInner (e b).1 X • (X * (e b).1 - (e b).1 * X)) := by
    intro b
    rw [frobInner_smul_right]
    change frobInner (X * (e a).1 - (e a).1 * X) (X * (e b).1 - (e b).1 * X) *
        frobInner (e b).1 X =
      frobInner (e b).1 X * frobInner (X * (e a).1 - (e a).1 * X) (X * (e b).1 - (e b).1 * X)
    ring
  rw [Finset.sum_congr rfl fun b _ ↦ hrow b, ← frobInner_sum_right_general, hcomm,
    frobInner_zero_right]

/-- **`MUV8h` (`faithfulCarrier_adSq_det_eq_zero`).** Under the hypotheses of
    `faithfulCarrier_adSq_mulVec_self_eq_zero`, for `X ≠ 0` the matrix `A_X` of root 1335 has
    determinant `0`. -/
theorem faithfulCarrier_adSq_det_eq_zero {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)} (e : Fin k → V)
    (hspan : ∀ w : V, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ V) (hX0 : X ≠ 0) :
    (faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun i ↦ frobInner (e i).1 X, fun hv ↦ hX0 ?_,
      faithfulCarrier_adSq_mulVec_self_eq_zero e hspan hX⟩
  have hXeq : X = linComb e (fun i ↦ frobInner (e i).1 X) := hspan ⟨X, hX⟩
  have hzero : linComb e (fun i ↦ frobInner (e i).1 X) = 0 := by
    rw [hv]
    unfold linComb
    simp
  exact hXeq.trans hzero

/-- **`MUV8h` (`faithfulCarrier_adSq_exists_eigenvalue_eq_zero`). ONE COMMUTATOR FREQUENCY IS
    ZERO.** Under the same hypotheses, for `X ≠ 0`: one eigenvalue of the symmetric matrix
    `A_X` of root 1335 is `0`. Root 1335's `faithfulCarrier_adSq_trace_sqrt_lower_4D` gives,
    for a faithful carrier, the sum of the eigenvalues `c_R ‖X‖²` and the sum of their square
    roots at least `(c_R / 2) ‖X‖`. -/
theorem faithfulCarrier_adSq_exists_eigenvalue_eq_zero {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)} (e : Fin k → V)
    (hspan : ∀ w : V, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ V) (hX0 : X ≠ 0)
    (hA : (faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X).IsHermitian) :
    ∃ a : Fin k, hA.eigenvalues a = 0 := by
  have hdet := faithfulCarrier_adSq_det_eq_zero e hspan hX hX0
  rw [hA.det_eq_prod_eigenvalues] at hdet
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp hdet
  exact ⟨a, by simpa using ha⟩

/-- **`MUV8h` (`su2ZeroMode_potential_collinear_eq_zero`).** The commutator potential of root
    1335's `su2ZeroModeEnergy9D`, the sum of the squares of the three cross products of three
    vectors of `ℝ³`, vanishes at every triple `(x, s x, t x)`. Root 1335's
    `su2ZeroMode_simon_split_and_ground_bound_4D` bounds the quotient of that energy and the
    square of the norm below by `13 / 4`. -/
theorem su2ZeroMode_potential_collinear_eq_zero (x : ℝ × ℝ × ℝ) (s t : ℝ) :
    su2Vec3NormSq (su2Vec3Cross x (s * x.1, s * x.2.1, s * x.2.2)) +
        su2Vec3NormSq (su2Vec3Cross x (t * x.1, t * x.2.1, t * x.2.2)) +
        su2Vec3NormSq (su2Vec3Cross (s * x.1, s * x.2.1, s * x.2.2)
          (t * x.1, t * x.2.1, t * x.2.2)) = 0 := by
  unfold su2Vec3NormSq su2Vec3Cross
  dsimp only
  ring

end MUV8BoxGapAgainstTheInverseSquareThreshold

/-! ## Section 9 (`MUV9`). The inverse of a coercive bounded form as a sum of squares of finite range, one for each dyadic scale -/

section MUV9DyadicScalesOfTheInverse

open Polynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **`MUV9a` (`dyadicPoly`).** The polynomials `t_0 = 1`, `t_(j+1) = 4 t_j (1 - X t_j)`. At
    `X = sin² φ` the product `X t_j` is `sin² (2 ^ j φ)` (`dyadicPoly_eval_sin_sq`): the
    recursion is the doubling of the angle. -/
def dyadicPoly : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => 4 * dyadicPoly j * (1 - X * dyadicPoly j)

theorem dyadicPoly_zero : dyadicPoly 0 = 1 := rfl

theorem dyadicPoly_succ (j : ℕ) :
    dyadicPoly (j + 1) = 4 * dyadicPoly j * (1 - X * dyadicPoly j) := rfl

/-- **`MUV9a` (`dyadicPoly_eval_sin_sq`).** At `X = sin² φ`: `t_j · sin² φ = sin² (2 ^ j φ)`. -/
theorem dyadicPoly_eval_sin_sq (φ : ℝ) (j : ℕ) :
    Polynomial.eval (Real.sin φ ^ 2) (dyadicPoly j) * Real.sin φ ^ 2 =
      Real.sin (2 ^ j * φ) ^ 2 := by
  induction j with
  | zero => rw [dyadicPoly_zero, Polynomial.eval_one, one_mul, pow_zero, one_mul]
  | succ j ih =>
    have h2 : (2 : ℝ) ^ (j + 1) * φ = 2 * (2 ^ j * φ) := by ring
    have hc := Real.cos_sq' (2 ^ j * φ)
    rw [dyadicPoly_succ, h2, Real.sin_two_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    linear_combination
      (4 - 4 * (Polynomial.eval (Real.sin φ ^ 2) (dyadicPoly j) * Real.sin φ ^ 2 +
        Real.sin (2 ^ j * φ) ^ 2)) * ih - 4 * Real.sin (2 ^ j * φ) ^ 2 * hc

/-- **`MUV9a` (`X_mul_sum_dyadicPoly_sq_add`).** The identity of the scales, in `ℝ[X]`:
    `X · ∑_{j < N} 4^(-j) t_j² + 4^(-N) t_N = 1`. -/
theorem X_mul_sum_dyadicPoly_sq_add (N : ℕ) :
    X * ∑ j ∈ Finset.range N, C (((4 : ℝ) ^ j)⁻¹) * (dyadicPoly j * dyadicPoly j)
      + C (((4 : ℝ) ^ N)⁻¹) * dyadicPoly N = 1 := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, mul_zero, zero_add, pow_zero, inv_one, map_one, one_mul,
      dyadicPoly_zero]
  | succ N ih =>
    have hC : C (((4 : ℝ) ^ (N + 1))⁻¹) * (4 : ℝ[X]) = C (((4 : ℝ) ^ N)⁻¹) := by
      have h4 : (4 : ℝ[X]) = C (4 : ℝ) := (C_ofNat 4).symm
      rw [h4, ← C_mul, pow_succ, mul_inv, mul_assoc,
        inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), mul_one]
    rw [Finset.sum_range_succ, dyadicPoly_succ]
    linear_combination ih + dyadicPoly N * (1 - X * dyadicPoly N) * hC

/-- **`MUV9b` (`dyadicKernel`).** The matrix `T_j = t_j(A)`. -/
def dyadicKernel (A : Matrix I I ℝ) (j : ℕ) : Matrix I I ℝ :=
  aeval A (dyadicPoly j)

private lemma aeval_four_muv9 (A : Matrix I I ℝ) :
    aeval A (4 : ℝ[X]) = (4 : ℝ) • (1 : Matrix I I ℝ) := by
  have h4 : (4 : ℝ[X]) = C (4 : ℝ) := (C_ofNat 4).symm
  rw [h4, aeval_C, Algebra.algebraMap_eq_smul_one]

private lemma aeval_four_pow_muv9 (A : Matrix I I ℝ) (j : ℕ) :
    aeval A ((4 : ℝ[X]) ^ j) = ((4 : ℝ) ^ j) • (1 : Matrix I I ℝ) := by
  have h : (4 : ℝ[X]) ^ j = C ((4 : ℝ) ^ j) := by rw [C_pow, C_ofNat]
  rw [h, aeval_C, Algebra.algebraMap_eq_smul_one]

private lemma aeval_isSymm_muv9 {A : Matrix I I ℝ} (hA : A.IsSymm) (p : ℝ[X]) :
    (aeval A p).IsSymm := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · rw [map_add]
    exact hp.add hq
  · rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hA.pow n).smul a

theorem dyadicKernel_zero (A : Matrix I I ℝ) : dyadicKernel A 0 = 1 := by
  unfold dyadicKernel
  rw [dyadicPoly_zero, map_one]

/-- **`MUV9b` (`dyadicKernel_succ`).** `T_(j+1) = 4 T_j (1 - A T_j)`. -/
theorem dyadicKernel_succ (A : Matrix I I ℝ) (j : ℕ) :
    dyadicKernel A (j + 1) = (4 : ℝ) • (dyadicKernel A j * (1 - A * dyadicKernel A j)) := by
  unfold dyadicKernel
  rw [dyadicPoly_succ, map_mul, map_mul, map_sub, map_one, map_mul, aeval_X, aeval_four_muv9,
    smul_mul_assoc, one_mul, smul_mul_assoc]

theorem dyadicKernel_isSymm {A : Matrix I I ℝ} (hA : A.IsSymm) (j : ℕ) :
    (dyadicKernel A j).IsSymm :=
  aeval_isSymm_muv9 hA _

private lemma dyadicKernel_mul_comm_muv9 (A : Matrix I I ℝ) (j : ℕ) :
    dyadicKernel A j * A = A * dyadicKernel A j := by
  have h := congrArg (aeval A) (mul_comm (dyadicPoly j) X)
  simp only [map_mul, aeval_X] at h
  exact h

private lemma aeval_X_mul_dyadicPoly_muv9 (A : Matrix I I ℝ) (j : ℕ) :
    aeval A (X * dyadicPoly j) = A * dyadicKernel A j := by
  unfold dyadicKernel
  rw [map_mul, aeval_X]

/-- **`MUV9b` (`mul_sum_dyadicKernel_sq_add`).** The identity of the scales at a matrix, with no
    hypothesis on the matrix: `A · ∑_{j < N} 4^(-j) T_j² + 4^(-N) T_N = 1`. -/
theorem mul_sum_dyadicKernel_sq_add (A : Matrix I I ℝ) (N : ℕ) :
    A * ∑ j ∈ Finset.range N, ((4 : ℝ) ^ j)⁻¹ • (dyadicKernel A j * dyadicKernel A j)
      + ((4 : ℝ) ^ N)⁻¹ • dyadicKernel A N = 1 := by
  have h := congrArg (aeval A) (X_mul_sum_dyadicPoly_sq_add N)
  simp only [map_add, map_mul, map_sum, map_one, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  exact h

/-! ### The forms -/

omit [DecidableEq I] in
private lemma dotProduct_self_eq_sum_sq_muv9 (v : I → ℝ) : dotProduct v v = ∑ i, v i ^ 2 := by
  simp only [dotProduct, sq]

omit [DecidableEq I] in
private lemma dotProduct_mulVec_sandwich_muv9 {P : Matrix I I ℝ} (hP : P.IsSymm)
    (M : Matrix I I ℝ) (v : I → ℝ) :
    dotProduct v ((P * M * P).mulVec v) = dotProduct (P.mulVec v) (M.mulVec (P.mulVec v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v P,
    ← Matrix.mulVec_transpose, hP.eq]

omit [DecidableEq I] in
private lemma dotProduct_mulVec_mul_self_muv9 {P : Matrix I I ℝ} (hP : P.IsSymm) (v : I → ℝ) :
    dotProduct v ((P * P).mulVec v) = ∑ i, (P.mulVec v i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v P, ← Matrix.mulVec_transpose, hP.eq]
  simp only [dotProduct, sq]

/-- The form of `p(A)` is nonnegative. -/
private def PolyFormNonneg (A : Matrix I I ℝ) (p : ℝ[X]) : Prop :=
  ∀ v : I → ℝ, 0 ≤ dotProduct v ((aeval A p).mulVec v)

private lemma polyFormNonneg_add {A : Matrix I I ℝ} {p q : ℝ[X]} (hp : PolyFormNonneg A p)
    (hq : PolyFormNonneg A q) : PolyFormNonneg A (p + q) := by
  intro v
  rw [map_add, Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hp v) (hq v)

private lemma polyFormNonneg_four_mul {A : Matrix I I ℝ} {p : ℝ[X]} (hp : PolyFormNonneg A p) :
    PolyFormNonneg A (4 * p) := by
  have e : (4 : ℝ[X]) * p = p + p + p + p := by ring
  rw [e]
  exact polyFormNonneg_add (polyFormNonneg_add (polyFormNonneg_add hp hp) hp) hp

private lemma polyFormNonneg_sandwich {A : Matrix I I ℝ} (hA : A.IsSymm) {m : ℝ[X]}
    (hm : PolyFormNonneg A m) (p : ℝ[X]) : PolyFormNonneg A (p * m * p) := by
  intro v
  rw [map_mul, map_mul, dotProduct_mulVec_sandwich_muv9 (aeval_isSymm_muv9 hA p)]
  exact hm _

private lemma polyFormNonneg_one (A : Matrix I I ℝ) : PolyFormNonneg A 1 := by
  intro v
  rw [map_one, Matrix.one_mulVec, dotProduct_self_eq_sum_sq_muv9]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

private lemma polyFormNonneg_X {A : Matrix I I ℝ}
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v)) : PolyFormNonneg A X := by
  intro v
  rw [aeval_X]
  exact h0 v

private lemma polyFormNonneg_one_sub_X {A : Matrix I I ℝ}
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) : PolyFormNonneg A (1 - X) := by
  intro v
  rw [map_sub, map_one, aeval_X, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_self_eq_sum_sq_muv9]
  exact sub_nonneg.mpr (h1 v)

private lemma polyFormNonneg_X_mul_one_sub {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) :
    PolyFormNonneg A (X * (1 - X * dyadicPoly j)) := by
  cases j with
  | zero =>
    have e : (X : ℝ[X]) * (1 - X * dyadicPoly 0) = X * (1 - X) * X + (1 - X) * X * (1 - X) := by
      rw [dyadicPoly_zero]
      ring
    rw [e]
    exact polyFormNonneg_add (polyFormNonneg_sandwich hA (polyFormNonneg_one_sub_X h1) X)
      (polyFormNonneg_sandwich hA (polyFormNonneg_X h0) (1 - X))
  | succ j =>
    have e : (X : ℝ[X]) * (1 - X * dyadicPoly (j + 1)) =
        (1 - 2 * (X * dyadicPoly j)) * X * (1 - 2 * (X * dyadicPoly j)) := by
      rw [dyadicPoly_succ]
      ring
    rw [e]
    exact polyFormNonneg_sandwich hA (polyFormNonneg_X h0) _

private lemma polyFormNonneg_dyadicPoly {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) :
    PolyFormNonneg A (dyadicPoly j) := by
  induction j with
  | zero =>
    rw [dyadicPoly_zero]
    exact polyFormNonneg_one A
  | succ j ih =>
    have e : dyadicPoly (j + 1) =
        4 * (dyadicPoly j * (X * (1 - X * dyadicPoly j)) * dyadicPoly j +
          (1 - X * dyadicPoly j) * dyadicPoly j * (1 - X * dyadicPoly j)) := by
      rw [dyadicPoly_succ]
      ring
    rw [e]
    exact polyFormNonneg_four_mul (polyFormNonneg_add
      (polyFormNonneg_sandwich hA (polyFormNonneg_X_mul_one_sub hA h0 h1 j) _)
      (polyFormNonneg_sandwich hA ih _))

private lemma polyFormNonneg_X_mul_dyadicPoly_and {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) :
    PolyFormNonneg A (X * dyadicPoly j) ∧ PolyFormNonneg A (1 - X * dyadicPoly j) := by
  induction j with
  | zero =>
    rw [dyadicPoly_zero, mul_one]
    exact ⟨polyFormNonneg_X h0, polyFormNonneg_one_sub_X h1⟩
  | succ j ih =>
    obtain ⟨hs, hq⟩ := ih
    constructor
    · have e : (X : ℝ[X]) * dyadicPoly (j + 1) =
          4 * ((X * dyadicPoly j) * (1 - X * dyadicPoly j) * (X * dyadicPoly j) +
            (1 - X * dyadicPoly j) * (X * dyadicPoly j) * (1 - X * dyadicPoly j)) := by
        rw [dyadicPoly_succ]
        ring
      rw [e]
      exact polyFormNonneg_four_mul (polyFormNonneg_add (polyFormNonneg_sandwich hA hq _)
        (polyFormNonneg_sandwich hA hs _))
    · have e : (1 : ℝ[X]) - X * dyadicPoly (j + 1) =
          (1 - 2 * (X * dyadicPoly j)) * 1 * (1 - 2 * (X * dyadicPoly j)) := by
        rw [dyadicPoly_succ]
        ring
      rw [e]
      exact polyFormNonneg_sandwich hA (polyFormNonneg_one A) _

private lemma polyFormNonneg_sub_sq {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) :
    PolyFormNonneg A (X * dyadicPoly j - (X * dyadicPoly j) * (X * dyadicPoly j)) := by
  obtain ⟨hs, hq⟩ := polyFormNonneg_X_mul_dyadicPoly_and hA h0 h1 j
  have e : (X : ℝ[X]) * dyadicPoly j - (X * dyadicPoly j) * (X * dyadicPoly j) =
      (X * dyadicPoly j) * (1 - X * dyadicPoly j) * (X * dyadicPoly j) +
        (1 - X * dyadicPoly j) * (X * dyadicPoly j) * (1 - X * dyadicPoly j) := by
    ring
  rw [e]
  exact polyFormNonneg_add (polyFormNonneg_sandwich hA hq _) (polyFormNonneg_sandwich hA hs _)

private lemma polyFormNonneg_four_pow_sub {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v)) (j : ℕ) :
    PolyFormNonneg A ((4 : ℝ[X]) ^ j - dyadicPoly j) := by
  induction j with
  | zero =>
    have e : (4 : ℝ[X]) ^ 0 - dyadicPoly 0 = 0 * 1 * 0 := by
      rw [dyadicPoly_zero]
      ring
    rw [e]
    exact polyFormNonneg_sandwich hA (polyFormNonneg_one A) 0
  | succ j ih =>
    have e : (4 : ℝ[X]) ^ (j + 1) - dyadicPoly (j + 1) =
        4 * (((4 : ℝ[X]) ^ j - dyadicPoly j) + dyadicPoly j * X * dyadicPoly j) := by
      rw [dyadicPoly_succ]
      ring
    rw [e]
    exact polyFormNonneg_four_mul (polyFormNonneg_add ih
      (polyFormNonneg_sandwich hA (polyFormNonneg_X h0) _))

private lemma polyFormNonneg_four_pow_mul {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) :
    PolyFormNonneg A ((4 : ℝ[X]) ^ j *
      ((4 : ℝ[X]) ^ j * dyadicPoly j - dyadicPoly j * dyadicPoly j)) := by
  have e : (4 : ℝ[X]) ^ j * ((4 : ℝ[X]) ^ j * dyadicPoly j - dyadicPoly j * dyadicPoly j) =
      dyadicPoly j * ((4 : ℝ[X]) ^ j - dyadicPoly j) * dyadicPoly j +
        ((4 : ℝ[X]) ^ j - dyadicPoly j) * dyadicPoly j * ((4 : ℝ[X]) ^ j - dyadicPoly j) := by
    ring
  rw [e]
  exact polyFormNonneg_add (polyFormNonneg_sandwich hA (polyFormNonneg_four_pow_sub hA h0 j) _)
    (polyFormNonneg_sandwich hA (polyFormNonneg_dyadicPoly hA h0 h1 j) _)

private lemma dyadicKernel_form_le_muv9 {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v)) (j : ℕ) (v : I → ℝ) :
    dotProduct v ((dyadicKernel A j).mulVec v) ≤ (4 : ℝ) ^ j * ∑ i, v i ^ 2 := by
  have h := polyFormNonneg_four_pow_sub hA h0 j v
  simp only [map_sub, aeval_four_pow_muv9, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_self_eq_sum_sq_muv9] at h
  exact sub_nonneg.mp h

private lemma dyadicKernel_sq_form_le_muv9 {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) (v : I → ℝ) :
    ∑ i, ((dyadicKernel A j).mulVec v i) ^ 2 ≤
      (4 : ℝ) ^ j * dotProduct v ((dyadicKernel A j).mulVec v) := by
  have h := polyFormNonneg_four_pow_mul hA h0 h1 j v
  simp only [map_mul, map_sub, aeval_four_pow_muv9, smul_mul_assoc, one_mul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  rw [dotProduct_mulVec_mul_self_muv9 (aeval_isSymm_muv9 hA (dyadicPoly j))] at h
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left h4).mp h)

private lemma mul_dyadicKernel_form_muv9 {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) (v : I → ℝ) :
    0 ≤ dotProduct v ((A * dyadicKernel A j).mulVec v) ∧
      dotProduct v ((A * dyadicKernel A j).mulVec v) ≤ ∑ i, v i ^ 2 := by
  have hs := (polyFormNonneg_X_mul_dyadicPoly_and hA h0 h1 j).1 v
  have hq := (polyFormNonneg_X_mul_dyadicPoly_and hA h0 h1 j).2 v
  rw [aeval_X_mul_dyadicPoly_muv9] at hs
  rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_self_eq_sum_sq_muv9, aeval_X_mul_dyadicPoly_muv9] at hq
  exact ⟨hs, sub_nonneg.mp hq⟩

private lemma mul_dyadicKernel_sq_form_le_muv9 {A : Matrix I I ℝ} (hA : A.IsSymm)
    (h0 : ∀ v : I → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ ∑ i, v i ^ 2) (j : ℕ) (v : I → ℝ) :
    ∑ i, ((A * dyadicKernel A j).mulVec v i) ^ 2 ≤ ∑ i, v i ^ 2 := by
  have hs := polyFormNonneg_sub_sq hA h0 h1 j v
  rw [map_sub, map_mul (aeval A) (X * dyadicPoly j) (X * dyadicPoly j), Matrix.sub_mulVec,
    dotProduct_sub,
    dotProduct_mulVec_mul_self_muv9 (aeval_isSymm_muv9 hA (X * dyadicPoly j)),
    aeval_X_mul_dyadicPoly_muv9] at hs
  linarith [(mul_dyadicKernel_form_muv9 hA h0 h1 j v).2]

/-! ### The slices and the remainder of the inverse -/

/-- **`MUV9c` (`dyadicSlice`).** The slice of the scale `2 ^ j` of the inverse of `H`, for an
    upper bound `b` of the form of `H`: `(b 4^j)⁻¹ T_j²` with `T_j = t_j(H / b)`. -/
def dyadicSlice (b : ℝ) (H : Matrix I I ℝ) (j : ℕ) : Matrix I I ℝ :=
  (b * 4 ^ j)⁻¹ • (dyadicKernel (b⁻¹ • H) j * dyadicKernel (b⁻¹ • H) j)

/-- **`MUV9c` (`dyadicRemainder`).** The part of the inverse of `H` at the scales from `2 ^ N`
    on: `4^(-N) H⁻¹ T_N`. -/
def dyadicRemainder (b : ℝ) (H : Matrix I I ℝ) (N : ℕ) : Matrix I I ℝ :=
  ((4 : ℝ) ^ N)⁻¹ • (H⁻¹ * dyadicKernel (b⁻¹ • H) N)

theorem dyadicRemainder_zero (b : ℝ) (H : Matrix I I ℝ) : dyadicRemainder b H 0 = H⁻¹ := by
  unfold dyadicRemainder
  rw [dyadicKernel_zero, pow_zero, inv_one, one_smul, mul_one]

/-- **`MUV9c` (`inv_eq_sum_dyadicSlice_add_dyadicRemainder`).** For an invertible `H`, every `b`
    and every `N`: `H⁻¹` is the sum of its first `N` slices and the remainder. -/
theorem inv_eq_sum_dyadicSlice_add_dyadicRemainder {H : Matrix I I ℝ} (hdet : IsUnit H.det)
    (b : ℝ) (N : ℕ) :
    H⁻¹ = ∑ j ∈ Finset.range N, dyadicSlice b H j + dyadicRemainder b H N := by
  have h := mul_sum_dyadicKernel_sq_add (b⁻¹ • H) N
  have hA : H⁻¹ * (b⁻¹ • H) = b⁻¹ • (1 : Matrix I I ℝ) := by
    rw [mul_smul_comm, Matrix.nonsing_inv_mul H hdet]
  have h2 : H⁻¹ * ((b⁻¹ • H) * ∑ j ∈ Finset.range N,
      ((4 : ℝ) ^ j)⁻¹ • (dyadicKernel (b⁻¹ • H) j * dyadicKernel (b⁻¹ • H) j)
        + ((4 : ℝ) ^ N)⁻¹ • dyadicKernel (b⁻¹ • H) N) = H⁻¹ := by
    rw [h, mul_one]
  rw [mul_add, ← mul_assoc, hA, smul_mul_assoc, one_mul, mul_smul_comm, Finset.smul_sum] at h2
  unfold dyadicSlice dyadicRemainder
  refine h2.symm.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← mul_inv]

/-- **`MUV9c` (`dyadicRemainder_eq_dyadicSlice_add_dyadicRemainder`).** The remainder at a scale
    is the slice of that scale plus the remainder at the next scale. -/
theorem dyadicRemainder_eq_dyadicSlice_add_dyadicRemainder {H : Matrix I I ℝ}
    (hdet : IsUnit H.det) (b : ℝ) (N : ℕ) :
    dyadicRemainder b H N = dyadicSlice b H N + dyadicRemainder b H (N + 1) := by
  have h1 := inv_eq_sum_dyadicSlice_add_dyadicRemainder hdet b N
  have h2 := inv_eq_sum_dyadicSlice_add_dyadicRemainder hdet b (N + 1)
  rw [Finset.sum_range_succ, add_assoc] at h2
  exact add_left_cancel (h1.symm.trans h2)

theorem dyadicSlice_isSymm {H : Matrix I I ℝ} (hH : H.IsSymm) (b : ℝ) (j : ℕ) :
    (dyadicSlice b H j).IsSymm := by
  have hT := dyadicKernel_isSymm (hH.smul b⁻¹) j
  unfold dyadicSlice
  refine Matrix.IsSymm.smul ?_ _
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, hT.eq]

/-- **`MUV9c` (`dotProduct_dyadicSlice_mulVec`).** The form of a slice is a square: for a
    symmetric `H`, `vᵀ C_j v = (b 4^j)⁻¹ ∑ (T_j v)_i²`. -/
theorem dotProduct_dyadicSlice_mulVec {H : Matrix I I ℝ} (hH : H.IsSymm) (b : ℝ) (j : ℕ)
    (v : I → ℝ) :
    dotProduct v ((dyadicSlice b H j).mulVec v) =
      (b * 4 ^ j)⁻¹ * ∑ i, ((dyadicKernel (b⁻¹ • H) j).mulVec v i) ^ 2 := by
  unfold dyadicSlice
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_mul_self_muv9 (dyadicKernel_isSymm (hH.smul b⁻¹) j)]

omit [DecidableEq I] in
private lemma normalized_forms_muv9 {H : Matrix I I ℝ} {b : ℝ} (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, 0 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) :
    (∀ w : I → ℝ, 0 ≤ dotProduct w ((b⁻¹ • H).mulVec w)) ∧
      ∀ w : I → ℝ, dotProduct w ((b⁻¹ • H).mulVec w) ≤ ∑ i, w i ^ 2 := by
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hAform : ∀ w : I → ℝ,
      dotProduct w ((b⁻¹ • H).mulVec w) = b⁻¹ * dotProduct w (H.mulVec w) := fun w ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [hAform]
    exact mul_nonneg hbi.le (hlo w)
  · rw [hAform]
    calc b⁻¹ * dotProduct w (H.mulVec w) ≤ b⁻¹ * (b * ∑ i, w i ^ 2) :=
          mul_le_mul_of_nonneg_left (hhi w) hbi.le
      _ = ∑ i, w i ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

private lemma dyadicKernel_mulVec_mulVec_muv9 {b : ℝ} (hb : b ≠ 0) (H : Matrix I I ℝ) (j : ℕ)
    (w : I → ℝ) :
    (dyadicKernel (b⁻¹ • H) j).mulVec (H.mulVec w) =
      b • ((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) j).mulVec w := by
  have e1 : dyadicKernel (b⁻¹ • H) j * H = b • ((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) j) := by
    rw [← dyadicKernel_mul_comm_muv9, mul_smul_comm, smul_smul, mul_inv_cancel₀ hb, one_smul]
  rw [Matrix.mulVec_mulVec, e1, Matrix.smul_mulVec]

/-- **`MUV9d` (`dyadicSlice_form_bounds`).** For a symmetric `H` whose form lies between `0` and
    `b ∑ v_i²`, `b > 0`: the form of the slice `C_j` is nonnegative and at most
    `(4^j / b) ∑ v_i²`, and its form at `H v` is at most `(b / 4^j) ∑ v_i²`. -/
theorem dyadicSlice_form_bounds {H : Matrix I I ℝ} (hH : H.IsSymm) {b : ℝ} (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, 0 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) (j : ℕ) (v : I → ℝ) :
    0 ≤ dotProduct v ((dyadicSlice b H j).mulVec v) ∧
    dotProduct v ((dyadicSlice b H j).mulVec v) ≤ (4 ^ j / b) * ∑ i, v i ^ 2 ∧
    dotProduct (H.mulVec v) ((dyadicSlice b H j).mulVec (H.mulVec v)) ≤
      (b / 4 ^ j) * ∑ i, v i ^ 2 := by
  have hA : (b⁻¹ • H).IsSymm := hH.smul b⁻¹
  obtain ⟨h0, h1⟩ := normalized_forms_muv9 hb hlo hhi
  have hb0 : b ≠ 0 := hb.ne'
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have h40 : (4 : ℝ) ^ j ≠ 0 := h4.ne'
  have hc : 0 < (b * 4 ^ j)⁻¹ := inv_pos.mpr (mul_pos hb h4)
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_dyadicSlice_mulVec hH]
    exact mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · rw [dotProduct_dyadicSlice_mulVec hH]
    have hsq : ∑ i, ((dyadicKernel (b⁻¹ • H) j).mulVec v i) ^ 2 ≤
        4 ^ j * (4 ^ j * ∑ i, v i ^ 2) :=
      (dyadicKernel_sq_form_le_muv9 hA h0 h1 j v).trans
        (mul_le_mul_of_nonneg_left (dyadicKernel_form_le_muv9 hA h0 j v) h4.le)
    calc (b * 4 ^ j)⁻¹ * ∑ i, ((dyadicKernel (b⁻¹ • H) j).mulVec v i) ^ 2
        ≤ (b * 4 ^ j)⁻¹ * (4 ^ j * (4 ^ j * ∑ i, v i ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hc.le
      _ = (4 ^ j / b) * ∑ i, v i ^ 2 := by
          field_simp
  · rw [dotProduct_dyadicSlice_mulVec hH]
    have hsum : ∑ i, ((dyadicKernel (b⁻¹ • H) j).mulVec (H.mulVec v) i) ^ 2 =
        b ^ 2 * ∑ i, (((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) j).mulVec v i) ^ 2 := by
      rw [dyadicKernel_mulVec_mulVec_muv9 hb0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hsum]
    calc (b * 4 ^ j)⁻¹ * (b ^ 2 * ∑ i, (((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) j).mulVec v i) ^ 2)
        ≤ (b * 4 ^ j)⁻¹ * (b ^ 2 * ∑ i, v i ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_dyadicKernel_sq_form_le_muv9 hA h0 h1 j v) (sq_nonneg b)) hc.le
      _ = (b / 4 ^ j) * ∑ i, v i ^ 2 := by
          field_simp

private lemma isUnit_det_of_coercive_muv9 {H : Matrix I I ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v)) : IsUnit H.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have h := hlo v
  rw [hv_zero, dotProduct_zero] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  have hi' : v i ≠ 0 := hi
  have hpos : 0 < ∑ k, v k ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg (v k)) ⟨i, Finset.mem_univ i, by positivity⟩
  have hcp := mul_pos hc hpos
  linarith

omit [DecidableEq I] in
private lemma sum_sq_le_of_coercive_muv9 {H : Matrix I I ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v)) (u : I → ℝ) :
    c ^ 2 * ∑ i, u i ^ 2 ≤ ∑ i, (H.mulVec u i) ^ 2 := by
  have hU0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hW0 : 0 ≤ ∑ i, (H.mulVec u i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 : c * ∑ i, u i ^ 2 ≤ ∑ i, u i * H.mulVec u i := hlo u
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (H.mulVec u)
  by_cases hz : ∑ i, u i ^ 2 = 0
  · rw [hz, mul_zero]
    exact hW0
  · have hUpos : 0 < ∑ i, u i ^ 2 := lt_of_le_of_ne hU0 (Ne.symm hz)
    have h2 : (c * ∑ i, u i ^ 2) ^ 2 ≤ (∑ i, u i * H.mulVec u i) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc.le hU0) h1 2
    have h3 : (c * ∑ i, u i ^ 2) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, (H.mulVec u i) ^ 2 := h2.trans hcs
    have e : (c * ∑ i, u i ^ 2) ^ 2 = (∑ i, u i ^ 2) * (c ^ 2 * ∑ i, u i ^ 2) := by ring
    rw [e] at h3
    exact le_of_mul_le_mul_left h3 hUpos

/-- **`MUV9d` (`dyadicRemainder_form_bounds`).** For a symmetric `H` whose form lies between
    `c ∑ v_i²` and `b ∑ v_i²`, `c > 0`: the form of the remainder `R_N` is nonnegative and at
    most `(b / (c² 4^N)) ∑ v_i²`. -/
theorem dyadicRemainder_form_bounds {H : Matrix I I ℝ} (hH : H.IsSymm) {c b : ℝ} (hc : 0 < c)
    (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) (N : ℕ) (v : I → ℝ) :
    0 ≤ dotProduct v ((dyadicRemainder b H N).mulVec v) ∧
    dotProduct v ((dyadicRemainder b H N).mulVec v) ≤ (b / (c ^ 2 * 4 ^ N)) * ∑ i, v i ^ 2 := by
  have hdet := isUnit_det_of_coercive_muv9 hc hlo
  have hlo0 : ∀ w : I → ℝ, 0 ≤ dotProduct w (H.mulVec w) := fun w ↦
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (hlo w)
  have hA : (b⁻¹ • H).IsSymm := hH.smul b⁻¹
  obtain ⟨h0, h1⟩ := normalized_forms_muv9 hb hlo0 hhi
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h4 : (0 : ℝ) < 4 ^ N := by positivity
  have h40 : (4 : ℝ) ^ N ≠ 0 := h4.ne'
  have hHu : H.mulVec (H⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hinvT : (H⁻¹)ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, hH.eq]
  have hform : dotProduct v ((dyadicRemainder b H N).mulVec v) =
      ((4 : ℝ) ^ N)⁻¹ * (b * dotProduct (H⁻¹.mulVec v)
        (((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) N).mulVec (H⁻¹.mulVec v))) := by
    unfold dyadicRemainder
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v H⁻¹, ← Matrix.mulVec_transpose, hinvT]
    have e : (dyadicKernel (b⁻¹ • H) N).mulVec v =
        b • ((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) N).mulVec (H⁻¹.mulVec v) := by
      rw [← dyadicKernel_mulVec_mulVec_muv9 hb0, hHu]
    rw [e, dotProduct_smul, smul_eq_mul]
  obtain ⟨hs0, hs1⟩ := mul_dyadicKernel_form_muv9 hA h0 h1 N (H⁻¹.mulVec v)
  have hu := sum_sq_le_of_coercive_muv9 hc hlo (H⁻¹.mulVec v)
  rw [hHu] at hu
  have hc2 : 0 < c ^ 2 := by positivity
  have hu' : ∑ i, (H⁻¹.mulVec v i) ^ 2 ≤ (∑ i, v i ^ 2) / c ^ 2 := by
    rw [le_div_iff₀ hc2, mul_comm]
    exact hu
  have hi4 : 0 < ((4 : ℝ) ^ N)⁻¹ := inv_pos.mpr h4
  refine ⟨?_, ?_⟩
  · rw [hform]
    exact mul_nonneg hi4.le (mul_nonneg hb.le hs0)
  · rw [hform]
    calc ((4 : ℝ) ^ N)⁻¹ * (b * dotProduct (H⁻¹.mulVec v)
          (((b⁻¹ • H) * dyadicKernel (b⁻¹ • H) N).mulVec (H⁻¹.mulVec v)))
        ≤ ((4 : ℝ) ^ N)⁻¹ * (b * ((∑ i, v i ^ 2) / c ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs1.trans hu') hb.le) hi4.le
      _ = (b / (c ^ 2 * 4 ^ N)) * ∑ i, v i ^ 2 := by
          field_simp

/-! ### The range -/

omit [DecidableEq I] in
private lemma band_mul_muv9 {d : I → I → ℝ} (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {M N : Matrix I I ℝ} {R R' : ℝ} (hM : ∀ x y, R < d x y → M x y = 0)
    (hN : ∀ x y, R' < d x y → N x y = 0) :
    ∀ x y, R + R' < d x y → (M * N) x y = 0 := by
  intro x z hxz
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases h : R < d x y
  · rw [hM x y h, zero_mul]
  · have h' : R' < d y z := by
      have htri := hd_tri x y z
      have hle := not_lt.mp h
      linarith
    rw [hN y z h', mul_zero]

/-- **`MUV9e` (`dyadicKernel_apply_eq_zero_of_lt_dist`).** For a matrix `A` of range `r` in a
    function `d` with `d x x = 0` and the triangle inequality: `T_j` has the range
    `(2^j - 1) r`. -/
theorem dyadicKernel_apply_eq_zero_of_lt_dist (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {A : Matrix I I ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hrange : ∀ x y, r < d x y → A x y = 0) (j : ℕ) :
    ∀ x y, ((2 : ℝ) ^ j - 1) * r < d x y → dyadicKernel A j x y = 0 := by
  induction j with
  | zero =>
    intro x y hxy
    rw [dyadicKernel_zero]
    have hne : x ≠ y := by
      rintro rfl
      rw [hd_self] at hxy
      norm_num at hxy
    exact Matrix.one_apply_ne hne
  | succ j ih =>
    intro x y hxy
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hρ : 0 ≤ ((2 : ℝ) ^ j - 1) * r := mul_nonneg (sub_nonneg.mpr h1) hr
    have hAT := band_mul_muv9 hd_tri hrange ih
    have hQ : ∀ x y, r + ((2 : ℝ) ^ j - 1) * r < d x y →
        (1 - A * dyadicKernel A j) x y = 0 := by
      intro x y h
      have hne : x ≠ y := by
        rintro rfl
        rw [hd_self] at h
        linarith
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, hAT x y h, sub_zero]
    have hTQ := band_mul_muv9 hd_tri ih hQ
    have e : ((2 : ℝ) ^ j - 1) * r + (r + ((2 : ℝ) ^ j - 1) * r) =
        ((2 : ℝ) ^ (j + 1) - 1) * r := by ring
    rw [dyadicKernel_succ, Matrix.smul_apply, hTQ x y (by rw [e]; exact hxy), smul_zero]

/-- **`MUV9e` (`dyadicSlice_apply_eq_zero_of_lt_dist`).** For `H` of range `r`: the slice `C_j`
    has the range `(2^(j+1) - 2) r`. -/
theorem dyadicSlice_apply_eq_zero_of_lt_dist (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {H : Matrix I I ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hrange : ∀ x y, r < d x y → H x y = 0) (b : ℝ) (j : ℕ) :
    ∀ x y, ((2 : ℝ) ^ (j + 1) - 2) * r < d x y → dyadicSlice b H j x y = 0 := by
  intro x y hxy
  have hA : ∀ x y, r < d x y → (b⁻¹ • H) x y = 0 := fun x y h ↦ by
    rw [Matrix.smul_apply, hrange x y h, smul_zero]
  have hT := dyadicKernel_apply_eq_zero_of_lt_dist d hd_self hd_tri hr hA j
  have hTT := band_mul_muv9 hd_tri hT hT
  have e : ((2 : ℝ) ^ j - 1) * r + ((2 : ℝ) ^ j - 1) * r = ((2 : ℝ) ^ (j + 1) - 2) * r := by
    ring
  unfold dyadicSlice
  rw [Matrix.smul_apply, hTT x y (by rw [e]; exact hxy), smul_zero]

/-! ### The slices and the remainder are positive semidefinite -/

omit [Fintype I] [DecidableEq I] in
private lemma isHermitian_of_isSymm_muv9 {M : Matrix I I ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM

/-- **`MUV9f` (`dyadicSlice_posSemidef`).** Every slice of a symmetric matrix is positive
    semidefinite, for every `b ≥ 0`; no bound of the form of the matrix is used. -/
theorem dyadicSlice_posSemidef {H : Matrix I I ℝ} (hH : H.IsSymm) {b : ℝ} (hb : 0 ≤ b)
    (j : ℕ) : (dyadicSlice b H j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm_muv9 (dyadicSlice_isSymm hH b j)) fun x ↦ ?_
  rw [star_trivial, dotProduct_dyadicSlice_mulVec hH]
  have h4 : (0 : ℝ) ≤ 4 ^ j := by positivity
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hb h4))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

theorem dyadicRemainder_isSymm {H : Matrix I I ℝ} (hH : H.IsSymm) (hdet : IsUnit H.det)
    (b : ℝ) (N : ℕ) : (dyadicRemainder b H N).IsSymm := by
  have h := inv_eq_sum_dyadicSlice_add_dyadicRemainder hdet b N
  have hS : (∑ j ∈ Finset.range N, dyadicSlice b H j).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (dyadicSlice_isSymm hH b j).eq
  have hI : (H⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hH.eq]
  have e : dyadicRemainder b H N = H⁻¹ - ∑ j ∈ Finset.range N, dyadicSlice b H j :=
    eq_sub_of_add_eq' h.symm
  rw [e]
  exact hI.sub hS

/-- **`MUV9f` (`dyadicRemainder_posSemidef`).** -/
theorem dyadicRemainder_posSemidef {H : Matrix I I ℝ} (hH : H.IsSymm) {c b : ℝ} (hc : 0 < c)
    (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) (N : ℕ) :
    (dyadicRemainder b H N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm_muv9
      (dyadicRemainder_isSymm hH (isUnit_det_of_coercive_muv9 hc hlo) b N)) fun x ↦ ?_
  rw [star_trivial]
  exact (dyadicRemainder_form_bounds hH hc hb hlo hhi N x).1

/-! ### The statement of the section -/

/-- **`MUV9` (`dyadic_finite_range_decomposition_of_inverse`). THE INVERSE OF A COERCIVE BOUNDED
    SYMMETRIC MATRIX OF FINITE RANGE IS A SUM OF SQUARES OF FINITE RANGE, ONE FOR EACH DYADIC
    SCALE, PLUS A REMAINDER THAT FALLS AS `4^(-N)`.** Let `H` be symmetric with
    `c ∑ v_i² ≤ vᵀ H v ≤ b ∑ v_i²`, `c > 0`, and `H x y = 0` for `d x y > r`, where `d x x = 0`
    and `d` has the triangle inequality. Then `H` is invertible, and for every `N`:
    `H⁻¹ = ∑_{j < N} C_j + R_N`; every `C_j` is symmetric, vanishes at `d x y > (2^(j+1) - 2) r`,
    has `0 ≤ vᵀ C_j v ≤ (4^j / b) ∑ v_i²` and `(H v)ᵀ C_j (H v) ≤ (b / 4^j) ∑ v_i²`; and
    `0 ≤ vᵀ R_N v ≤ (b / (c² 4^N)) ∑ v_i²`. -/
theorem dyadic_finite_range_decomposition_of_inverse
    {H : Matrix I I ℝ} (hH : H.IsSymm) {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2)
    (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {r : ℝ} (hr : 0 ≤ r) (hrange : ∀ x y, r < d x y → H x y = 0) (N : ℕ) :
    IsUnit H.det ∧
    H⁻¹ = ∑ j ∈ Finset.range N, dyadicSlice b H j + dyadicRemainder b H N ∧
    (∀ j : ℕ, (dyadicSlice b H j).IsSymm ∧
      (∀ x y, ((2 : ℝ) ^ (j + 1) - 2) * r < d x y → dyadicSlice b H j x y = 0) ∧
      ∀ v : I → ℝ, 0 ≤ dotProduct v ((dyadicSlice b H j).mulVec v) ∧
        dotProduct v ((dyadicSlice b H j).mulVec v) ≤ (4 ^ j / b) * ∑ i, v i ^ 2 ∧
        dotProduct (H.mulVec v) ((dyadicSlice b H j).mulVec (H.mulVec v)) ≤
          (b / 4 ^ j) * ∑ i, v i ^ 2) ∧
    ∀ v : I → ℝ, 0 ≤ dotProduct v ((dyadicRemainder b H N).mulVec v) ∧
      dotProduct v ((dyadicRemainder b H N).mulVec v) ≤ (b / (c ^ 2 * 4 ^ N)) * ∑ i, v i ^ 2 := by
  have hdet := isUnit_det_of_coercive_muv9 hc hlo
  have hlo0 : ∀ w : I → ℝ, 0 ≤ dotProduct w (H.mulVec w) := fun w ↦
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (hlo w)
  exact ⟨hdet, inv_eq_sum_dyadicSlice_add_dyadicRemainder hdet b N,
    fun j ↦ ⟨dyadicSlice_isSymm hH b j,
      dyadicSlice_apply_eq_zero_of_lt_dist d hd_self hd_tri hr hrange b j,
      fun v ↦ dyadicSlice_form_bounds hH hb hlo0 hhi j v⟩,
    fun v ↦ dyadicRemainder_form_bounds hH hc hb hlo hhi N v⟩

/-! ### The flat form of the non-tree links -/

omit [DecidableEq I] in
private lemma quadFormMat_eq_dotProduct_mulVec_muv9 (M : Matrix I I ℝ) (v : I → ℝ) :
    BalabanMultiscaleDescent4D.quadFormMat M v = dotProduct v (M.mulVec v) := by
  simp only [BalabanMultiscaleDescent4D.quadFormMat, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc]

/-- **`MUV9g` (`nonTreeHessMat_inv_dyadic_finite_range_decomposition`). THE INVERSE OF THE FLAT
    FORM OF THE NON-TREE LINKS, SCALE BY SCALE.** `nonTreeHessMat Nc a` (root 542) is the matrix
    of the squared curls of the plaquettes of the cells plus `a` times the squared stapled means
    of the coarse links, on the non-tree links; root 547 bounds the entries of the inverse of
    `β • nonTreeHessMat Nc a`. For `a > 0`, `β > 0`, on every coarse
    torus, with `H = β • nonTreeHessMat Nc a` and `b = β (3072 + 400 a)`: `H` is invertible, and
    for every `N`, `H⁻¹ = ∑_{j < N} C_j + R_N`, where every slice `C_j` is symmetric, vanishes
    at two indices whose cells are farther apart than `2^(j+1) - 2`, and has a form between `0`
    and `(4^j / b) ∑ v_i²`, with `(H v)ᵀ C_j (H v) ≤ (b / 4^j) ∑ v_i²`; and the form of the
    remainder `R_N` lies between `0` and `(b / (c² 4^N)) ∑ v_i²`, `c = β min (1/46208) (a/32)`.
    The constants hold no size of the torus. -/
theorem nonTreeHessMat_inv_dyadic_finite_range_decomposition
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (N : ℕ) :
    IsUnit (β • nonTreeHessMat Nc a).det ∧
    (β • nonTreeHessMat Nc a)⁻¹ =
      ∑ j ∈ Finset.range N,
          dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j
        + dyadicRemainder (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) N ∧
    (∀ j : ℕ,
      (dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j).IsSymm ∧
      (∀ x y, (2 : ℝ) ^ (j + 1) - 2 < IntraBlockHessianDecay4D.cellInfDist Nc x y →
        dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j x y = 0) ∧
      ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
        0 ≤ dotProduct v
          ((dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j).mulVec v) ∧
        dotProduct v
          ((dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j).mulVec v) ≤
            (4 ^ j / (β * nonTreeUpperConst a)) * ∑ i, v i ^ 2 ∧
        dotProduct ((β • nonTreeHessMat Nc a).mulVec v)
          ((dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j).mulVec
            ((β • nonTreeHessMat Nc a).mulVec v)) ≤
            ((β * nonTreeUpperConst a) / 4 ^ j) * ∑ i, v i ^ 2) ∧
    ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
      0 ≤ dotProduct v
        ((dyadicRemainder (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) N).mulVec v) ∧
      dotProduct v
        ((dyadicRemainder (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) N).mulVec v) ≤
          ((β * nonTreeUpperConst a) / ((β * nonTreeCoercivityConst a) ^ 2 * 4 ^ N)) *
            ∑ i, v i ^ 2 := by
  have hsymm0 : (nonTreeHessMat Nc a).IsSymm :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (nonTreeHessMat_isHermitian Nc a).eq
  have hsymm : (β • nonTreeHessMat Nc a).IsSymm := hsymm0.smul β
  have hform : ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
      dotProduct v ((β • nonTreeHessMat Nc a).mulVec v) =
        β * BalabanMultiscaleDescent4D.quadFormMat (nonTreeHessMat Nc a) v := fun v ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadFormMat_eq_dotProduct_mulVec_muv9]
  obtain ⟨hd_self, _, hd_tri⟩ := IntraBlockHessianDecay4D.cellInfDist_pseudometric (Nc := Nc)
  have h := dyadic_finite_range_decomposition_of_inverse hsymm
    (c := β * nonTreeCoercivityConst a) (b := β * nonTreeUpperConst a)
    (mul_pos hβ (nonTreeCoercivityConst_pos ha))
    (mul_pos hβ (nonTreeCoercivity_lt_upperConst ha.le).2)
    (fun v ↦ by
      rw [hform, mul_assoc]
      exact mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha v).1 hβ.le)
    (fun v ↦ by
      rw [hform, mul_assoc]
      exact mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha v).2 hβ.le)
    (IntraBlockHessianDecay4D.cellInfDist Nc) hd_self hd_tri zero_le_one
    (fun x y hgt ↦ by
      rw [Matrix.smul_apply, IntraBlockHessianDecay4D.nonTreeHessMat_range_one a x y hgt,
        smul_zero]) N
  simpa only [mul_one] using h

end MUV9DyadicScalesOfTheInverse

/-! ## Section 10 (`MUV10`). The Gaussian measure of the inverse, scale by scale -/

section MUV10GaussianMeasureScaleByScale

open ProbabilityTheory

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **`MUV10a` (`multivariateGaussian_zero_add_eq_conv`).** The centred Gaussian measure whose
    covariance is the sum of two positive semidefinite matrices is the convolution of the two
    centred Gaussian measures: a field of the covariance `S₁ + S₂` is the sum of two independent
    fields of the covariances `S₁` and `S₂`. -/
theorem multivariateGaussian_zero_add_eq_conv {S₁ S₂ : Matrix I I ℝ} (h₁ : S₁.PosSemidef)
    (h₂ : S₂.PosSemidef) :
    multivariateGaussian (0 : EuclideanSpace ℝ I) (S₁ + S₂) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) S₁ ∗
        multivariateGaussian (0 : EuclideanSpace ℝ I) S₂ := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_multivariateGaussian (h₁.add h₂), charFun_multivariateGaussian h₁,
    charFun_multivariateGaussian h₂, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

private lemma multivariateGaussian_zero_zero_muv10 :
    multivariateGaussian (0 : EuclideanSpace ℝ I) (0 : Matrix I I ℝ) = Measure.dirac 0 := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
  simp

/-- **`MUV10b` (`dyadicSliceGaussian`).** The convolution of the centred Gaussian measures of
    the first `N` slices of the inverse of `H`: the law of the sum of `N` independent fields,
    one for each slice. -/
def dyadicSliceGaussian (b : ℝ) (H : Matrix I I ℝ) : ℕ → Measure (EuclideanSpace ℝ I)
  | 0 => Measure.dirac 0
  | N + 1 => dyadicSliceGaussian b H N ∗
      multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H N)

theorem dyadicSliceGaussian_zero (b : ℝ) (H : Matrix I I ℝ) :
    dyadicSliceGaussian b H 0 = Measure.dirac 0 := rfl

theorem dyadicSliceGaussian_succ (b : ℝ) (H : Matrix I I ℝ) (N : ℕ) :
    dyadicSliceGaussian b H (N + 1) = dyadicSliceGaussian b H N ∗
      multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H N) := rfl

/-- **`MUV10b` (`dyadicSliceGaussian_eq`).** For a symmetric `H` and `b ≥ 0`: the law of the sum
    of the first `N` independent slice fields is the centred Gaussian measure whose covariance
    is the sum of the first `N` slices. -/
theorem dyadicSliceGaussian_eq {H : Matrix I I ℝ} (hH : H.IsSymm) {b : ℝ} (hb : 0 ≤ b)
    (N : ℕ) :
    dyadicSliceGaussian b H N =
      multivariateGaussian (0 : EuclideanSpace ℝ I) (∑ j ∈ Finset.range N, dyadicSlice b H j) := by
  induction N with
  | zero =>
    rw [dyadicSliceGaussian_zero, Finset.sum_range_zero, multivariateGaussian_zero_zero_muv10]
  | succ N ih =>
    rw [dyadicSliceGaussian_succ, ih, Finset.sum_range_succ,
      multivariateGaussian_zero_add_eq_conv
        (Matrix.posSemidef_sum _ fun j _ ↦ dyadicSlice_posSemidef hH hb j)
        (dyadicSlice_posSemidef hH hb N)]

/-- **`MUV10c` (`multivariateGaussian_dyadicRemainder_eq_conv`). THE STEP OF ONE SCALE OF THE
    GAUSSIAN MEASURE.** For a symmetric `H` with `c ∑ v_i² ≤ vᵀ H v ≤ b ∑ v_i²`, `c > 0`: the
    centred Gaussian measure of the remainder `R_N` is the convolution of the centred Gaussian
    measure of the slice `C_N` and that of the remainder `R_(N+1)`. -/
theorem multivariateGaussian_dyadicRemainder_eq_conv {H : Matrix I I ℝ} (hH : H.IsSymm)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) (N : ℕ) :
    multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicRemainder b H N) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H N) ∗
        multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicRemainder b H (N + 1)) := by
  have hdet := isUnit_det_of_coercive_muv9 hc hlo
  rw [← multivariateGaussian_zero_add_eq_conv (dyadicSlice_posSemidef hH hb.le N)
      (dyadicRemainder_posSemidef hH hc hb hlo hhi (N + 1)),
    ← dyadicRemainder_eq_dyadicSlice_add_dyadicRemainder hdet b N]

/-- **`MUV10` (`multivariateGaussian_inv_eq_dyadicSliceGaussian_conv`). THE GAUSSIAN MEASURE OF
    THE INVERSE, SCALE BY SCALE.** For a symmetric `H` with `c ∑ v_i² ≤ vᵀ H v ≤ b ∑ v_i²`,
    `c > 0`, and every `N`: the centred Gaussian measure of the covariance `H⁻¹` is the
    convolution of the laws of `N` independent centred Gaussian fields, of the covariances
    `C_0, …, C_(N-1)`, and of the centred Gaussian measure of the remainder `R_N`. -/
theorem multivariateGaussian_inv_eq_dyadicSliceGaussian_conv {H : Matrix I I ℝ} (hH : H.IsSymm)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) (N : ℕ) :
    multivariateGaussian (0 : EuclideanSpace ℝ I) H⁻¹ =
      dyadicSliceGaussian b H N ∗
        multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicRemainder b H N) := by
  have hdet := isUnit_det_of_coercive_muv9 hc hlo
  rw [dyadicSliceGaussian_eq hH hb.le N,
    ← multivariateGaussian_zero_add_eq_conv
      (Matrix.posSemidef_sum _ fun j _ ↦ dyadicSlice_posSemidef hH hb.le j)
      (dyadicRemainder_posSemidef hH hc hb hlo hhi N),
    ← inv_eq_sum_dyadicSlice_add_dyadicRemainder hdet b N]

/-- **`MUV10d` (`dyadicFluctuationStep`).** The step of the scale `2 ^ N` on a function `F` of
    the field: at the field `ψ`, the integral of `F (ψ + ζ)` over the field `ζ` of the slice
    `C_N`. -/
def dyadicFluctuationStep (b : ℝ) (H : Matrix I I ℝ) (N : ℕ) (F : EuclideanSpace ℝ I → ℝ)
    (ψ : EuclideanSpace ℝ I) : ℝ :=
  ∫ ζ, F (ψ + ζ) ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H N))

/-- **`MUV10d` (`integral_multivariateGaussian_dyadicRemainder`). THE INTEGRAL AFTER THE STEP OF
    ONE SCALE.** With the hypotheses of `MUV10c`, for a function `F` integrable against the
    Gaussian measure of `R_N`: its integral is the integral of its step
    `dyadicFluctuationStep b H N F` against the Gaussian measure of `R_(N+1)`. -/
theorem integral_multivariateGaussian_dyadicRemainder {H : Matrix I I ℝ} (hH : H.IsSymm)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hlo : ∀ v : I → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (H.mulVec v))
    (hhi : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ b * ∑ i, v i ^ 2) (N : ℕ)
    {F : EuclideanSpace ℝ I → ℝ}
    (hF : Integrable F (multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicRemainder b H N))) :
    ∫ φ, F φ ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicRemainder b H N)) =
      ∫ ψ, dyadicFluctuationStep b H N F ψ
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicRemainder b H (N + 1))) := by
  have h := multivariateGaussian_dyadicRemainder_eq_conv hH hc hb hlo hhi N
  rw [Measure.conv_comm] at h
  rw [h] at hF ⊢
  exact integral_conv hF

end MUV10GaussianMeasureScaleByScale

/-! ## Section 11 (`MUV11`). A field of finite range on independent coordinates -/

section MUV11FieldOfFiniteRangeOnIndependentCoordinates

open ProbabilityTheory
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D

section General

variable {I : Type*} [Fintype I]

open Classical in
/-- **`MUV11a` (`rangeNbhd`).** The coordinates within `ρ` of a coordinate of `S`. -/
def rangeNbhd (d : I → I → ℝ) (ρ : ℝ) (S : Finset I) : Finset I :=
  Finset.univ.filter fun y ↦ ∃ x ∈ S, d x y ≤ ρ

theorem mem_rangeNbhd {d : I → I → ℝ} {ρ : ℝ} {S : Finset I} {y : I} :
    y ∈ rangeNbhd d ρ S ↔ ∃ x ∈ S, d x y ≤ ρ := by
  unfold rangeNbhd
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

/-- **`MUV11a` (`mulVec_apply_eq_of_eq_on_rangeNbhd`).** For a matrix `B` of range `ρ`: the
    value of `B ξ` at a coordinate of `S` is a function of the coordinates of `ξ` within `ρ` of
    `S`. -/
theorem mulVec_apply_eq_of_eq_on_rangeNbhd {d : I → I → ℝ} {B : Matrix I I ℝ} {ρ : ℝ}
    (hB : ∀ x y, ρ < d x y → B x y = 0) {S : Finset I} {ξ ξ' : I → ℝ}
    (h : ∀ y ∈ rangeNbhd d ρ S, ξ y = ξ' y) {x : I} (hx : x ∈ S) :
    B.mulVec ξ x = B.mulVec ξ' x := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : d x y ≤ ρ
  · rw [h y (mem_rangeNbhd.mpr ⟨x, hx, hxy⟩)]
  · rw [hB x y (not_le.mp hxy), zero_mul, zero_mul]

private lemma measurable_mulVec_muv11 (B : Matrix I I ℝ) :
    Measurable fun ξ : I → ℝ ↦ B.mulVec ξ := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun y _ ↦
    (measurable_pi_apply y : Measurable fun ξ : I → ℝ ↦ ξ y).const_mul (B x y)

/-- **`MUV11b` (`integral_mul_mulVec_of_separated`). A FIELD OF FINITE RANGE ON INDEPENDENT
    COORDINATES: FUNCTIONS OF THE FIELD ON TWO SETS FARTHER APART THAN TWICE THE RANGE ARE
    INDEPENDENT.** One probability measure `ν` on `ℝ` at every coordinate, a matrix `B` with
    `B x y = 0` for `d x y > ρ` (`d` symmetric, with the triangle inequality), two sets `S`,
    `T` with `d x y > 2 ρ` for `x ∈ S`, `y ∈ T`, a measurable function `F₁` of the values of a
    field on `S` and a measurable function `F₂` of its values on `T`: the integral of
    `F₁ (B ξ) F₂ (B ξ)` against the product measure is the product of the two integrals. -/
theorem integral_mul_mulVec_of_separated (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (d : I → I → ℝ) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {B : Matrix I I ℝ} {ρ : ℝ}
    (hB : ∀ x y, ρ < d x y → B x y = 0) {S T : Finset I}
    (hsep : ∀ x ∈ S, ∀ y ∈ T, 2 * ρ < d x y) {F₁ F₂ : (I → ℝ) → ℝ} (hF₁ : Measurable F₁)
    (hF₂ : Measurable F₂) (h₁ : ∀ φ φ', (∀ x ∈ S, φ x = φ' x) → F₁ φ = F₁ φ')
    (h₂ : ∀ φ φ', (∀ x ∈ T, φ x = φ' x) → F₂ φ = F₂ φ') :
    ∫ ξ, F₁ (B.mulVec ξ) * F₂ (B.mulVec ξ) ∂(Measure.pi fun _ : I ↦ ν) =
      (∫ ξ, F₁ (B.mulVec ξ) ∂(Measure.pi fun _ : I ↦ ν)) *
        ∫ ξ, F₂ (B.mulVec ξ) ∂(Measure.pi fun _ : I ↦ ν) := by
  have hdisj : Disjoint (rangeNbhd d ρ S) (rangeNbhd d ρ T) := by
    refine Finset.disjoint_left.mpr fun y hyS hyT ↦ ?_
    obtain ⟨x, hx, hxy⟩ := mem_rangeNbhd.mp hyS
    obtain ⟨x', hx', hx'y⟩ := mem_rangeNbhd.mp hyT
    have h1 := hd_tri x y x'
    have h2 := hsep x hx x' hx'
    rw [hd_symm y x'] at h1
    linarith
  exact integral_mul_of_disjoint ν hdisj (hF₁.comp (measurable_mulVec_muv11 B))
    (hF₂.comp (measurable_mulVec_muv11 B))
    (fun ξ ξ' h ↦ h₁ _ _ fun x hx ↦ mulVec_apply_eq_of_eq_on_rangeNbhd hB h hx)
    (fun ξ ξ' h ↦ h₂ _ _ fun x hx ↦ mulVec_apply_eq_of_eq_on_rangeNbhd hB h hx)

/-- **`MUV11c` (`localWeights_comp_mulVec`). LOCAL WEIGHTS OF A FIELD OF FINITE RANGE ARE LOCAL
    WEIGHTS OF THE INDEPENDENT COORDINATES, WITH THE SUPPORTS WIDENED BY THE RANGE.** For local
    weights `w p` with the supports `supp p` (root 1423) and a matrix `B` of range `ρ ≥ 0`: the
    weights `ξ ↦ w p (B ξ)` are local weights with the supports `rangeNbhd d ρ (supp p)`. -/
theorem localWeights_comp_mulVec {P : Type*} (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0)
    {B : Matrix I I ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ x y, ρ < d x y → B x y = 0)
    {supp : P → Finset I} {w : P → (I → ℝ) → ℝ} (hw : LocalWeights supp w) :
    LocalWeights (fun p ↦ rangeNbhd d ρ (supp p)) (fun p ξ ↦ w p (B.mulVec ξ)) where
  nonempty p := by
    obtain ⟨x, hx⟩ := hw.nonempty p
    exact ⟨x, mem_rangeNbhd.mpr ⟨x, hx, by rw [hd_self]; exact hρ⟩⟩
  meas p := (hw.meas p).comp (measurable_mulVec_muv11 B)
  dep p ξ ξ' h := hw.dep p _ _ fun x hx ↦ mulVec_apply_eq_of_eq_on_rangeNbhd hB h hx
  pos p ξ := hw.pos p _
  bdd p := by
    obtain ⟨C, hC⟩ := hw.bdd p
    exact ⟨C, fun ξ ↦ hC _⟩

private lemma dotProduct_mulVec_symm_muv11 {B : Matrix I I ℝ} (hB : B.IsSymm) (u w : I → ℝ) :
    dotProduct u (B.mulVec w) = dotProduct w (B.mulVec u) := by
  rw [Matrix.dotProduct_mulVec u B w, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]

private lemma dotProduct_mulVec_mul_self_muv11 {B : Matrix I I ℝ} (hB : B.IsSymm) (v : I → ℝ) :
    dotProduct v ((B * B).mulVec v) = dotProduct (B.mulVec v) (B.mulVec v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v B, ← Matrix.mulVec_transpose, hB.eq]

end General

section Gaussian

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **`MUV11d` (`map_pi_gaussianReal_mulVec_eq_multivariateGaussian`).** For a symmetric matrix
    `B`: the law of `B ξ`, for independent standard Gaussian coordinates `ξ`, is the centred
    Gaussian measure of the covariance `B * B`. -/
theorem map_pi_gaussianReal_mulVec_eq_multivariateGaussian {B : Matrix I I ℝ} (hB : B.IsSymm) :
    (Measure.pi fun _ : I ↦ gaussianReal 0 1).map (fun ξ ↦ WithLp.toLp 2 (B.mulVec ξ)) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) (B * B) := by
  have hPSD : (B * B).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hB.eq] at h
  have hfun : (fun ξ : I → ℝ ↦ WithLp.toLp 2 (B.mulVec ξ)) =
      (⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) B)) ∘ (WithLp.toLp 2) := by
    funext ξ
    exact (Matrix.toEuclideanCLM_toLp B ξ).symm
  rw [hfun, ← Measure.map_map ?_ ?_, map_pi_eq_stdGaussian]
  · refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hsa : ∀ x : EuclideanSpace ℝ I,
        inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) B x) t =
          inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) B t) := fun x ↦
      (real_inner_comm _ _).trans ((Matrix.inner_toEuclideanCLM B t x).trans
        ((dotProduct_mulVec_symm_muv11 hB _ _).trans (Matrix.inner_toEuclideanCLM B x t).symm))
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B t‖ ^ 2 =
        dotProduct (WithLp.ofLp t) ((B * B).mulVec (WithLp.ofLp t)) :=
      (real_inner_self_eq_norm_sq _).symm.trans
        ((Matrix.inner_toEuclideanCLM B _ t).trans (dotProduct_mulVec_mul_self_muv11 hB _).symm)
    rw [charFun_multivariateGaussian hPSD, charFun_apply,
      integral_map (Measurable.aemeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop))]
    simp_rw [hsa]
    rw [← charFun_apply, charFun_stdGaussian]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [← hnorm, Complex.ofReal_pow]
    ring
  · fun_prop
  · fun_prop

/-- **`MUV11e` (`dyadicFieldKernel`).** The matrix `(b 4^j)^(-1/2) T_j`, whose square is the
    slice `C_j`. -/
def dyadicFieldKernel (b : ℝ) (H : Matrix I I ℝ) (j : ℕ) : Matrix I I ℝ :=
  Real.sqrt ((b * 4 ^ j)⁻¹) • dyadicKernel (b⁻¹ • H) j

theorem dyadicFieldKernel_isSymm {H : Matrix I I ℝ} (hH : H.IsSymm) (b : ℝ) (j : ℕ) :
    (dyadicFieldKernel b H j).IsSymm :=
  (dyadicKernel_isSymm (hH.smul b⁻¹) j).smul _

theorem dyadicFieldKernel_mul_self {b : ℝ} (hb : 0 ≤ b) (H : Matrix I I ℝ) (j : ℕ) :
    dyadicFieldKernel b H j * dyadicFieldKernel b H j = dyadicSlice b H j := by
  have h4 : (0 : ℝ) ≤ 4 ^ j := by positivity
  unfold dyadicFieldKernel dyadicSlice
  rw [smul_mul_smul_comm, Real.mul_self_sqrt (inv_nonneg.mpr (mul_nonneg hb h4))]

theorem dyadicFieldKernel_apply_eq_zero_of_lt_dist (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {H : Matrix I I ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hrange : ∀ x y, r < d x y → H x y = 0) (b : ℝ) (j : ℕ) :
    ∀ x y, ((2 : ℝ) ^ j - 1) * r < d x y → dyadicFieldKernel b H j x y = 0 := by
  intro x y hxy
  have hA : ∀ x y, r < d x y → (b⁻¹ • H) x y = 0 := fun x y h ↦ by
    rw [Matrix.smul_apply, hrange x y h, smul_zero]
  unfold dyadicFieldKernel
  rw [Matrix.smul_apply, dyadicKernel_apply_eq_zero_of_lt_dist d hd_self hd_tri hr hA j x y hxy,
    smul_zero]

/-- **`MUV11e` (`map_pi_gaussianReal_dyadicFieldKernel_eq`). THE FIELD OF ONE SCALE.** For a
    symmetric `H` and `b ≥ 0`: the centred Gaussian measure of the slice `C_j` is the law of
    `(b 4^j)^(-1/2) T_j ξ` for independent standard Gaussian coordinates `ξ`. -/
theorem map_pi_gaussianReal_dyadicFieldKernel_eq {H : Matrix I I ℝ} (hH : H.IsSymm) {b : ℝ}
    (hb : 0 ≤ b) (j : ℕ) :
    (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
        (fun ξ ↦ WithLp.toLp 2 ((dyadicFieldKernel b H j).mulVec ξ)) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H j) := by
  rw [map_pi_gaussianReal_mulVec_eq_multivariateGaussian (dyadicFieldKernel_isSymm hH b j),
    dyadicFieldKernel_mul_self hb]

/-- **`MUV11e` (`integral_multivariateGaussian_dyadicSlice_eq`).** The integral of a measurable
    function of the field against the Gaussian measure of the slice `C_j` is its integral at
    `(b 4^j)^(-1/2) T_j ξ` against the product of the standard Gaussian measures. -/
theorem integral_multivariateGaussian_dyadicSlice_eq {H : Matrix I I ℝ} (hH : H.IsSymm)
    {b : ℝ} (hb : 0 ≤ b) (j : ℕ) {G : (I → ℝ) → ℝ} (hG : Measurable G) :
    ∫ φ, G (WithLp.ofLp φ)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H j)) =
      ∫ ξ, G ((dyadicFieldKernel b H j).mulVec ξ) ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  rw [← map_pi_gaussianReal_dyadicFieldKernel_eq hH hb j]
  exact integral_map
    (((WithLp.measurable_toLp 2 (I → ℝ)).comp
      (measurable_mulVec_muv11 (dyadicFieldKernel b H j))).aemeasurable)
    ((hG.comp (WithLp.measurable_ofLp 2 (I → ℝ))).aestronglyMeasurable)

/-- **`MUV11` (`integral_mul_multivariateGaussian_dyadicSlice_of_separated`). THE FIELD OF THE
    SCALE `2 ^ j` IS INDEPENDENT ON TWO SETS FARTHER APART THAN `2 (2^j - 1) r`.** Let `H` be
    symmetric with `H x y = 0` for `d x y > r` (`d` symmetric, `d x x = 0`, with the triangle
    inequality), `b ≥ 0`, and let `S`, `T` have `d x y > 2 (2^j - 1) r` for `x ∈ S`, `y ∈ T`.
    For a measurable function `F₁` of the values of the field on `S` and a measurable function
    `F₂` of its values on `T`, against the centred Gaussian measure of the slice `C_j`: the
    integral of `F₁ F₂` is the product of the two integrals. -/
theorem integral_mul_multivariateGaussian_dyadicSlice_of_separated {H : Matrix I I ℝ}
    (hH : H.IsSymm) {b : ℝ} (hb : 0 ≤ b) (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {r : ℝ}
    (hr : 0 ≤ r) (hrange : ∀ x y, r < d x y → H x y = 0) (j : ℕ) {S T : Finset I}
    (hsep : ∀ x ∈ S, ∀ y ∈ T, 2 * (((2 : ℝ) ^ j - 1) * r) < d x y) {F₁ F₂ : (I → ℝ) → ℝ}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (h₁ : ∀ φ φ', (∀ x ∈ S, φ x = φ' x) → F₁ φ = F₁ φ')
    (h₂ : ∀ φ φ', (∀ x ∈ T, φ x = φ' x) → F₂ φ = F₂ φ') :
    ∫ φ, F₁ (WithLp.ofLp φ) * F₂ (WithLp.ofLp φ)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H j)) =
      (∫ φ, F₁ (WithLp.ofLp φ)
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H j))) *
        ∫ φ, F₂ (WithLp.ofLp φ)
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H j)) := by
  have e1 := integral_multivariateGaussian_dyadicSlice_eq hH hb j
    (G := fun φ ↦ F₁ φ * F₂ φ) (hF₁.mul hF₂)
  have e2 := integral_multivariateGaussian_dyadicSlice_eq hH hb j hF₁
  have e3 := integral_multivariateGaussian_dyadicSlice_eq hH hb j hF₂
  rw [e1, e2, e3]
  exact integral_mul_mulVec_of_separated (gaussianReal 0 1) d hd_symm hd_tri
    (dyadicFieldKernel_apply_eq_zero_of_lt_dist d hd_self hd_tri hr hrange b j) hsep hF₁ hF₂
    h₁ h₂

/-- **`MUV11` (`dyadicFluctuationStep_mul_of_separated`). THE STEP OF ONE SCALE IS
    MULTIPLICATIVE ON FUNCTIONS OF THE FIELD ON TWO SEPARATED SETS.** With the hypotheses of the
    statement before this one, at the scale `2 ^ N`: for a measurable function `F₁` of the
    values of the field on `S` and a measurable function `F₂` of its values on `T`, at every
    field `ψ`, the step of `F₁ F₂` is the product of the step of `F₁` and the step of `F₂`. -/
theorem dyadicFluctuationStep_mul_of_separated {H : Matrix I I ℝ} (hH : H.IsSymm) {b : ℝ}
    (hb : 0 ≤ b) (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {r : ℝ} (hr : 0 ≤ r)
    (hrange : ∀ x y, r < d x y → H x y = 0) (N : ℕ) {S T : Finset I}
    (hsep : ∀ x ∈ S, ∀ y ∈ T, 2 * (((2 : ℝ) ^ N - 1) * r) < d x y) {F₁ F₂ : (I → ℝ) → ℝ}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (h₁ : ∀ φ φ', (∀ x ∈ S, φ x = φ' x) → F₁ φ = F₁ φ')
    (h₂ : ∀ φ φ', (∀ x ∈ T, φ x = φ' x) → F₂ φ = F₂ φ') (ψ : EuclideanSpace ℝ I) :
    dyadicFluctuationStep b H N (fun φ ↦ F₁ (WithLp.ofLp φ) * F₂ (WithLp.ofLp φ)) ψ =
      dyadicFluctuationStep b H N (fun φ ↦ F₁ (WithLp.ofLp φ)) ψ *
        dyadicFluctuationStep b H N (fun φ ↦ F₂ (WithLp.ofLp φ)) ψ := by
  unfold dyadicFluctuationStep
  exact integral_mul_multivariateGaussian_dyadicSlice_of_separated hH hb d hd_self hd_symm
    hd_tri hr hrange N hsep (F₁ := fun φ ↦ F₁ (WithLp.ofLp ψ + φ))
    (F₂ := fun φ ↦ F₂ (WithLp.ofLp ψ + φ))
    (hF₁.comp (measurable_const_add (WithLp.ofLp ψ)))
    (hF₂.comp (measurable_const_add (WithLp.ofLp ψ)))
    (fun φ φ' hφ ↦ h₁ _ _ fun x hx ↦ by rw [Pi.add_apply, Pi.add_apply, hφ x hx])
    (fun φ φ' hφ ↦ h₂ _ _ fun x hx ↦ by rw [Pi.add_apply, Pi.add_apply, hφ x hx])

/-- **`MUV11f` (`integral_prod_multivariateGaussian_dyadicSlice_eq_setZ`). THE INTEGRAL OF A
    PRODUCT OF WEIGHTS AGAINST THE FIELD OF ONE SCALE IS A TOTAL OF ROOT 1423.** For a symmetric
    `H`, `b ≥ 0` and measurable weights `w p` of the field: the integral of the product of the
    weights against the centred Gaussian measure of the slice `C_j` is the total `setZ` of all
    the coordinates, for the standard Gaussian measure at every coordinate, of the weights
    `ξ ↦ w p ((b 4^j)^(-1/2) T_j ξ)`, with any supports. -/
theorem integral_prod_multivariateGaussian_dyadicSlice_eq_setZ {P : Type*} [Fintype P]
    {H : Matrix I I ℝ} (hH : H.IsSymm) {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (supp : P → Finset I)
    {w : P → (I → ℝ) → ℝ} (hw : ∀ p, Measurable (w p)) :
    ∫ φ, ∏ p, w p (WithLp.ofLp φ)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (dyadicSlice b H j)) =
      setZ (gaussianReal 0 1) supp (fun p ξ ↦ w p ((dyadicFieldKernel b H j).mulVec ξ))
        Finset.univ := by
  rw [setZ_univ,
    integral_multivariateGaussian_dyadicSlice_eq hH hb j
      (Finset.measurable_prod _ fun p _ ↦ hw p)]

/-- **`MUV11f` (`localWeights_dyadicFieldKernel`). LOCAL WEIGHTS OF THE FIELD OF ONE SCALE.** For
    `H` with `H x y = 0` at `d x y > r` and local weights `w p` of the field with the supports
    `supp p` (root 1423): the weights `ξ ↦ w p ((b 4^j)^(-1/2) T_j ξ)` are local weights of the
    coordinates with the supports `rangeNbhd d ((2^j - 1) r) (supp p)`. -/
theorem localWeights_dyadicFieldKernel {P : Type*} (d : I → I → ℝ) (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {H : Matrix I I ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hrange : ∀ x y, r < d x y → H x y = 0) (b : ℝ) (j : ℕ) {supp : P → Finset I}
    {w : P → (I → ℝ) → ℝ} (hw : LocalWeights supp w) :
    LocalWeights (fun p ↦ rangeNbhd d (((2 : ℝ) ^ j - 1) * r) (supp p))
      (fun p ξ ↦ w p ((dyadicFieldKernel b H j).mulVec ξ)) :=
  localWeights_comp_mulVec d hd_self
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hr)
    (dyadicFieldKernel_apply_eq_zero_of_lt_dist d hd_self hd_tri hr hrange b j) hw

/-- **`MUV11g` (`integral_mul_multivariateGaussian_nonTreeHessMat_dyadicSlice_of_separated`). THE
    FIELD OF THE SCALE `2 ^ j` OF THE FLAT FORM OF THE NON-TREE LINKS.** For `a ≥ 0`, `β ≥ 0`, on
    every coarse torus, against the centred Gaussian measure of the slice `C_j` of
    `β • nonTreeHessMat Nc a` at `b = β (3072 + 400 a)`: a measurable function of the field on a
    set `S` of indices and a measurable function of the field on a set `T` are independent when
    the cells of every index of `S` and of every index of `T` are farther apart than
    `2 (2^j - 1)`. -/
theorem integral_mul_multivariateGaussian_nonTreeHessMat_dyadicSlice_of_separated
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (j : ℕ)
    {S T : Finset (Site4D Nc × CellNonTreeIdx)}
    (hsep : ∀ x ∈ S, ∀ y ∈ T,
      2 * ((2 : ℝ) ^ j - 1) < IntraBlockHessianDecay4D.cellInfDist Nc x y)
    {F₁ F₂ : (Site4D Nc × CellNonTreeIdx → ℝ) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (h₁ : ∀ φ φ', (∀ x ∈ S, φ x = φ' x) → F₁ φ = F₁ φ')
    (h₂ : ∀ φ φ', (∀ x ∈ T, φ x = φ' x) → F₂ φ = F₂ φ') :
    ∫ φ, F₁ (WithLp.ofLp φ) * F₂ (WithLp.ofLp φ)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Site4D Nc × CellNonTreeIdx))
          (dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j)) =
      (∫ φ, F₁ (WithLp.ofLp φ)
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Site4D Nc × CellNonTreeIdx))
            (dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j))) *
        ∫ φ, F₂ (WithLp.ofLp φ)
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Site4D Nc × CellNonTreeIdx))
            (dyadicSlice (β * nonTreeUpperConst a) (β • nonTreeHessMat Nc a) j)) := by
  obtain ⟨hd_self, hd_symm, hd_tri⟩ :=
    IntraBlockHessianDecay4D.cellInfDist_pseudometric (Nc := Nc)
  have hsymm0 : (nonTreeHessMat Nc a).IsSymm :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (nonTreeHessMat_isHermitian Nc a).eq
  exact integral_mul_multivariateGaussian_dyadicSlice_of_separated (hsymm0.smul β)
    (mul_nonneg hβ (nonTreeCoercivity_lt_upperConst ha).2.le)
    (IntraBlockHessianDecay4D.cellInfDist Nc) hd_self hd_symm hd_tri zero_le_one
    (fun x y hgt ↦ by
      rw [Matrix.smul_apply, IntraBlockHessianDecay4D.nonTreeHessMat_range_one a x y hgt,
        smul_zero]) j
    (fun x hx y hy ↦ by
      rw [mul_one]
      exact hsep x hx y hy) hF₁ hF₂ h₁ h₂

end Gaussian

end MUV11FieldOfFiniteRangeOnIndependentCoordinates

end

end Aperanton.MultiscaleUVRGBlockPolymerEngine4D
