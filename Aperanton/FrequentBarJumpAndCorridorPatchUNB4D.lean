/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SublevelSlopeOnFrequentSides4D
import Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

/-!
# Derivative-Free Frequent Bar-Step `(UNB)`, Large-Side `#9 BC*`-Omitting Corridor, & Tapered
# Rough-Set Crossover Weld (`Aperanton.FrequentBarJumpAndCorridorPatchUNB4D`)

Manual `(UNB)` proof piece (`FBJC1`–`FBJC4`), targeting the open `(UNB)` hypothesis on `HEAD`:

1. **`FBJC1` (Derivative-Free One-Point Sublevel Jump Form of `(UNB)`):**
   Proves the weakest sufficient hypothesis on file for `(UNB)` (`HCOMP_ROWS` lines `127–134`):
   - `lastColdOf_dyadic_tendsto_of_bar_steps_on` & `unboundedCold_of_bar_steps_on`: if at the
     doublings `k ∈ J` a single-point bar evaluation
     `swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) ≤ 1 / 75`
     holds with `∑_{k ∈ J} δ k = +∞`, then `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`
     and `UnboundedCold (cubicDefect G L.carrier.rep)` hold (requiring zero derivative bounds and
     zero interval quantification over `β`);
   - `unboundedCold_of_bar_step_frequently`: one positive step `δ > 0` satisfying the bar at
     `lastColdOf G L (2 ^ k * M) + δ` for infinitely many `k` (`∃ᶠ k in atTop`) gives `(UNB)`;
   - `lastColdOf_add_le_double_of_open_stretch`, `unboundedCold_of_open_bar_steps_on`, and
     `unboundedCold_of_slopes_on_factors_through_open_bar_steps`: proves that `FS5`
     (`unboundedCold_of_slopes_on`) strictly factors through the derivative-free open-stretch bar
     jump theorem;
   - `eventually_bar_gt_seventy_five_of_not_unboundedCold`: if `¬ UnboundedCold`, then for every
     `M > 0` and every `δ > 0`, eventually `1 / 75 < swapDefect4D (lastColdOf (2 ^ k * M) + δ)
     (2 ^ k * M)`.
2. **`FBJC2` (`#9 BC*`-Omitting Corridor & Arbitrary Large-Side Threshold Relaxation of `CTEW3b`):**
   Defines `bcStarOmittingCorridor4D` (`T.Φ_loc ≠ singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)`),
   discharges `CTEW3b`'s `hinit` premise unconditionally (`bcStarOmittingCorridor4D_of_zeroPatch`),
   and proves `largeSide_corridor_unboundedCold_of_firstCrossing` and
   `bcStarOmitting_largeSide_unboundedCold_4D`, relaxing `CTEW3b`'s `8 * r₀ ≤ M₀` quantification to
   `max (8 * r₀) M_poinc_min ≤ M₀` for any finite side threshold `M_poinc_min : ℕ` (resolving the
   `m_patch < 8 * r₀` obstruction against large mesoscopic Tapered-Knabe patch sizes `m_patch`).
3. **`FBJC3` (Archimedean Mesoscopic Patch Choice & `TTCD2l` Fenced Rough-Set Weld into `FBJC2`):**
   Defines `taperedRoughSetGap4D`, proves `exists_mesoscopic_patch_side_for_positive_tb_gap`
   (for every `2 ≤ r₀`, `0 < σ_bar`, `0 ≤ v`, and `4 * (4 * (r₀ + 1)^8) + 2 * v < θ`, there exists
   `m_patch > r₀` with `0 < taperedRoughSetGap4D r₀ m_patch σ_bar θ v`), and proves
   `tapered_roughSet_corridor_unboundedCold_4D`, welding `TTCD2l`
   (`window_dressedCutMid_poincare_of_fenced_roughSet_tb`) at `M_poinc_min = m_patch + 1` into
   `bcStarOmitting_largeSide_unboundedCold_4D` to yield `(UNB)`.
4. **`FBJC4` (`fbjc_four_foil_separation_and_candor_4D`):**
   Rule 15.6 four-foil separation bundle (`4D U(1)` compact torus defect > `1 / 80` and unbounded,
   `¬ SimplyConnectedSpace (SONGroup 3)`, `#9 BC*` inside the `18 / 5` sup-ball yet excluded by
   `bcStarOmittingCorridor4D` while bare-Wilson `0` is accepted, and the one-point contrapositive).

## Attribution & Candor (`W = 0` on classical tools)

Monotone dyadic telescoping, Archimedean threshold selection, and Tapered-Knabe / Lyapunov Barta
gluing carry `W = 0`.

## What this file does not prove

- In `FBJC1`, the one-point bar jump `swapDefect4D (lastColdOf (2 ^ k * M) + δ k) (2 ^ k * M) ≤
  1 / 75` for `k ∈ J` with `∑_{k ∈ J} δ k = +∞` is taken as an explicit hypothesis; no unconditional
  bound on `swapDefect4D` is proved here.
- In `FBJC2`–`FBJC3`, the corridor-preserving RG step `hstep_tube` and the fenced good-outside
  patch floor `σ` + rough-set Lyapunov drift `V` on `dressedCutMidBoltzmann4D` across `[β_floor,
  β_target]` are explicit hypotheses; they are not discharged unconditionally on 4D non-abelian
  `ymExpect4D` here.
- `(UNB)` is not proved; `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
  is not proved.
-/

set_option autoImplicit false

namespace Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

noncomputable section

/-! ## Section 1 (`FBJC1`): Derivative-Free One-Point Sublevel Jump Form of `(UNB)` -/

section DerivativeFreeJump

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`FBJC1a` (`lastColdOf_dyadic_tendsto_of_bar_steps_on`):**
    Derivative-free series form on `lastColdOf`: if at the doublings `k ∈ J`, the swap defect at the
    single shifted coupling `lastColdOf G L (2 ^ k * M) + δ k` is at most `1 / 75`, and the partial
    sums of `δ` over `J` tend to `+∞`, then `lastColdOf G L (2 ^ k * M) → +∞`. -/
theorem lastColdOf_dyadic_tendsto_of_bar_steps_on
    {M : ℕ} (hM : 0 < M) (J : Set ℕ) (δ : ℕ → ℝ)
    (hbar : ∀ k ∈ J,
      swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) ≤
        1 / 75)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop := by
  have hgain : ∀ k ∈ J,
      lastColdOf G L (2 ^ k * M) + δ k ≤ lastColdOf G L (2 * (2 ^ k * M)) :=
    fun k hk ↦ lastColdOf_add_le_double G L (Nat.mul_pos (pow_pos two_pos k) hM) (hbar k hk)
  exact tendsto_atTop_mono (lastColdOf_dyadic_ge_on G L hM J δ hgain)
    (tendsto_atTop_add_const_left _ _ hdiv)

/-- **`FBJC1b` (`unboundedCold_of_bar_steps_on`):**
    Weakest derivative-free series hypothesis on file for `(UNB)`: single-point bar evaluations
    `swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) ≤ 1 / 75`
    for `k ∈ J` with `∑_{k ∈ J} δ k = +∞` yield both `UnboundedCold (swapDefect4D ...)` and
    `UnboundedCold (cubicDefect ...)`. -/
theorem unboundedCold_of_bar_steps_on
    {M : ℕ} (hM : 0 < M) (J : Set ℕ) (δ : ℕ → ℝ)
    (hbar : ∀ k ∈ J,
      swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) ≤
        1 / 75)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G L.carrier.rep) := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM
      (lastColdOf_dyadic_tendsto_of_bar_steps_on G L hM J δ hbar hdiv)
  exact ⟨hunb, (unboundedCold_cubicDefect_iff_swapDefect4D G L.carrier.rep).mpr hunb⟩

/-- **`FBJC1c` (`unboundedCold_of_bar_step_frequently`):**
    Derivative-free frequent-doubling form: one positive jump `δ > 0` satisfying
    `swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75`
    for infinitely many `k` (`∃ᶠ k in atTop`) gives `(UNB)` for both `swapDefect4D` and
    `cubicDefect`. -/
theorem unboundedCold_of_bar_step_frequently
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    (hfreq : ∃ᶠ k : ℕ in atTop,
      swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤
        1 / 75) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G L.carrier.rep) := by
  let J : Set ℕ := {k : ℕ |
    swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75}
  have hJ : J.Infinite := Nat.frequently_atTop_iff_infinite.mp hfreq
  exact unboundedCold_of_bar_steps_on G L hM J (fun _ ↦ δ) (fun _ hk ↦ hk)
    (tendsto_sum_indicator_const_of_infinite hJ hδ)

/-- **`FBJC1d` (`lastColdOf_add_le_double_of_open_stretch`):**
    Open-stretch jump closure: if `swapDefect4D (lastColdOf N + ε) N ≤ 1 / 75` holds for every
    `0 ≤ ε < δ` (`0 < δ`), then `lastColdOf G L N + δ ≤ lastColdOf G L (2 * N)`. -/
theorem lastColdOf_add_le_double_of_open_stretch
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hstretch : ∀ ε : ℝ, 0 ≤ ε → ε < δ →
      swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + ε) N ≤ 1 / 75) :
    lastColdOf G L N + δ ≤ lastColdOf G L (2 * N) := by
  have hstep : ∀ ε : ℝ, 0 ≤ ε → ε < δ →
      lastColdOf G L N + ε ≤ lastColdOf G L (2 * N) :=
    fun ε h0 h1 ↦ lastColdOf_add_le_double G L hN (hstretch ε h0 h1)
  by_contra hcon
  have hcon' : lastColdOf G L (2 * N) < lastColdOf G L N + δ := not_le.mp hcon
  have hbase := hstep 0 le_rfl hδ
  have hmid := hstep ((lastColdOf G L (2 * N) - lastColdOf G L N + δ) / 2)
    (by linarith) (by linarith)
  linarith

/-- **`FBJC1e` (`unboundedCold_of_open_bar_steps_on`):**
    Open-stretch series form: if `δ k > 0` for `k ∈ J`, `swapDefect4D (lastColdOf (2 ^ k * M) + ε)
    (2 ^ k * M) ≤ 1 / 75` for all `0 ≤ ε < δ k`, and `∑_{k ∈ J} δ k = +∞`, then `(UNB)` holds. -/
theorem unboundedCold_of_open_bar_steps_on
    {M : ℕ} (hM : 0 < M) (J : Set ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ k ∈ J, 0 < δ k)
    (hstretch : ∀ k ∈ J, ∀ ε : ℝ, 0 ≤ ε → ε < δ k →
      swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + ε) (2 ^ k * M) ≤
        1 / 75)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G L.carrier.rep) := by
  have hgain : ∀ k ∈ J,
      lastColdOf G L (2 ^ k * M) + δ k ≤ lastColdOf G L (2 * (2 ^ k * M)) :=
    fun k hk ↦ lastColdOf_add_le_double_of_open_stretch G L
      (Nat.mul_pos (pow_pos two_pos k) hM) (hδ k hk) (hstretch k hk)
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop :=
    tendsto_atTop_mono (lastColdOf_dyadic_ge_on G L hM J δ hgain)
      (tendsto_atTop_add_const_left _ _ hdiv)
  have hunb := RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM htend
  exact ⟨hunb, (unboundedCold_cubicDefect_iff_swapDefect4D G L.carrier.rep).mpr hunb⟩

/-- **`FBJC1f` (`unboundedCold_of_slopes_on_factors_through_open_bar_steps`):**
    Certifies that `FS5` (`SublevelSlopeOnFrequentSides4D.unboundedCold_of_slopes_on`) strictly
    factors through the derivative-free open-stretch jump `unboundedCold_of_open_bar_steps_on`
    at `δ k = 1 / (1200 * K k)`. -/
theorem unboundedCold_of_slopes_on_factors_through_open_bar_steps
    {M : ℕ} (hM : 0 < M) (J : Set ℕ) (K : ℕ → ℝ)
    (hK : ∀ k ∈ J, 0 < K k)
    (hslope : ∀ k ∈ J, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K k)
    (hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
      atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G L.carrier.rep) :=
  unboundedCold_of_open_bar_steps_on G L hM J (fun j : ℕ ↦ 1 / (1200 * K j))
    (fun k hk ↦ one_div_pos.mpr (mul_pos (by norm_num) (hK k hk)))
    (fun k hk ε hε0 hε1 ↦ general_defect_le_of_sublevel_slope G L
      (Nat.mul_pos (pow_pos two_pos k) hM) (hK k hk) (hslope k hk) hε0 hε1)
    hdiv

/-- **`FBJC1g` (`eventually_bar_gt_seventy_five_of_not_unboundedCold`):**
    One-point contrapositive of `FBJC1c`: if `(UNB)` fails, then for every base side `M > 0` and
    every positive step `δ > 0`, at all sufficiently large `k` the single coupling
    `lastColdOf G L (2 ^ k * M) + δ` already pushes `swapDefect4D` strictly above `1 / 75`. -/
theorem eventually_bar_gt_seventy_five_of_not_unboundedCold
    {M : ℕ} (hM : 0 < M)
    (hnot : ¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      1 / 75 <
        swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) := by
  by_contra h
  have hfreq := (not_eventually.mp h).mono fun k hk ↦ not_lt.mp hk
  exact hnot (unboundedCold_of_bar_step_frequently G L hM hδ hfreq).1

end DerivativeFreeJump

/-! ## Section 2 (`FBJC2`): `#9 BC*`-Omitting Corridor & Large-Side Relaxation of `CTEW3b` -/

/-- Canonical `#9 BC*`-omitting corridor predicate (`Reading Log §62.41 (2)` & `§62.42 (2b)`),
    with zero hardcoded `β_A ≤ 0` cone: excludes the `#9 BC*` single-site adjoint patch
    `singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)`. -/
def bcStarOmittingCorridor4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (B_Φ : ℝ)
    (M₀ : ℕ) [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀) : Prop :=
  T.Φ_loc ≠ singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)

/-- **`FBJC2a` (`bcStarOmittingCorridor4D_of_zeroPatch`):**
    Unconditionally discharges `CTEW3b`'s `hinit` premise for `bcStarOmittingCorridor4D`: every
    record with bare-Wilson zero patch (`T₀.Φ_loc = fun _ ↦ 0`) lies inside
    `bcStarOmittingCorridor4D`, while any record carrying `singleSiteAdjointPatch4D F r₀ hr₀
    (9 / 10)` is excluded. -/
theorem bcStarOmittingCorridor4D_of_zeroPatch
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) {B_Φ : ℝ}
    (M₀ : ℕ) [NeZero M₀]
    (T₀ : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀)
    (hzero : T₀.Φ_loc = (fun _ ↦ 0)) :
    bcStarOmittingCorridor4D G d F r₀ hr₀ B_Φ M₀ T₀ := by
  unfold bcStarOmittingCorridor4D
  rw [hzero]
  have hbc := (bcStar_in_ball_and_corridor_strictly_weaker_4D G F r₀ hr₀
    (B_Φ := B_Φ) (C_rect := 0) (β_floor := 0) (β_target := 0) (γ₀ := 1)).2.1.2.2
  exact Ne.symm hbc

/-- **`FBJC2b` (`not_bcStarOmittingCorridor4D_of_bcStar`):**
    Any exit-tube record whose local patch equals `singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)` is
    refused by `bcStarOmittingCorridor4D`. -/
theorem not_bcStarOmittingCorridor4D_of_bcStar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) {B_Φ : ℝ}
    (M₀ : ℕ) [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀)
    (hbc : T.Φ_loc = singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)) :
    ¬ bcStarOmittingCorridor4D G d F r₀ hr₀ B_Φ M₀ T := by
  unfold bcStarOmittingCorridor4D
  exact not_not.mpr hbc

/-- **`FBJC2c` (`largeSide_corridor_unboundedCold_of_firstCrossing`):**
    Arbitrary large-side threshold relaxation of `CTEW3b`
    (`exitTube_scoped_unboundedCold_of_firstCrossing`): allows `hinit`, `hstep_tube`, and
    `hwin_poinc_corridor` to hold only above an arbitrary finite base-side threshold
    `M_poinc_min : ℕ` (`max (8 * r₀) M_poinc_min ≤ M₀`), eliminating the `m_patch < 8 * r₀`
    obstruction when welding mesoscopic Tapered-Knabe patches of side `m_patch ≥ 8 * r₀`. -/
theorem largeSide_corridor_unboundedCold_of_firstCrossing
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ M_poinc_min : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (InCorridor : ∀ (M₀ : ℕ) [NeZero M₀],
      GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀ → Prop)
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hinit : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) M_poinc_min ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T₀ : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T₀.β_bare = β_bare → T₀.sharpnesses = [] → T₀.β_eff = β_bare →
        T₀.c_rect = 0 → T₀.Φ_loc = (fun _ ↦ 0) →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T₀ →
        InCorridor M₀ T₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) M_poinc_min ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T →
        InCorridor M₀ T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T' ∧
          InCorridor M₀ T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc_corridor : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) M_poinc_min ≤ M₀ →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect T →
        InCorridor M₀ T →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f)) :
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, _, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  have hevery_hot : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 := by
    intro β_bare hhot N_min
    let M₀ : ℕ := max (max M_min M_poinc_min) (N_min + 1)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
    have hM_ge_both : max M_min M_poinc_min ≤ M₀ := le_max_left _ _
    have hM_ge_min : M_min ≤ M₀ := (le_max_left M_min M_poinc_min).trans hM_ge_both
    have hM_ge_poinc : M_poinc_min ≤ M₀ := (le_max_right M_min M_poinc_min).trans hM_ge_both
    have hmax_le : max (8 * r₀) M_poinc_min ≤ M₀ :=
      max_le (h8r_min.trans hM_ge_min) hM_ge_poinc
    obtain ⟨m, T_m, _, hTm_bare, hTm_len, hTm_tube, hTm_corr⟩ :=
      generalRangeExit_first_crossing_in_corridor G_sc F_sc r₀ M₀ hr₀ (InCorridor M₀)
        hBΦ hC_rect hfloor_nn hc_lo hcle hwin hhot
        (hinit M₀ hmax_le hhot) (hstep_tube M₀ hmax_le hhot)
    have hβeff_abs : |T_m.β_eff| ≤ β_target :=
      abs_le.mpr ⟨by linarith [hTm_tube.hβ_lo], hTm_tube.hβ_hi⟩
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM_ge_min hβeff_abs hTm_tube.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc_corridor M₀ hmax_le T_m hTm_tube hTm_corr
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ T_m hTm_tube hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    let N : ℕ := 2 ^ m * M₀
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge_M₀ : M₀ ≤ N := by
      dsimp [N]
      calc M₀ = 1 * M₀ := (one_mul M₀).symm
        _ ≤ 2 ^ m * M₀ := Nat.mul_le_mul_right M₀ h2m_pos
    have hN_ge_Nmin : N_min ≤ N :=
      (Nat.le_succ N_min).trans ((le_max_right _ (N_min + 1)).trans hN_ge_M₀)
    have hN_pos : 0 < N := lt_of_lt_of_le hM₀_pos hN_ge_M₀
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTm_bare, hTm_len]
    exact ⟨N, hN_ge_Nmin, hN_pos, htd_eq ▸ htd_cold⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro β_min
    let β_bare : ℝ := max β_min (β_target + 1)
    have hhot : β_target < β_bare := lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
    obtain ⟨N, _, hN_pos, hswap⟩ := hevery_hot hhot 1
    exact ⟨β_bare, le_max_left _ _, N, hN_pos, hswap⟩
  exact ⟨hunb_swap, (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap⟩

/-- **`FBJC2d` (`bcStarOmitting_largeSide_unboundedCold_4D`):**
    Specializes `FBJC2c` to `bcStarOmittingCorridor4D`, discharging `hinit` unconditionally via
    `FBJC2a` (`bcStarOmittingCorridor4D_of_zeroPatch`). -/
theorem bcStarOmitting_largeSide_unboundedCold_4D
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ M_poinc_min : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) M_poinc_min ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T →
        bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ M₀ T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T' ∧
          bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ M₀ T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc_corridor : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) M_poinc_min ≤ M₀ →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect T →
        bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ M₀ T →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f)) :
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) :=
  largeSide_corridor_unboundedCold_of_firstCrossing G_sc F_sc r₀ M_poinc_min hr₀
    (bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ)
    hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ₀
    (fun M₀ _ _ _ _ T₀ _ _ _ _ hzero _ ↦
      bcStarOmittingCorridor4D_of_zeroPatch G_sc F_sc r₀ hr₀ M₀ T₀ hzero)
    hstep_tube hwin_poinc_corridor

/-! ## Section 3 (`FBJC3`): Archimedean Mesoscopic Patch Choice & `TTCD2l` Weld into `FBJC2` -/

/-- Exact Tapered-Knabe + rough-set Lyapunov heat-bath gap expression from `TTCD2l`
    (`window_dressedCutMid_poincare_of_fenced_roughSet_tb`). -/
def taperedRoughSetGap4D (r₀ m_patch : ℕ) (σ_bar θ v : ℝ) : ℝ :=
  (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
      (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
    (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
      (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
      (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ))

/-- **`FBJC3a` (`exists_mesoscopic_patch_side_for_positive_tb_gap`):**
    Resolves the Tapered-Knabe boundary leak vs patch-floor trade-off by Archimedean choice of
    `m_patch`: whenever `2 ≤ r₀`, `0 < σ_bar`, `0 ≤ v`, and
    `4 * (4 * (r₀ + 1)^8) + 2 * v < θ`, there exists a finite mesoscopic patch side `m_patch > r₀`
    with `0 < taperedRoughSetGap4D r₀ m_patch σ_bar θ v`. -/
theorem exists_mesoscopic_patch_side_for_positive_tb_gap
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {σ_bar θ v : ℝ} (hσ_pos : 0 < σ_bar) (hv_nn : 0 ≤ v)
    (hθ_gt : 4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v < θ) :
    ∃ m_patch : ℕ, r₀ < m_patch ∧ 0 < taperedRoughSetGap4D r₀ m_patch σ_bar θ v := by
  set D_r : ℝ := 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8
  have hDr_pos : 0 < D_r := by dsimp [D_r]; positivity
  have hθ_pos : 0 < θ := by linarith
  have h1_sub_pos : 0 < 1 - (4 * D_r + 2 * v) / θ := by
    rw [sub_pos, div_lt_one hθ_pos]
    exact hθ_gt
  set A_pos : ℝ := (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 * (1 - (4 * D_r + 2 * v) / θ)
  have hA_pos : 0 < A_pos := by dsimp [A_pos]; positivity
  set B_leak : ℝ := 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 * D_r
  have hB_nn : 0 ≤ B_leak := by dsimp [B_leak]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (B_leak / (A_pos / 2)))
  let m_patch : ℕ := max (r₀ + 1) k
  have hrm : r₀ < m_patch := lt_of_lt_of_le (Nat.lt_succ_self r₀) (le_max_left _ _)
  have hk_le : (k : ℝ) ≤ (m_patch : ℝ) := by exact_mod_cast le_max_right (r₀ + 1) k
  have hm1_pos : (0 : ℝ) < (m_patch : ℝ) + 1 := by positivity
  have hm1_gt : Real.sqrt (B_leak / (A_pos / 2)) < (m_patch : ℝ) + 1 := by linarith
  have hsq_gt : B_leak / (A_pos / 2) < ((m_patch : ℝ) + 1) ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt (B_leak / (A_pos / 2)) := Real.sqrt_nonneg _
    have h1 : (Real.sqrt (B_leak / (A_pos / 2))) ^ 2 < ((m_patch : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ hm1_gt hsqrt_nn two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg hB_nn (by positivity))] at h1
  have hleak_lt : B_leak / ((m_patch : ℝ) + 1) ^ 2 < A_pos / 2 := by
    rw [div_lt_iff₀ (pow_pos hm1_pos 2)]
    have h2 := (div_lt_iff₀ (half_pos hA_pos)).mp hsq_gt
    linarith
  have hleak_eq :
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) * D_r =
        B_leak / ((m_patch : ℝ) + 1) ^ 2 := by
    dsimp [B_leak]; ring
  have hnum_pos :
      0 < A_pos - (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) * D_r := by
    rw [hleak_eq]; linarith
  have hden_pos : 0 < 1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ := by positivity
  refine ⟨m_patch, hrm, ?_⟩
  unfold taperedRoughSetGap4D
  exact div_pos hnum_pos hden_pos

private lemma m_patch_lt_boxHalf4D_of_succ_le {m_patch M₀ : ℕ} (hle : m_patch + 1 ≤ M₀)
    (ρ : Fin 4) : m_patch < boxHalf4D M₀ ρ := by
  fin_cases ρ <;> simp [boxHalf4D] <;> omega

private lemma m_patch_lt_boxFull4D_of_succ_le {m_patch M₀ : ℕ} (hle : m_patch + 1 ≤ M₀)
    (ρ : Fin 4) : m_patch < boxFull4D M₀ ρ := by
  fin_cases ρ <;> simp [boxFull4D] <;> omega

/-- **`FBJC3b` (`tapered_roughSet_corridor_unboundedCold_4D`):**
    Welds `TTCD2l` (`window_dressedCutMid_poincare_of_fenced_roughSet_tb`) at `M_poinc_min =
    m_patch + 1` directly into `FBJC2d` (`bcStarOmitting_largeSide_unboundedCold_4D`): for any
    mesoscopic patch side `m_patch > r₀` with `0 < taperedRoughSetGap4D r₀ m_patch σ_bar θ v`
    (guaranteed to exist by `FBJC3a`), fenced good-outside patch Poincaré data `σ` and rough-set
    Lyapunov drift data `V` on `bcStarOmittingCorridor4D` yield `(UNB)` for both `swapDefect4D`
    and `cubicDefect`. -/
theorem tapered_roughSet_corridor_unboundedCold_4D
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ m_patch : ℕ) (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch)
    {B_Φ C_rect β_floor β_target c_lo c_hi σ_bar θ v : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (hγ_pos : 0 < taperedRoughSetGap4D r₀ m_patch σ_bar θ v)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) (m_patch + 1) ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T →
        bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ M₀ T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T' ∧
          bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ M₀ T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (htb_box : ∀ (M₀ : ℕ) [NeZero M₀], max (8 * r₀) (m_patch + 1) ≤ M₀ →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect T →
        bcStarOmittingCorridor4D G_sc d_sc F_sc r₀ hr₀ B_Φ M₀ T →
        ∀ (N : Fin 4 → ℕ) [∀ ρ, NeZero (N ρ)],
          (N = boxHalf4D M₀ ∨ N = boxFull4D M₀) →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∃ (σ : Site4D N → (Link4D N → G_sc) → ℝ) (Kσ : ℝ)
              (V : Link4D N → (Link4D N → G_sc) → ℝ) (m_v M_v : ℝ),
              (∀ x₀ : Site4D N, Measure.Obs (σ x₀) Kσ) ∧
              (∀ (x₀ : Site4D N) (ω : Link4D N → G_sc), 0 ≤ σ x₀ ω) ∧
              (∀ (x₀ : Site4D N) (ω : Link4D N → G_sc)
                (τ_p : cubeLinkPatch4D m_patch x₀ → G_sc),
                σ x₀ (patchUpdate ω τ_p) = σ x₀ ω) ∧
              (∀ (x₀ : Site4D N) (ω : Link4D N → G_sc)
                {h : (cubeLinkPatch4D m_patch x₀ → G_sc) → ℝ} {Kh : ℝ},
                Measure.Obs h Kh →
                (σ x₀ ω) ^ 2 * gibbsVar (probHaar G_sc)
                    (fun τ_p : cubeLinkPatch4D m_patch x₀ → G_sc ↦
                      dressedCutMidBoltzmann4D (N := N) M₀ F_sc.wilsonPlaq
                        T.β_eff T.c_rect T.Φ_loc τ u (patchUpdate ω τ_p)) h ≤
                  heatBathDirichlet (probHaar G_sc)
                    (fun τ_p : cubeLinkPatch4D m_patch x₀ → G_sc ↦
                      dressedCutMidBoltzmann4D (N := N) M₀ F_sc.wilsonPlaq
                        T.β_eff T.c_rect T.Φ_loc τ u (patchUpdate ω τ_p)) h) ∧
              (∀ e : Link4D N, Measure.Weight (V e) m_v M_v) ∧
              (∀ (e : Link4D N) (ω : Link4D N → G_sc),
                taperedRootGapAvg (sineTaper4DTorus N m_patch)
                  ((Real.cos ((Real.pi / ((m_patch : ℝ) + 1)) / 2) /
                    Real.sin ((Real.pi / ((m_patch : ℝ) + 1)) / 2)) ^ 4) σ e ω < σ_bar →
                θ * V e ω ≤ ∑ e' : Link4D N,
                  (V e ω - Measure.condExp (probHaar G_sc)
                    (dressedCutMidBoltzmann4D (N := N) M₀ F_sc.wilsonPlaq
                      T.β_eff T.c_rect T.Φ_loc τ u) e' (V e) ω)) ∧
              (∀ (e : Link4D N) (ω : Link4D N → G_sc),
                -v * V e ω ≤ ∑ e' : Link4D N,
                  (V e ω - Measure.condExp (probHaar G_sc)
                    (dressedCutMidBoltzmann4D (N := N) M₀ F_sc.wilsonPlaq
                      T.β_eff T.c_rect T.Φ_loc τ u) e' (V e) ω))) :
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  refine bcStarOmitting_largeSide_unboundedCold_4D G_sc F_sc r₀ (m_patch + 1) hr₀
    hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ_pos hstep_tube ?_
  intro M₀ _ hM₀ T htube hcorr
  have hm_le : m_patch + 1 ≤ M₀ := (le_max_right (8 * r₀) (m_patch + 1)).trans hM₀
  have hβ_mem : T.β_eff ∈ Set.Icc β_floor β_target := ⟨htube.hβ_lo, htube.hβ_hi⟩
  have hw_bd : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ (d_sc : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G_sc F_sc.rep g
  refine ⟨?_, ?_⟩
  · intro τ hτ u hu f Kf hf _
    obtain ⟨σ, Kσ, V, m_v, M_v, hσ_obs, hσ_nn, hσ_out, hpoinc_out, hV, hdrift_R, hdrift_all⟩ :=
      htb_box M₀ hM₀ T htube hcorr (boxHalf4D M₀) (Or.inl rfl) τ hτ u hu
    exact window_dressedCutMid_poincare_of_fenced_roughSet_tb hr₀ hrm
      (m_patch_lt_boxHalf4D_of_succ_le hm_le) F_sc.continuous_wilsonPlaq hw_bd
      hβ_mem T.c_rect T.hΦ_cont htube.hΦ_bd τ u hσ_pos hθ_pos hv_nn
      σ hσ_obs hσ_nn hσ_out hpoinc_out V hV hdrift_R hdrift_all hγ_pos hf
  · intro τ hτ u hu f Kf hf _
    obtain ⟨σ, Kσ, V, m_v, M_v, hσ_obs, hσ_nn, hσ_out, hpoinc_out, hV, hdrift_R, hdrift_all⟩ :=
      htb_box M₀ hM₀ T htube hcorr (boxFull4D M₀) (Or.inr rfl) τ hτ u hu
    exact window_dressedCutMid_poincare_of_fenced_roughSet_tb hr₀ hrm
      (m_patch_lt_boxFull4D_of_succ_le hm_le) F_sc.continuous_wilsonPlaq hw_bd
      hβ_mem T.c_rect T.hΦ_cont htube.hΦ_bd τ u hσ_pos hθ_pos hv_nn
      σ hσ_obs hσ_nn hσ_out hpoinc_out V hV hdrift_R hdrift_all hγ_pos hf

/-! ## Section 4 (`FBJC4`): Four-Foil Separation & Candor Theorem (Rule 15.6) -/

/-- **`FBJC4` (`fbjc_four_foil_separation_and_candor_4D`):**
    Rule 15.6 four-foil separation bundle:
    1. Compact-torus `4D U(1)` Gaussian OS defect exceeds `1 / 80` for all `β ≥ 1 / (4 π)` and is
       unbounded above;
    2. Periodic `SO(3)` fails `[SimplyConnectedSpace]` (`¬ SimplyConnectedSpace (SONGroup 3)`);
    3. On every simple Lie group `(G, L)` (`2 ≤ r₀`, `[NeZero M₀]`), `#9 BC*` sits inside the
       `18 / 5` sup-ball yet is refused by `bcStarOmittingCorridor4D`, whereas any zero-patch
       record is accepted;
    4. If `¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`, every `M > 0` and `δ > 0`
       eventually exceeds `1 / 75` at `lastColdOf G L (2 ^ k * M) + δ`. -/
theorem fbjc_four_foil_separation_and_candor_4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (FC : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {B_Φ : ℝ} {T_time : ℕ} (hT : 1 ≤ T_time) :
    (∀ {β : ℝ}, 1 / (4 * Real.pi) ≤ β →
      1 / 80 < u1CompactTorusOSDefect4D T_time (2 * T_time) β) ∧
    (∀ B : ℝ, ∃ β : ℝ, 0 < β ∧ B ≤ u1CompactTorusOSDefect4D T_time (2 * T_time) β) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ P : PatchLinkIdx r₀ → G,
      |singleSiteAdjointPatch4D FC r₀ hr₀ (9 / 10) P| ≤ 18 / 5) ∧
    (∀ T₀ : GeneralRangeCoupledExitTheory G d FC r₀ B_Φ M₀,
      T₀.Φ_loc = (fun _ ↦ 0) →
      bcStarOmittingCorridor4D G d FC r₀ hr₀ B_Φ M₀ T₀) ∧
    (∀ T_bc : GeneralRangeCoupledExitTheory G d FC r₀ B_Φ M₀,
      T_bc.Φ_loc = singleSiteAdjointPatch4D FC r₀ hr₀ (9 / 10) →
      ¬ bcStarOmittingCorridor4D G d FC r₀ hr₀ B_Φ M₀ T_bc) ∧
    (¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
      ∀ {M : ℕ}, 0 < M → ∀ {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          1 / 75 <
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M)) := by
  have hctew := ctew_candor_fence_4D G FC r₀ hr₀ hT
  refine ⟨hctew.1, hctew.2.1, hctew.2.2.1, hctew.2.2.2.2.2.1,
    fun T₀ hz ↦ bcStarOmittingCorridor4D_of_zeroPatch G FC r₀ hr₀ M₀ T₀ hz,
    fun T_bc hbc ↦ not_bcStarOmittingCorridor4D_of_bcStar G FC r₀ hr₀ M₀ T_bc hbc,
    fun hnot _ hM _ hδ ↦ eventually_bar_gt_seventy_five_of_not_unboundedCold G L hM hnot hδ⟩

end

end Aperanton.FrequentBarJumpAndCorridorPatchUNB4D
