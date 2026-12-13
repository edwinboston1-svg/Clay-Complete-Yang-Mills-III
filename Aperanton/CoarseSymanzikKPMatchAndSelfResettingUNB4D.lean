/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Side-After-`B` (`§9CE`) Single-Cube Symanzik/Peierls Decomposition, Self-Resetting
# `1 / 45 → 1 / 80` Elimination of Summable Two-Loop Step Budgets, and All-20-Family Welds
# (`Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D`, `CSKP1`–`CSKP4`)

`W = 0`: Duhamel mean-value interpolation, torus shift covariance, harmonic-series divergence, and
strong induction are classical; only the concrete 4D lattice decomposition, the `§9CE` side-after-
`0 < B` quantifier repair, and the self-resetting RG architecture are earned here.

## Summary of Results (`#118` & `#187` / `§9CE` / `§9CW` Row 7, `CSKP1`–`CSKP4`)

1. **`CSKP1` (`combineCubeCumulantAndPeierls`, `cskp_duhamel_singleCube_translation_cancel`,
   `IsAdmissibleGradedKPHalfSide`, `cskpCombRho`, `KlineCoarseSymanzikKPMatchSideAfterHyp`,
   `cold_of_coarseSymanzikKPMatch_data_and_sideAfter_unb`,
   `KlineLocalCubeVarianceAndPeierlsSideAfterHyp`,
   `klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls`):**
   - Proves via `dressedSwapDefect4D_to_wilson_tilted_le` +
     `tilted_bulk_sum_cancels_of_shift_invariant` that translation-covariant single-cube terms
     cancel all `O(L_c^4)` bulk vacuum expectations identically (`2 * 8 L_c^4 - 16 L_c^4 = 0`),
     leaving only `16 * L_c^4 * sup_t |E_{half,t}[r_h 0] - E_{full,t}[r_f 0]| + 2 * B_wh + B_wf`.
   - Incorporates the `§9CE.A.3` / `§9CE.B.6` / `§9CW` Row 7 quantifier repair: both
     `KlineCoarseSymanzikKPMatchSideAfterHyp` and `KlineLocalCubeVarianceAndPeierlsSideAfterHyp`
     choose the admissible half-side `L_half` **after** `0 < B` (`∀ {B : ℝ}, 0 < B → ∃ L_half, ...`,
     immune to `exists_hot_threshold_of`), prove arbitrarily large admissible half-sides
     `∀ L_min, ∃ L_half ≥ L_min`, and absorb local diameter-`2` `O(1 / β^2)` Symanzik cumulants
     into `cskpCombRho` to yield `UnboundedCold` (`swapDefect4D` & `cubicDefect`).
2. **`CSKP2` (`selfResetting_singleStep_bar_and_harmonic_contrast`, `SelfResettingStepUNBSystem`,
   `unboundedCold_of_selfResettingStep_without_summability`):**
   - Interleaves `swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth` (`OSBC5f`, `16 ×` reset to
     `≤ 1 / 80`) inside every RG step (`≤ 7 / 720` or `≤ 131 / 6300` via `32 ×` `carrier_far`),
     contrasted with un-reset `O(1 / β_j)` harmonic divergence, and proves in both curried and
     bundled forms that `SelfResettingStepUNBSystem` implies `UnboundedCold` without summability.
3. **`CSKP3` (`CoverLayer3ATransferCleanHyp`, `TwoLoopStride5SelfResettingColdHyp`,
   `grounded_and_clayComplete_of_localCubePeierls_or_selfResetting`):**
   - Bridges `KlineLocalCubeVarianceAndPeierlsSideAfterHyp`, `SelfResettingStepUNBSystem`, and
     `CompactPostBulkDressedColdHyp` (`IDDP3c`) to `Nonempty (GroundedYangMills4D G L)`, and proves
     in both curried and bundled forms that stride-5 `≤ 7 / 720` reset steps discharge `hcold_sc`
     on every rung `m : ℕ` and weld `J2` to `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and
     `ClayCompleteFaithfulYangMills4D`.
4. **`CSKP4` (`cskp_su2_su3_duhamel_selfResetting_and_harmonic_anchor`):**
   Unconditional `Rule 15.6` verification across `SUNGroup 2`, `#P1 SUNGroup 3`, and `SONGroup 3`.

## What this file does not prove

* `KlineCoarseSymanzikKPMatchSideAfterHyp`, `KlineLocalCubeVarianceAndPeierlsSideAfterHyp`,
  `SelfResettingStepUNBSystem`, and `TwoLoopStride5SelfResettingColdHyp` are conditional
  hypotheses. Per `§9CE.A.4` (`§9BH`) and `§9CE.B.7`–`8`, side-after-`B` coarse matching lies
  between cold boxes at two bars at the same coupling (it does not shorten `(UNB)`), and stride-5
  reset steps bound `1 / 16`-side boxes at bar `1 / 45` on the same schedule (not weaker than
  `hcold_sc`).
* `(UNB)` is not proved; `hcold_sc` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not
  proved; and the four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVOctaveScales4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagOSDatum
open Aperanton.SwapDefectEnlargement
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

noncomputable section

/-! ## Section 1 (`CSKP1`): Duhamel Cancellation & Side-After-`0 < B` (`§9CE`) Symanzik/Peierls -/

/-- Absorbs a local diameter-`2` coarse-cube Symanzik plaquette-pair cumulant
`r_sym : (PatchLinkIdx 2 → G) → ℝ` into a Peierls polymer hierarchy `w_peierls` at `k = 2` via
`embedPatchIdx` (`0` dependent casts). -/
def combineCubeCumulantAndPeierls {G : Type*}
    (r_sym : (PatchLinkIdx 2 → G) → ℝ)
    (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (k : ℕ) (P : PatchLinkIdx k → G) : ℝ :=
  if hk : k = 2 then
    w_peierls k P + r_sym (fun q ↦ P (embedPatchIdx (Nat.le_of_eq hk.symm) q))
  else
    w_peierls k P

/-- **`CSKP1a` (`cskp_duhamel_singleCube_translation_cancel`, `0` open hypotheses).**
For any translation-covariant single-cube terms `r_h` on `boxHalf4D L_c` and `r_f` on
`boxFull4D L_c` plus winding remainders `R_wind_h`, `R_wind_f` decomposing `symanzikPolymerTilt`:
all extensive `O(L_c^4)` bulk vacuum constants `c₀ * |Site4D|` cancel identically (`2 * 8 L_c^4 -
16 L_c^4 = 0`), leaving `|dressedSwapDefect4D G s β c_rect L_c K_half K_full -
swapDefect4D G s β L_c| ≤ 16 * (L_c : ℝ)^4 * ε_per + 2 * B_wh + B_wf`. -/
theorem cskp_duhamel_singleCube_translation_cancel
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_c : ℕ} [NeZero L_c] {s : G → ℝ} (hs : Continuous s)
    {β c_rect c₀ ε_per B_wh B_wf : ℝ} (hβ : 0 ≤ β)
    {K_half : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full)
    (hKh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      K_half (shiftConfig v V) = K_half V)
    (hKf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      K_full (shiftConfig v V) = K_full V)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V, symanzikPolymerTilt s c_rect K_half V =
      (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V, symanzikPolymerTilt s c_rect K_full V =
      (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      r_h (x + v) (shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      r_f (x + v) (shiftConfig v V) = r_f x V)
    (hper : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |tiltedExpect4D G s β (symanzikPolymerTilt s c_rect K_half) t (r_h 0) -
        tiltedExpect4D G s β (symanzikPolymerTilt s c_rect K_full) t (r_f 0)| ≤ ε_per)
    (hwh_bd : ∀ V, |R_wind_h V| ≤ B_wh)
    (hwf_bd : ∀ V, |R_wind_f V| ≤ B_wf) :
    |dressedSwapDefect4D G s β c_rect L_c K_half K_full - swapDefect4D G s β L_c| ≤
      16 * (L_c : ℝ) ^ 4 * ε_per + 2 * B_wh + B_wf := by
  let R_h := symanzikPolymerTilt s c_rect K_half
  let R_f := symanzikPolymerTilt s c_rect K_full
  have hrect_cont : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)],
      Continuous (symanzikRectAction4D (N := M) s) := by
    intro M _
    unfold symanzikRectAction4D rect1x2Holonomy4D
    refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
      continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
    let x_μ := shiftSite4D x μ
    let x_2μ := shiftSite4D x_μ μ
    let x_ν := shiftSite4D x ν
    let x_νμ := shiftSite4D x_ν μ
    exact (((((continuous_apply (x, μ)).mul (continuous_apply (x_μ, μ))).mul
      (continuous_apply (x_2μ, ν))).mul
      (continuous_apply (x_νμ, μ)).inv).mul (continuous_apply (x_ν, μ)).inv).mul
      (continuous_apply (x, ν)).inv
  have hRh_cont : Continuous R_h := (continuous_const.mul hrect_cont).add hKh
  have hRf_cont : Continuous R_f := (continuous_const.mul hrect_cont).add hKf
  have hshift_rect : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (v : Site4D M) (U : Link4D M → G),
      symanzikRectAction4D s (shiftConfig v U) = symanzikRectAction4D s U := by
    intro M _ v U
    have hsh : shiftConfig v U = fun e : Link4D M ↦ U (e.1 + (-v), e.2) := by
      funext ⟨y, μ⟩
      dsimp only
      rw [← sub_eq_add_neg]
      simpa only [sub_add_cancel] using shiftConfig_apply v U (y - v) μ
    have hshift_add : ∀ (y : Site4D M) (ρ : Fin 4),
        shiftSite4D y ρ + (-v) = shiftSite4D (y + (-v)) ρ := by
      intro y ρ
      funext τ
      by_cases h : τ = ρ
      · subst h; simp [shiftSite4D]; ring
      · simp [shiftSite4D, h]
    have hrect : ∀ (x : Site4D M) (μ ν : Fin 4),
        rect1x2Holonomy4D (fun e : Link4D M ↦ U (e.1 + (-v), e.2)) x μ ν =
          rect1x2Holonomy4D U (x + (-v)) μ ν := by
      intro x μ ν
      unfold rect1x2Holonomy4D
      dsimp only
      simp only [hshift_add]
    rw [hsh]
    unfold symanzikRectAction4D
    simp_rw [hrect]
    exact Equiv.sum_comp (Equiv.addRight (-v))
      (fun y : Site4D M ↦
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U y μ ν))
  have hRh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      R_h (shiftConfig v V) = R_h V := fun v V ↦ by
    dsimp only [R_h, symanzikPolymerTilt]; rw [hshift_rect v V, hKh_inv v V]
  have hRf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      R_f (shiftConfig v V) = R_f V := fun v V ↦ by
    dsimp only [R_f, symanzikPolymerTilt]; rw [hshift_rect v V, hKf_inv v V]
  have htexp_le : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] {R Φ : (Link4D M → G) → ℝ} {B_Φ : ℝ}
      (hR : Continuous R) (hΦ : Continuous Φ) (t : ℝ),
      (∀ V, |Φ V| ≤ B_Φ) → |tiltedExpect4D G s β R t Φ| ≤ B_Φ := by
    intro M _ R Φ B_Φ hR hΦ t hbd
    have hW_cont : Continuous (tiltedBoltzmann4D G s β R t) := by
      unfold tiltedBoltzmann4D
      exact Real.continuous_exp.comp
        ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
          hs.comp (continuous_plaquetteHolonomy4D G p))).add (continuous_const.mul hR))
    have hW_pos : ∀ V : Link4D M → G, 0 < tiltedBoltzmann4D G s β R t V :=
      fun _ ↦ Real.exp_pos _
    have hZ_pos : 0 < tiltedPartition4D G s β R t := by
      obtain ⟨V₀, _, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hW_cont.continuousOn
      have hint := integrable_continuous_linkHaar4D G hW_cont
      have hle := integral_mono (integrable_const _) hint (fun V ↦ hV₀ (Set.mem_univ V))
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (hW_pos V₀) hle
    unfold tiltedExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ V : Link4D M → G, tiltedBoltzmann4D G s β R t V * Φ V ∂(linkHaar4D G M)|
        ≤ ∫ V : Link4D M → G, |tiltedBoltzmann4D G s β R t V * Φ V| ∂(linkHaar4D G M) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ V : Link4D M → G, tiltedBoltzmann4D G s β R t V * B_Φ ∂(linkHaar4D G M) := by
          refine integral_mono
            (integrable_continuous_linkHaar4D G (hW_cont.mul hΦ).abs)
            ((integrable_continuous_linkHaar4D G hW_cont).mul_const B_Φ) fun V ↦ ?_
          rw [abs_mul, abs_of_pos (hW_pos V)]
          exact mul_le_mul_of_nonneg_left (hbd V) (hW_pos V).le
      _ = B_Φ * tiltedPartition4D G s β R t := by
          unfold tiltedPartition4D
          rw [integral_mul_const]; ring
  refine dressedSwapDefect4D_to_wilson_tilted_le G hs hβ hKh hKf fun t ht ↦ ?_
  have hbulk := tilted_bulk_sum_cancels_of_shift_invariant hs β t c₀ hRh_cont hRf_cont
    r_h r_f R_wind_h R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont
    hRh_decomp hRf_decomp hRh_inv hRf_inv hrh_cov hrf_cov
  rw [hbulk]
  have h1 := hper t ht
  have h2 := htexp_le hRh_cont hwh_cont t hwh_bd
  have h3 := htexp_le hRf_cont hwf_cont t hwf_bd
  set A₁ := 16 * (L_c : ℝ) ^ 4 *
    (tiltedExpect4D G s β R_h t (r_h 0) - tiltedExpect4D G s β R_f t (r_f 0))
  set A₂ := 2 * tiltedExpect4D G s β R_h t R_wind_h - tiltedExpect4D G s β R_f t R_wind_f
  have hA1 : |A₁| ≤ 16 * (L_c : ℝ) ^ 4 * ε_per := by
    dsimp only [A₁]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (L_c : ℝ) ^ 4)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hA2 : |A₂| ≤ 2 * B_wh + B_wf := by
    dsimp only [A₂]
    have hsub : |2 * tiltedExpect4D G s β R_h t R_wind_h -
        tiltedExpect4D G s β R_f t R_wind_f| ≤
        |2 * tiltedExpect4D G s β R_h t R_wind_h| + |tiltedExpect4D G s β R_f t R_wind_f| :=
      abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsub
    linarith
  exact (abs_add_le A₁ A₂).trans (by linarith)

/-- Admissibility of half-side `L_half` for graded Kotecký–Preiss truncation `(A, ρ)`:
quadratic Dobrushin margin `128 * K_s^2 ≤ 2 * L_half` and tail error `≤ 1 / 1440`. -/
def IsAdmissibleGradedKPHalfSide (A ρ : ℝ) (L_half : ℕ) : Prop :=
  128 * (gradedKPSqLogCutoff L_half A ρ) ^ 2 ≤ 2 * L_half ∧
  32 * ((2 * L_half : ℕ) : ℝ) ^ 4 *
    (A * ρ ^ (gradedKPSqLogCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 1440

/-- Canonical polymer decay rate `ρ(C_kp, c_KP) < 1` driving the Dobrushin polymer term
`82575360 * (C_kp + 1) * ρ / (1 - ρ)^9` below `1 / 4`. -/
def cskpCombRho (C_kp c_KP : ℝ) : ℝ :=
  Real.exp (-(c_KP * max 1 (Real.log (4 * 512 * 82575360 * (C_kp + 1)) / c_KP)))

private lemma cube_le_six_mul_two_pow_cskp (m : ℕ) : m ^ 3 ≤ 6 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | _ | _ | k'
    · decide
    · decide
    · decide
    · decide
    · have hk_eq : k' + 1 + 1 + 1 + 1 = k' + 4 := rfl
      rw [hk_eq] at ih
      have hk4 : 4 ≤ k' + 4 := by omega
      have hsub : 3 * (k' + 4) + 1 ≤ (k' + 4) ^ 2 := by nlinarith
      have htail : 3 * (k' + 4) ^ 2 + (3 * (k' + 4) + 1) ≤ (k' + 4) ^ 3 := by
        have h4 : 4 * (k' + 4) ^ 2 ≤ (k' + 4) ^ 3 := by
          calc 4 * (k' + 4) ^ 2 ≤ (k' + 4) * (k' + 4) ^ 2 := Nat.mul_le_mul_right _ hk4
            _ = (k' + 4) ^ 3 := by ring
        nlinarith [hsub, h4]
      have hpow : 2 * (6 * 2 ^ (k' + 4)) = 6 * 2 ^ (k' + 5) := by
        have heq5 : k' + 5 = (k' + 4) + 1 := by omega
        rw [heq5, pow_succ]
        ring
      calc (k' + 5) ^ 3
          = (k' + 4) ^ 3 + (3 * (k' + 4) ^ 2 + (3 * (k' + 4) + 1)) := by ring
        _ ≤ (k' + 4) ^ 3 + (k' + 4) ^ 3 := Nat.add_le_add_left htail _
        _ = 2 * (k' + 4) ^ 3 := by ring
        _ ≤ 2 * (6 * 2 ^ (k' + 4)) := Nat.mul_le_mul_left 2 ih
        _ = 6 * 2 ^ (k' + 5) := hpow

private lemma geom_Ioc_sum_le_cskp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K K_max : ℕ) :
    ∑ k ∈ Finset.Ioc K K_max, ρ ^ k ≤ ρ ^ (K + 1) / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.Ioc K n, ρ ^ k ≤ ρ ^ (K + 1) := by
    intro n
    by_cases hKn : n ≤ K
    · rw [Finset.Ioc_eq_empty_of_le hKn, Finset.sum_empty, mul_zero]
      exact pow_nonneg hρ0 _
    · have hexact : ∀ d : ℕ,
          (1 - ρ) * ∑ k ∈ Finset.Ioc K (K + d), ρ ^ k = ρ ^ (K + 1) - ρ ^ (K + d + 1) := by
        intro d
        induction d with
        | zero => simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self]
        | succ j ihj =>
          have hs : Finset.Ioc K (K + (j + 1)) = insert (K + j + 1) (Finset.Ioc K (K + j)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hn : K + j + 1 ∉ Finset.Ioc K (K + j) := by simp only [Finset.mem_Ioc]; omega
          have he : K + (j + 1) + 1 = (K + j + 1) + 1 := by omega
          rw [hs, Finset.sum_insert hn, mul_add, ihj, he, pow_succ]
          ring
      have hnd : n = K + (n - K) := by omega
      rw [hnd, hexact (n - K)]
      linarith [pow_nonneg hρ0 (K + (n - K) + 1)]
  exact (le_div_iff₀' h1m).mpr (htel K_max)

private lemma gradedKPSqLogCutoff_tail_le_cskp (L_half : ℕ) {A ρ : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    32 * ((2 * L_half : ℕ) : ℝ) ^ 4 *
      (A * ρ ^ (gradedKPSqLogCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 1440 := by
  set K : ℕ := gradedKPSqLogCutoff L_half A ρ
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  set X : ℝ := 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ))
  have hX_nn : 0 ≤ X := by positivity
  have hK_ge_ceil : Nat.ceil (Real.log (X + 1) / (-Real.log ρ)) ≤ K := le_max_right 2 _
  have hK_ge_real : Real.log (X + 1) / (-Real.log ρ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hK_ge_ceil)
  have hmul_log : Real.log (X + 1) ≤ (K : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hneglog).mp hK_ge_real
  have hexp_le : (X + 1) * ρ ^ K ≤ 1 := by
    have h1 : Real.log (X + 1) + (K : ℝ) * Real.log ρ ≤ 0 := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < X + 1), Real.exp_nat_mul,
      Real.exp_log hρ0, Real.exp_zero] at h2
    exact h2
  have hXρ_le : X * ρ ^ K ≤ 1 := by
    have hnn : 0 ≤ ρ ^ K := pow_nonneg hρ0.le K
    rw [add_mul, one_mul] at hexp_le
    linarith
  have hpow_step : ρ ^ (K + 1) ≤ ρ ^ K := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hρ0.le K) hρ1.le
  have hstep1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K + 1) / (1 - ρ)) ≤
      32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_step hA) h1m.le
  have hstep2 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) ≤ 1 / 1440 := by
    have hden : 0 < (1 / 1440 : ℝ) * (1 - ρ) := by positivity
    have hdiv1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A * ρ ^ K /
        ((1 / 1440 : ℝ) * (1 - ρ)) ≤ 1 := by
      have heq : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A * ρ ^ K / ((1 / 1440 : ℝ) * (1 - ρ)) =
          X * ρ ^ K := by dsimp only [X]; ring
      rwa [heq]
    have hmul1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K) ≤ (1 / 1440 : ℝ) * (1 - ρ) := by
      have h := (div_le_iff₀ hden).mp hdiv1; linarith
    have hdiv2 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) ≤ 1 / 1440 :=
      (div_le_iff₀ h1m).mpr hmul1
    have hassoc : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) =
        32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) := by ring
    linarith
  exact hstep1.trans hstep2

private lemma gradedKPPatch_trunc_diff_le_cskp {G : Type*} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K_s K_max : ℕ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k)
    (V : Link4D N → G) :
    |(∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w k (patchAt4D k V x)) -
      localPatchAction4D (N := N)
        (gradedKPPatchPotential K_s (fun k P ↦ if k ≤ K_max then w k P else 0)) V| ≤
      (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
  let w_ext : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ := fun k P ↦ if k ≤ K_max then w k P else 0
  have hloc_eq : localPatchAction4D (N := N) (gradedKPPatchPotential K_s w_ext) V =
      ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x) := by
    unfold localPatchAction4D
    have hpt : ∀ x : Site4D N, gradedKPPatchPotential K_s w_ext (patchAt4D K_s V x) =
        ∑ k ∈ Finset.Icc 1 K_s, w_ext k (patchAt4D k V x) := by
      intro x; unfold gradedKPPatchPotential
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
      simp only [hkle, ↓reduceDIte]
      congr 1
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hloc_eq]
  by_cases hKm : K_max ≤ K_s
  · have hsplit : Finset.Icc 1 K_s = Finset.Icc 1 K_max ∪ Finset.Ioc K_max K_s := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K_max) (Finset.Ioc K_max K_s) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : (∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) =
        ∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w k (patchAt4D k V x) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hle : k ≤ K_max := (Finset.mem_Icc.mp hk).2
      exact ite_eq_left hle
    have h2 : (∑ k ∈ Finset.Ioc K_max K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      have hgt : ¬ k ≤ K_max := not_le.mpr (Finset.mem_Ioc.mp hk).1
      exact ite_eq_right hgt
    rw [h1, h2, add_zero, sub_self, abs_zero]
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    positivity
  · have hKs_lt : K_s < K_max := not_le.mp hKm
    have hsplit : Finset.Icc 1 K_max = Finset.Icc 1 K_s ∪ Finset.Ioc K_s K_max := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K_s) (Finset.Ioc K_s K_max) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) =
        ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w k (patchAt4D k V x) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hle : k ≤ K_max := ((Finset.mem_Icc.mp hk).2).trans hKs_lt.le
      exact ite_eq_left hle
    rw [h1, add_sub_cancel_left]
    calc |∑ k ∈ Finset.Ioc K_s K_max, ∑ x : Site4D N, w k (patchAt4D k V x)|
        ≤ ∑ k ∈ Finset.Ioc K_s K_max, |∑ x : Site4D N, w k (patchAt4D k V x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K_s K_max, ∑ x : Site4D N, |w k (patchAt4D k V x)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K_s K_max, (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_icc : k ∈ Finset.Icc 1 K_max := by
            simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
          calc ∑ x : Site4D N, |w k (patchAt4D k V x)|
              ≤ ∑ _x : Site4D N, (A * ρ ^ k) :=
                Finset.sum_le_sum fun x _ ↦ hw_bd k hk_icc _
            _ = (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ k) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card (Site4D N) : ℝ) * A) * ∑ k ∈ Finset.Ioc K_s K_max, ρ ^ k := by
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
      _ ≤ ((Fintype.card (Site4D N) : ℝ) * A) * (ρ ^ (K_s + 1) / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geom_Ioc_sum_le_cskp hρ0 hρ1 K_s K_max) (by positivity)
      _ = (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by ring

/-- **`§9CE.A.3` Repaired Coarse Symanzik/KP Matching Hypothesis (`L_half` AFTER `0 < B`).**
For every positive ceiling `0 < B`, there exist an admissible half-side `L_half` (allowed to grow
with `B` so `exists_hot_threshold_of` does not obstruct it) and `β ≥ B` with coarse-`V`-only
Symanzik + Kotecký–Preiss matching data. -/
def KlineCoarseSymanzikKPMatchSideAfterHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : Prop :=
  ∃ (β_hi C_rect A ρ : ℝ),
    0 ≤ β_hi ∧ 0 ≤ C_rect ∧ 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
    gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2 ∧
    ∀ {B : ℝ}, 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide A ρ L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x))| ≤ η_f)

/-- **`§9CE.A.3` Library Promotion (`cold_of_coarseSymanzikKPMatch_data_and_sideAfter_unb`).**
1. Arbitrarily large dyadic half-sides `L_half ≥ L_min` satisfy `IsAdmissibleGradedKPHalfSide A ρ
   L_half` for every `0 ≤ A` and `0 < ρ < 1`;
2. Per-instance coarse matching at one admissible `L_half` and one `β ≥ 1` gives
   `swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80`;
3. `KlineCoarseSymanzikKPMatchSideAfterHyp F` gives `UnboundedCold` (`swapDefect4D` &
   `cubicDefect`). -/
theorem cold_of_coarseSymanzikKPMatch_data_and_sideAfter_unb :
    (∀ {A ρ : ℝ}, 0 ≤ A → 0 < ρ → ρ < 1 → ∀ (L_min : ℕ),
      ∃ (L_half : ℕ) (_ : NeZero L_half),
        L_min ≤ L_half ∧ IsAdmissibleGradedKPHalfSide A ρ L_half) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {β_hi C_rect A ρ : ℝ}, 0 ≤ β_hi → 0 ≤ C_rect → 0 ≤ A → 0 < ρ → ρ < 1 →
      gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2 →
      ∀ (L_half : ℕ) [NeZero L_half],
      IsAdmissibleGradedKPHalfSide A ρ L_half →
      ∀ {β a c_bulk β_eff c_rect η_h η_f : ℝ} {K_max : ℕ}
        {w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ},
        1 ≤ β → |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w k)) →
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k) →
        2 * η_h + η_f ≤ 7 / 480 →
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x))| ≤ η_h) →
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x))| ≤ η_f) →
        swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d),
      KlineCoarseSymanzikKPMatchSideAfterHyp F →
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) := by
  have hdata : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {β_hi C_rect A ρ : ℝ}, 0 ≤ β_hi → 0 ≤ C_rect → 0 ≤ A → 0 < ρ → ρ < 1 →
      gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2 →
      ∀ (L_half : ℕ) [NeZero L_half],
      IsAdmissibleGradedKPHalfSide A ρ L_half →
      ∀ {β a c_bulk β_eff c_rect η_h η_f : ℝ} {K_max : ℕ}
        {w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ},
        1 ≤ β → |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w k)) →
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k) →
        2 * η_h + η_f ≤ 7 / 480 →
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x))| ≤ η_h) →
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x))| ≤ η_f) →
        swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80 := by
    intro G _ _ _ _ _ _ _ _ d F β_hi C_rect A ρ hβ_hi hCr hA hρ0 hρ1 halpha_hi
      L_half _ hadm β a c_bulk β_eff c_rect η_h η_f K_max w
      hβ1 hβe_le hcr_le hw_cont hw_bd hη7 hm_h hm_f
    obtain ⟨hsq_L, htail32⟩ := hadm
    have hLh_ge1 : 1 ≤ L_half := Nat.pos_of_ne_zero (NeZero.ne L_half)
    have hK2 : 2 ≤ gradedKPSqLogCutoff L_half A ρ := by
      unfold gradedKPSqLogCutoff; exact le_max_left _ _
    set K_s : ℕ := gradedKPSqLogCutoff L_half A ρ
    set ε : ℝ := klineBalabanEpsilon4D d L_half β
    obtain ⟨hε_pos, htail_2881, _⟩ :=
      (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
        d L_half hLh_ge1 hβ1
    let w_ext : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ :=
      fun k P ↦ if k ≤ K_max then w k P else 0
    have hw_ext_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w_ext k) := by
      intro k hk
      dsimp only [w_ext]
      by_cases hkm : k ≤ K_max
      · simp only [hkm, ↓reduceIte]
        exact hw_cont k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
      · simp only [hkm, ↓reduceIte]
        exact continuous_const
    have hw_ext_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w_ext k P| ≤ A * ρ ^ k := by
      intro k hk P
      dsimp only [w_ext]
      by_cases hkm : k ≤ K_max
      · rw [ite_eq_left hkm]
        exact hw_bd k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩) P
      · rw [ite_eq_right hkm, abs_zero]
        exact mul_nonneg hA (pow_nonneg hρ0.le k)
    have halpha : gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect A ρ ≤ 1 / 2 := by
      unfold gradedKPDobrushinAlpha at halpha_hi ⊢
      rw [abs_of_nonneg hβ_hi, abs_of_nonneg hCr] at halpha_hi
      have h1 : 18 * (d : ℝ) * |β_eff| ≤ 18 * (d : ℝ) * β_hi :=
        mul_le_mul_of_nonneg_left hβe_le (by positivity)
      have h2 : 90 * (d : ℝ) * |c_rect| ≤ 90 * (d : ℝ) * C_rect :=
        mul_le_mul_of_nonneg_left hcr_le (by positivity)
      linarith
    let δ_tr_h : ℝ := (8 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (A * ρ ^ (K_s + 1) / (1 - ρ))
    let δ_tr_f : ℝ := (16 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (A * ρ ^ (K_s + 1) / (1 - ρ))
    have hη_tot : 2 * (η_h + δ_tr_h) + (η_f + δ_tr_f) ≤ 11 / 720 := by
      have heq_tr : 2 * δ_tr_h + δ_tr_f =
          32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
        dsimp only [δ_tr_h, δ_tr_f]; ring
      linarith [htail32, hη7]
    let q_h := klineCanonFluctKer4D G F.rep
      (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β a
    let q_f := klineCanonFluctKer4D G F.rep
      (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β a
    have hqh_all := fun V_h ↦
      (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
        G F.rep (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
        β a c_bulk β_eff c_rect hε_pos K_s w_ext V_h
    have hqf_all := fun V_f ↦
      (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
        G F.rep (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
        β a c_bulk β_eff c_rect hε_pos K_s w_ext V_f
    have hlog_targ : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (V : Link4D M → G),
        0 < klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V ∧
        Real.log (klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V) =
          c_bulk * (Fintype.card (Site4D M) : ℝ) +
            wilsonAction4D (charPlaq G F.rep) β_eff V +
            c_rect * symanzikRectAction4D (charPlaq G F.rep) V +
            localPatchAction4D (N := M) (gradedKPPatchPotential K_s w_ext) V := by
      intro M _ V
      have hexp_eq : klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V =
          Real.exp (c_bulk * (Fintype.card (Site4D M) : ℝ) +
            wilsonAction4D (charPlaq G F.rep) β_eff V +
            c_rect * symanzikRectAction4D (charPlaq G F.rep) V +
            localPatchAction4D (N := M) (gradedKPPatchPotential K_s w_ext) V) := by
        unfold klineCoarseSaddleTarget4D dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hexp_eq, Real.log_exp]
      exact ⟨Real.exp_pos _, rfl⟩
    refine (klineGradedKP_singleStep_fortyEight_cold F hK2 hsq_L hβ1 (θ := β)
      (by linarith) le_rfl a c_bulk β_eff c_rect hε_pos hA hρ0.le hρ1 halpha htail_2881
      w_ext hw_ext_cont hw_ext_bd
      q_h (fun V_h ↦ (hqh_all V_h).1) (fun V_h U _ ↦ (hqh_all V_h).2.1 U)
      q_f (fun V_f ↦ (hqf_all V_f).1) (fun V_f U _ ↦ (hqf_all V_f).2.1 U)
      hη_tot (fun V_h U _ ↦ ?_) (fun V_f U _ ↦ ?_)).2
    · rw [(hqh_all V_h).2.2.2 U,
        Real.log_div (hqh_all V_h).2.2.1.ne' (hlog_targ V_h).1.ne', (hlog_targ V_h).2]
      have hdh := gradedKPPatch_trunc_diff_le_cskp K_s K_max hA hρ0.le hρ1 w hw_bd V_h
      have hch : (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) =
          8 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
        rw [card_site4D_half (2 * L_half)]; push_cast; ring
      rw [hch] at hdh
      have hm := hm_h V_h
      set X_h := Real.log (klineSmallFieldEffBoltzmann4D G F.rep
        (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β a ε V_h)
      set B_h := c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
        wilsonAction4D (charPlaq G F.rep) β_eff V_h +
        c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h
      set S_max := ∑ k ∈ Finset.Icc 1 K_max,
        ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x)
      set S_ks := localPatchAction4D (N := boxHalf4D (2 * L_half))
        (gradedKPPatchPotential K_s w_ext) V_h
      have hsplit : X_h - (B_h + S_ks) = (X_h - (B_h + S_max)) + (S_max - S_ks) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hm hdh)
    · rw [(hqf_all V_f).2.2.2 U,
        Real.log_div (hqf_all V_f).2.2.1.ne' (hlog_targ V_f).1.ne', (hlog_targ V_f).2]
      have hdf := gradedKPPatch_trunc_diff_le_cskp K_s K_max hA hρ0.le hρ1 w hw_bd V_f
      have hcf : (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) =
          16 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
        rw [card_site4D_full (2 * L_half)]; push_cast; ring
      rw [hcf] at hdf
      have hm := hm_f V_f
      set X_f := Real.log (klineSmallFieldEffBoltzmann4D G F.rep
        (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β a ε V_f)
      set B_f := c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
        wilsonAction4D (charPlaq G F.rep) β_eff V_f +
        c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f
      set S_max := ∑ k ∈ Finset.Icc 1 K_max,
        ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x)
      set S_ks := localPatchAction4D (N := boxFull4D (2 * L_half))
        (gradedKPPatchPotential K_s w_ext) V_f
      have hsplit : X_f - (B_f + S_ks) = (X_f - (B_f + S_max)) + (S_max - S_ks) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hm hdf)
  refine ⟨?_, hdata, ?_⟩
  · intro A ρ hA hρ0 hρ1 L_min
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
    set C_A : ℝ := 512 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1
    have hCA_ge1 : 1 ≤ C_A := by
      dsimp only [C_A]
      have hnn : 0 ≤ 512 * A / ((1 / 1440 : ℝ) * (1 - ρ)) := by positivity
      linarith
    have hlogCA_nn : 0 ≤ Real.log C_A := Real.log_nonneg hCA_ge1
    let B₁ : ℕ := Nat.ceil ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ)) + 2
    have hB1_ge2 : 2 ≤ B₁ := by omega
    let m : ℕ := max (max 10 L_min) (6 * (64 * B₁ ^ 2 + 1))
    have hm1 : 1 ≤ m :=
      le_trans (by decide : 1 ≤ 10) ((le_max_left 10 L_min).trans (le_max_left _ _))
    have hLmin_m : L_min ≤ m := (le_max_right 10 L_min).trans (le_max_left _ _)
    have hm_pow : (64 * B₁ ^ 2 + 1) * m ^ 2 ≤ 2 ^ m := by
      have hcube := cube_le_six_mul_two_pow_cskp m
      have hge : 6 * (64 * B₁ ^ 2 + 1) ≤ m := le_max_right _ _
      have hmul : 6 * ((64 * B₁ ^ 2 + 1) * m ^ 2) ≤ 6 * 2 ^ m := by
        calc 6 * ((64 * B₁ ^ 2 + 1) * m ^ 2)
            = (6 * (64 * B₁ ^ 2 + 1)) * m ^ 2 := by ring
          _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hge
          _ = m ^ 3 := by ring
          _ ≤ 6 * 2 ^ m := hcube
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    let L_half : ℕ := 2 ^ m
    have hLh_pos : 0 < L_half := pow_pos two_pos m
    let instNZ : NeZero L_half := ⟨hLh_pos.ne'⟩
    have hLmin_le : L_min ≤ L_half := hLmin_m.trans Nat.lt_two_pow_self.le
    refine ⟨L_half, instNZ, hLmin_le, ?_, gradedKPSqLogCutoff_tail_le_cskp L_half hA hρ0 hρ1⟩
    have hK_ub : gradedKPSqLogCutoff L_half A ρ ≤ m * B₁ := by
      have h2Lh_cast : ((2 * L_half : ℕ) : ℝ) ^ 4 = 16 * ((2 : ℝ) ^ m) ^ 4 := by
        dsimp only [L_half]; push_cast; ring
      have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 4 :=
        one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have harg_le : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1 ≤
          C_A * ((2 : ℝ) ^ m) ^ 4 := by
        rw [h2Lh_cast]
        have heq : 32 * (16 * ((2 : ℝ) ^ m) ^ 4) * A / ((1 / 1440 : ℝ) * (1 - ρ)) =
            (512 * A / ((1 / 1440 : ℝ) * (1 - ρ))) * ((2 : ℝ) ^ m) ^ 4 := by ring
        rw [heq]; dsimp only [C_A]; rw [add_mul, one_mul]; linarith
      have harg_pos : 0 < 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A /
          ((1 / 1440 : ℝ) * (1 - ρ)) + 1 := by positivity
      have hlog1 := Real.log_le_log harg_pos harg_le
      have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 4 := by positivity
      rw [Real.log_mul (by linarith) hpow_pos.ne', Real.log_pow, Real.log_pow] at hlog1
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hCA_m : Real.log C_A ≤ (m : ℝ) * Real.log C_A := by
        have := mul_le_mul_of_nonneg_right hm_r hlogCA_nn
        rwa [one_mul] at this
      have hlog_bd : Real.log
          (32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1) ≤
          (m : ℝ) * (Real.log C_A + 4 * Real.log 2) := by linarith
      have hdiv_bd : Real.log
          (32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1) /
          (-Real.log ρ) ≤ ((m * B₁ : ℕ) : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hlog_bd hneglog.le
        have h2 : (Real.log C_A + 4 * Real.log 2) / (-Real.log ρ) ≤ (B₁ : ℝ) := by
          have hc := Nat.le_ceil ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ))
          dsimp only [B₁]; push_cast; linarith
        have heq : (m : ℝ) * (Real.log C_A + 4 * Real.log 2) / (-Real.log ρ) =
            (m : ℝ) * ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ)) := by ring
        rw [heq] at h1
        rw [Nat.cast_mul m B₁]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))
      have h2_le : 2 ≤ m * B₁ := by
        have := Nat.mul_le_mul hm1 hB1_ge2; omega
      exact max_le h2_le (Nat.ceil_le.mpr hdiv_bd)
    have hsq : (gradedKPSqLogCutoff L_half A ρ) ^ 2 ≤ (m * B₁) ^ 2 := Nat.pow_le_pow_left hK_ub 2
    calc 128 * (gradedKPSqLogCutoff L_half A ρ) ^ 2
        ≤ 128 * (m * B₁) ^ 2 := Nat.mul_le_mul_left 128 hsq
      _ = 2 * ((64 * B₁ ^ 2) * m ^ 2) := by ring
      _ ≤ 2 * ((64 * B₁ ^ 2 + 1) * m ^ 2) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (m ^ 2) (by omega))
      _ ≤ 2 * L_half := Nat.mul_le_mul_left 2 hm_pow
  · intro G _ _ _ _ _ _ _ _ d F hside
    obtain ⟨β_hi, C_rect, A, ρ, hβ_hi, hCr, hA, hρ0, hρ1, halpha_hi, hstep⟩ := hside
    have hunb : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
      intro B
      have hB1_pos : (0 : ℝ) < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
      obtain ⟨L_half, hLh_nz, hadm, β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max, w,
        hB_max, hβ1, hβe_le, hcr_le, hw_cont, hw_bd, hη7, hm_h, hm_f⟩ := hstep hB1_pos
      let _ : NeZero L_half := hLh_nz
      have hB : B ≤ β := (le_max_right 1 B).trans hB_max
      have hL_pos : 0 < L_half := Nat.pos_of_ne_zero (NeZero.ne L_half)
      have h96 := hdata F hβ_hi hCr hA hρ0 hρ1 halpha_hi L_half hadm
        hβ1 hβe_le hcr_le hw_cont hw_bd hη7 hm_h hm_f
      exact ⟨β, hB, 96 * L_half, Nat.mul_pos (by norm_num) hL_pos, h96⟩
    have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
    exact ⟨hunb, (unboundedCold_cubicDefect_iff_swapDefect4D G F.rep).mpr (hplaq ▸ hunb)⟩

/-- **`§9CE.B.6` / `§9CW` Row 7 Repaired Local-Cube Symanzik + Peierls Hypothesis
(`L_half` AFTER `0 < B`).** -/
def KlineLocalCubeVarianceAndPeierlsSideAfterHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : Prop :=
  ∃ (β_hi C_rect C_sym C_kp c_KP : ℝ),
    0 ≤ β_hi ∧ 0 ≤ C_rect ∧ 0 ≤ C_sym ∧ 0 ≤ C_kp ∧ 0 < c_KP ∧
    18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 ∧
    ∀ {B : ℝ}, 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide (C_kp + 1) (cskpCombRho C_kp c_KP) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (r_sym : (PatchLinkIdx 2 → G) → ℝ)
        (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
          |w_peierls k P| ≤ C_kp * Real.exp (-(c_KP * β * (k : ℝ)))) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_f x))| ≤ η_f)

/-- **`CSKP1b` (`klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls`).**
Side-after-`0 < B` (`§9CE`) curried and bundled reductions from diameter-`2` `O(1 / β^2)` Symanzik
cumulants + Peierls `exp(-c_KP * β * k)` polymers to `KlineCoarseSymanzikKPMatchSideAfterHyp F`,
`UnboundedCold (swapDefect4D G F.wilsonPlaq)`, and `UnboundedCold (cubicDefect G F.rep)`. -/
theorem klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {β_hi C_rect C_sym C_kp c_KP : ℝ},
      0 ≤ β_hi → 0 ≤ C_rect → 0 ≤ C_sym → 0 ≤ C_kp → 0 < c_KP →
      18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 →
      (∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
        IsAdmissibleGradedKPHalfSide (C_kp + 1) (cskpCombRho C_kp c_KP) L_half ∧
        ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
          (r_sym : (PatchLinkIdx 2 → G) → ℝ)
          (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
          |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
          Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
          (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
          (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
            |w_peierls k P| ≤ C_kp * Real.exp (-(c_KP * β * (k : ℝ)))) ∧
          2 * η_h + η_f ≤ 7 / 480 ∧
          (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_h) -
              (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_h +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
                localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxHalf4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
          (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_f) -
              (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_f +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
                localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxFull4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_f x))| ≤ η_f)) →
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) ∧
    (KlineLocalCubeVarianceAndPeierlsSideAfterHyp F →
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) := by
  have hcur : ∀ {β_hi C_rect C_sym C_kp c_KP : ℝ},
      0 ≤ β_hi → 0 ≤ C_rect → 0 ≤ C_sym → 0 ≤ C_kp → 0 < c_KP →
      18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 →
      (∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
        IsAdmissibleGradedKPHalfSide (C_kp + 1) (cskpCombRho C_kp c_KP) L_half ∧
        ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
          (r_sym : (PatchLinkIdx 2 → G) → ℝ)
          (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
          |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
          Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
          (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
          (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
            |w_peierls k P| ≤ C_kp * Real.exp (-(c_KP * β * (k : ℝ)))) ∧
          2 * η_h + η_f ≤ 7 / 480 ∧
          (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_h) -
              (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_h +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
                localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxHalf4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
          (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_f) -
              (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_f +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
                localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxFull4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_f x))| ≤ η_f)) →
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep) := by
    intro β_hi C_rect C_sym C_kp c_KP hβ_hi hCr _hCsym hCkp hc_KP halpha_wc hstep
    have hside : KlineCoarseSymanzikKPMatchSideAfterHyp F := by
      set A : ℝ := C_kp + 1
      have hA_pos : 0 < A := by dsimp only [A]; linarith
      set M_dob : ℝ := 4 * 512 * 82575360 * A
      have hM_ge2 : 2 ≤ M_dob := by dsimp only [M_dob, A]; linarith
      set β_min : ℝ := max 1 (Real.log M_dob / c_KP)
      set ρ : ℝ := cskpCombRho C_kp c_KP
      have hρ_def : ρ = Real.exp (-(c_KP * β_min)) := rfl
      have hρ_pos : 0 < ρ := by rw [hρ_def]; exact Real.exp_pos _
      have hρ_le_inv : ρ ≤ 1 / M_dob := by
        have h1 : Real.log M_dob / c_KP ≤ β_min := le_max_right _ _
        have h2 : Real.log M_dob ≤ c_KP * β_min := by
          have hm := (div_le_iff₀ hc_KP).mp h1; linarith
        have h3 : -(c_KP * β_min) ≤ -Real.log M_dob := by linarith
        have h4 : ρ ≤ Real.exp (-Real.log M_dob) := by
          rw [hρ_def]; exact Real.exp_le_exp.mpr h3
        rwa [Real.exp_neg, Real.exp_log (by linarith : 0 < M_dob), ← one_div] at h4
      have hρ_half : ρ ≤ 1 / 2 :=
        hρ_le_inv.trans (one_div_le_one_div_of_le (by norm_num) hM_ge2)
      have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
      have halpha : gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2 := by
        unfold gradedKPDobrushinAlpha
        rw [abs_of_nonneg hβ_hi, abs_of_nonneg hCr]
        have h1m : 1 / 2 ≤ 1 - ρ := by linarith
        have hden : (1 / 512 : ℝ) ≤ (1 - ρ) ^ 9 := by
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1m 9
          norm_num at hp; exact hp
        have hd9_pos : 0 < (1 - ρ) ^ 9 := lt_of_lt_of_le (by norm_num) hden
        have hquot_le : 82575360 * A * ρ / (1 - ρ) ^ 9 ≤ 512 * 82575360 * A * ρ := by
          rw [div_le_iff₀ hd9_pos]
          have hm := mul_le_mul_of_nonneg_left hden
            (by positivity : 0 ≤ 512 * 82575360 * A * ρ)
          linarith
        have hqtr : 512 * 82575360 * A * ρ ≤ 1 / 4 := by
          have hm := mul_le_mul_of_nonneg_left hρ_le_inv
            (by positivity : 0 ≤ 512 * 82575360 * A)
          have heq_M : 512 * 82575360 * A * (1 / M_dob) = 1 / 4 := by
            dsimp only [M_dob]; field_simp [hA_pos.ne']
          linarith
        linarith
      refine ⟨β_hi, C_rect, A, ρ, hβ_hi, hCr, hA_pos.le, hρ_pos, hρ_lt1, halpha,
        fun {B} hB_pos ↦ ?_⟩
      set B_req : ℝ := max B (max β_min (Real.sqrt (C_sym + 1) / ρ))
      have hB_req_pos : 0 < B_req := lt_of_lt_of_le hB_pos (le_max_left B _)
      obtain ⟨L_half, hLh_nz, hadm, β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max,
        r_sym, w_peierls, hB_req, hβ1, hK2, hβe_le, hcr_le, hrs_cont, hrs_bd,
        hwp_cont, hwp_bd, hη7, hm_h, hm_f⟩ := hstep B_req hB_req_pos
      let _ : NeZero L_half := hLh_nz
      have hB : B ≤ β := (le_max_left _ _).trans hB_req
      have hβ_ge_min : β_min ≤ β :=
        (le_max_left _ _).trans ((le_max_right B _).trans hB_req)
      have hβ_ge_sym : Real.sqrt (C_sym + 1) / ρ ≤ β :=
        (le_max_right _ _).trans ((le_max_right B _).trans hB_req)
      let w_comb := combineCubeCumulantAndPeierls r_sym w_peierls
      have hw_cont : ∀ k ∈ Finset.Icc 1 K_max, Continuous (w_comb k) := by
        intro k hk
        by_cases hk2 : k = 2
        · subst hk2
          have hfun : w_comb 2 =
              fun P ↦ w_peierls 2 P + r_sym (fun q ↦ P (embedPatchIdx le_rfl q)) := by
            funext P; unfold w_comb combineCubeCumulantAndPeierls; simp
          rw [hfun]
          exact (hwp_cont 2 hk).add
            (hrs_cont.comp (continuous_pi fun q ↦ continuous_apply (embedPatchIdx le_rfl q)))
        · have hfun : w_comb k = w_peierls k := by
            funext P; unfold w_comb combineCubeCumulantAndPeierls; simp [hk2]
          rw [hfun]
          exact hwp_cont k hk
      have hw_bd : ∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w_comb k P| ≤ A * ρ ^ k := by
        intro k hk P
        have hpeierls_ρ : C_kp * Real.exp (-(c_KP * β * (k : ℝ))) ≤ C_kp * ρ ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ hCkp
          have hρ_pow : ρ ^ k = Real.exp (-(c_KP * β_min * (k : ℝ))) := by
            rw [hρ_def, ← Real.exp_nat_mul]; congr 1; ring
          rw [hρ_pow]
          refine Real.exp_le_exp.mpr ?_
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hβ_ge_min hc_KP.le) hk_nn]
        dsimp only [w_comb, combineCubeCumulantAndPeierls]
        by_cases hk2 : k = 2
        · subst hk2
          simp only [↓reduceDIte]
          have hcsym_le : C_sym / β ^ 2 ≤ ρ ^ 2 := by
            have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
            have hm1 : Real.sqrt (C_sym + 1) ≤ ρ * β := by
              have h := (div_le_iff₀ hρ_pos).mp hβ_ge_sym; linarith
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm1 2
            rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
            rw [div_le_iff₀ (sq_pos_of_pos hβ_pos)]
            linarith
          have h1 := (hwp_bd 2 hk P).trans hpeierls_ρ
          have h2 := hrs_bd (fun q ↦ P (embedPatchIdx le_rfl q))
          refine (abs_add_le _ _).trans ?_
          dsimp only [A]; linarith
        · simp only [hk2, ↓reduceDIte]
          have h1 := (hwp_bd k hk P).trans hpeierls_ρ
          have hnn : 0 ≤ ρ ^ k := pow_nonneg hρ_pos.le k
          dsimp only [A]; linarith
      have hsum_eq : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (V : Link4D M → G),
          (∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D M, w_comb k (patchAt4D k V x)) =
            localPatchAction4D (N := M) r_sym V +
              ∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D M, w_peierls k (patchAt4D k V x) := by
        intro M _ V
        have hpt : ∀ k ∈ Finset.Icc 1 K_max,
            (∑ x : Site4D M, w_comb k (patchAt4D k V x)) =
              (∑ x : Site4D M, w_peierls k (patchAt4D k V x)) +
                if k = 2 then localPatchAction4D (N := M) r_sym V else 0 := by
          intro k _
          dsimp only [w_comb, combineCubeCumulantAndPeierls]
          by_cases hk2 : k = 2
          · subst hk2
            simp only [↓reduceDIte, ↓reduceIte, Finset.sum_add_distrib]
            rfl
          · simp only [hk2, ↓reduceDIte, ↓reduceIte, add_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        have h2_mem : (2 : ℕ) ∈ Finset.Icc 1 K_max := Finset.mem_Icc.mpr ⟨by decide, hK2⟩
        rw [Finset.sum_ite_eq' _ 2]
        simp only [h2_mem, ↓reduceIte]
        ring
      refine ⟨L_half, hLh_nz, hadm, β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max, w_comb,
        hB, hβ1, hβe_le, hcr_le, hw_cont, hw_bd, hη7, fun V_h ↦ ?_, fun V_f ↦ ?_⟩
      · rw [hsum_eq V_h]; convert hm_h V_h using 2; ring
      · rw [hsum_eq V_f]; convert hm_f V_f using 2; ring
    have hunb := cold_of_coarseSymanzikKPMatch_data_and_sideAfter_unb.2.2 F hside
    exact ⟨hside, hunb.1, hunb.2⟩
  refine ⟨hcur, fun hloc ↦ ?_⟩
  obtain ⟨β_hi, C_rect, C_sym, C_kp, c_KP,
    hβ_hi, hCr, hCsym, hCkp, hc_KP, halpha_wc, hstep⟩ := hloc
  exact hcur hβ_hi hCr hCsym hCkp hc_KP halpha_wc fun B hB ↦ hstep hB

/-! ## Section 2 (`CSKP2`): Self-Resetting `1 / 45 → 1 / 80` Step Bar Without Summability -/

/-- **`CSKP2a` (`selfResetting_singleStep_bar_and_harmonic_contrast`, `0` open hypotheses).**
1. Direct `7 / 720` self-resetting `16 ×` step (`1 / 80 + 7 / 720 = 1 / 45`);
2. Enhanced `131 / 6300` self-resetting `32 ×` + `16 ×` step via `carrier_far`;
3. Un-reset `O(1 / β_j)` harmonic divergence contrasted with uniform `≤ 7 / 720` reset slack. -/
theorem selfResetting_singleStep_bar_and_harmonic_contrast :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d) {b_step N : ℕ} [NeZero N],
      1 ≤ b_step → ∀ {β_lo β_hi : ℝ},
        swapDefect4D G F.wilsonPlaq β_lo N ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq β_hi (b_step * N) ≤
          swapDefect4D G F.wilsonPlaq β_lo N + 7 / 720 →
        swapDefect4D G F.wilsonPlaq β_hi (b_step * N) ≤ 1 / 45 ∧
        swapDefect4D G F.wilsonPlaq β_hi (16 * (b_step * N)) ≤ 1 / 80) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G) {b_step N : ℕ},
      1 ≤ b_step → 0 < N → ∀ {β_lo β_hi : ℝ},
        swapDefect4D G L.carrier.wilsonPlaq β_lo N ≤ 1 / 80 →
        swapDefect4D G L.carrier.wilsonPlaq β_hi (b_step * (32 * N)) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_lo (32 * N) + 131 / 6300 →
        swapDefect4D G L.carrier.wilsonPlaq β_hi (16 * (b_step * (32 * N))) ≤ 1 / 80) ∧
    (∀ {C_1loop β_IR Δ : ℝ}, 0 < C_1loop → 0 ≤ β_IR → 0 < Δ →
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k), C_1loop / (β_IR + ((j : ℝ) + 1) * Δ))
        atTop atTop ∧
      ((720 / 7) * C_1loop ≤ β_IR → ∀ j : ℕ,
        C_1loop / (β_IR + ((j : ℝ) + 1) * Δ) ≤ 7 / 720)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ d F b_step N _ hb β_lo β_hi h80 hstep
    have hbN_pos : 0 < b_step * N := Nat.mul_pos (by omega) (NeZero.pos N)
    let _ : NeZero (b_step * N) := ⟨hbN_pos.ne'⟩
    have h45 : swapDefect4D G F.wilsonPlaq β_hi (b_step * N) ≤ 1 / 45 := by linarith
    have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
    rw [hplaq] at h45
    have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F.rep β_hi (b_step * N) h45
    rw [← hplaq] at h45 h16
    exact ⟨h45, h16⟩
  · intro G _ _ _ _ _ _ _ _ L b_step N hb hN β_lo β_hi h80 hstep
    have h700 : swapDefect4D G L.carrier.wilsonPlaq β_lo (32 * N) ≤ 1 / 700 :=
      (carrier_far L.carrier β_lo hN h80 le_rfl).2
    have hbN_pos : 0 < b_step * (32 * N) := Nat.mul_pos (by omega) (Nat.mul_pos (by norm_num) hN)
    let _ : NeZero (b_step * (32 * N)) := ⟨hbN_pos.ne'⟩
    have h45 : swapDefect4D G L.carrier.wilsonPlaq β_hi (b_step * (32 * N)) ≤ 1 / 45 := by
      linarith
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at h45
    have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G L.carrier.rep β_hi
      (b_step * (32 * N)) h45
    rwa [← hplaq] at h16
  · intro C_1loop β_IR Δ hC hβ hΔ
    refine ⟨bare_reprojection_harmonic_diverges hC hβ hΔ, fun hIR j ↦ ?_⟩
    have hden_ge : (720 / 7) * C_1loop ≤ β_IR + ((j : ℝ) + 1) * Δ := by
      have hj_nn : 0 ≤ ((j : ℝ) + 1) * Δ := by positivity
      linarith
    have hden_pos : 0 < β_IR + ((j : ℝ) + 1) * Δ := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_iff₀ hden_pos]
    linarith

/-- Self-resetting RG descent system on `(G, L)` eliminating summable `O(1 / β^2)` step budgets:
requires only single-side `[β_floor, β_IR]` coldness at `M₀` plus a fixed per-step remainder
`≤ 7 / 720` above `β_IR`. -/
structure SelfResettingStepUNBSystem
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  /-- Base lattice side `M₀ > 0` on the compact window `[β_floor, β_IR]`. -/
  M₀ : ℕ
  hM₀_pos : 0 < M₀
  /-- Blocking ratio `b ≥ 1` (e.g. `b = 2` or `b = 3`). -/
  b : ℕ
  hb_ge_one : 1 ≤ b
  /-- Post-bulk floor `β_floor` and UV reset threshold `β_IR` (`β_floor + 2 * Δ ≤ β_IR`). -/
  β_floor : ℝ
  β_IR : ℝ
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hfloor_gap : β_floor + 2 * Δ ≤ β_IR
  /-- Single-side coldness `≤ 1 / 80` at `M₀` across the compact window `[β_floor, β_IR]`. -/
  base_cold : ∀ {γ : ℝ}, β_floor ≤ γ → γ ≤ β_IR →
    swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80
  /-- Single-step inequality above `β_IR` with **non-summable** constant slack `7 / 720`. -/
  reset_step : ∀ {β_f : ℝ} (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
    ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
      swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
        swapDefect4D G L.carrier.wilsonPlaq β_c N + 7 / 720

private def pow16bMul : ℕ → ℕ → ℕ → ℕ :=
  fun b n M ↦
    match n with
    | 0 => M
    | m + 1 => 16 * (b * pow16bMul b m M)

private lemma le_pow16bMul {b : ℕ} (hb : 1 ≤ b) (n M : ℕ) : M ≤ pow16bMul b n M := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [pow16bMul]
    exact ih.trans ((Nat.le_mul_of_pos_left _ hb).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)))

/-- **`CSKP2b` (`unboundedCold_of_selfResettingStep_without_summability`).**
Curried and bundled bridges from self-resetting `≤ 7 / 720` RG steps without summability to
`UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`. -/
theorem unboundedCold_of_selfResettingStep_without_summability
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {M₀ b_step : ℕ} {β_floor β_IR Δ : ℝ},
      0 < M₀ → 1 ≤ b_step → 0 < Δ → β_floor + 2 * Δ ≤ β_IR →
      (∀ (γ : ℝ), β_floor ≤ γ → γ ≤ β_IR →
        swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80) →
      (∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
        ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
          swapDefect4D G L.carrier.wilsonPlaq β_f (b_step * N) ≤
            swapDefect4D G L.carrier.wilsonPlaq β_c N + 7 / 720) →
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) ∧
    (∀ (S : SelfResettingStepUNBSystem G L),
      (∀ {γ : ℝ}, S.β_floor ≤ γ → γ ≤ S.β_IR → ∀ (N : ℕ), 32 * S.M₀ ≤ N →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 700) ∧
      (∀ {β : ℝ}, S.β_floor ≤ β →
        ∃ N : ℕ, 32 * S.M₀ ≤ N ∧ swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) ∧
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) := by
  have hbund : ∀ (S : SelfResettingStepUNBSystem G L),
      (∀ {γ : ℝ}, S.β_floor ≤ γ → γ ≤ S.β_IR → ∀ (N : ℕ), 32 * S.M₀ ≤ N →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 700) ∧
      (∀ {β : ℝ}, S.β_floor ≤ β →
        ∃ N : ℕ, 32 * S.M₀ ≤ N ∧ swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) ∧
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    intro S
    have hbase_far : ∀ {γ : ℝ}, S.β_floor ≤ γ → γ ≤ S.β_IR → ∀ (N : ℕ), 32 * S.M₀ ≤ N →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 700 := fun hlo hhi N hN ↦
      (carrier_far L.carrier _ S.hM₀_pos (S.base_cold hlo hhi) hN).2
    have h32_pos : 0 < 32 * S.M₀ := Nat.mul_pos (by decide) S.hM₀_pos
    have hind : ∀ (n : ℕ) {β : ℝ},
        S.β_floor ≤ β → β ≤ S.β_IR + (n : ℝ) * S.Δ →
        swapDefect4D G L.carrier.wilsonPlaq β (pow16bMul S.b n (32 * S.M₀)) ≤ 1 / 80 := by
      intro n
      induction n with
      | zero =>
        intro β hlo hhi
        simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
        have h700 := hbase_far hlo hhi (32 * S.M₀) le_rfl
        simp only [pow16bMul]
        linarith
      | succ m ih =>
        intro β hlo hhi
        by_cases hIR : β ≤ S.β_IR
        · have h700 := hbase_far hlo hIR (pow16bMul S.b (m + 1) (32 * S.M₀))
            (le_pow16bMul S.hb_ge_one (m + 1) (32 * S.M₀))
          linarith
        · set N' : ℕ := pow16bMul S.b m (32 * S.M₀)
          have hN'_ge : 32 * S.M₀ ≤ N' := le_pow16bMul S.hb_ge_one m (32 * S.M₀)
          have hN'_pos : 0 < N' := lt_of_lt_of_le h32_pos hN'_ge
          let _ : NeZero N' := ⟨hN'_pos.ne'⟩
          have hIR_le : S.β_IR ≤ β := (not_le.mp hIR).le
          obtain ⟨β_c, hβc_lo, hβc_hi, hstep⟩ := S.reset_step N' hN'_ge hIR_le
          have hβc_fl : S.β_floor ≤ β_c := by linarith [S.hfloor_gap]
          have hβc_m : β_c ≤ S.β_IR + (m : ℝ) * S.Δ := by
            push_cast at hhi
            linarith
          have hcold_N' := ih hβc_fl hβc_m
          have hbN'_pos : 0 < S.b * N' :=
            Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one S.hb_ge_one) hN'_pos
          let _ : NeZero (S.b * N') := ⟨hbN'_pos.ne'⟩
          have h45 : swapDefect4D G L.carrier.wilsonPlaq β (S.b * N') ≤ 1 / 45 := by linarith
          have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
          rw [hplaq] at h45
          have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G L.carrier.rep β
            (S.b * N') h45
          rwa [← hplaq] at h16
    have hall_β : ∀ {β : ℝ}, S.β_floor ≤ β →
        ∃ N : ℕ, 32 * S.M₀ ≤ N ∧ swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 := by
      intro β hlo
      obtain ⟨n, hn⟩ := exists_nat_ge (max 0 ((β - S.β_IR) / S.Δ))
      have hdiv : (β - S.β_IR) / S.Δ ≤ (n : ℝ) := (le_max_right _ _).trans hn
      have hβ_le : β ≤ S.β_IR + (n : ℝ) * S.Δ := by
        have hm := (div_le_iff₀ S.hΔ_pos).mp hdiv
        linarith
      exact ⟨pow16bMul S.b n (32 * S.M₀), le_pow16bMul S.hb_ge_one n (32 * S.M₀),
        hind n hlo hβ_le⟩
    refine ⟨hbase_far, hall_β, fun B ↦ ?_⟩
    set β : ℝ := max B S.β_floor
    obtain ⟨N, hN_ge, hcold⟩ := hall_β (le_max_right B S.β_floor)
    exact ⟨β, le_max_left B S.β_floor, N, lt_of_lt_of_le h32_pos hN_ge, hcold⟩
  refine ⟨fun {M₀ b_step β_floor β_IR Δ} hM₀ hb hΔ hgap hbase hreset ↦ ?_, hbund⟩
  exact (hbund
    { M₀ := M₀
      hM₀_pos := hM₀
      b := b_step
      hb_ge_one := hb
      β_floor := β_floor
      β_IR := β_IR
      Δ := Δ
      hΔ_pos := hΔ
      hfloor_gap := hgap
      base_cold := fun {γ} hlo hhi ↦ hbase γ hlo hhi
      reset_step := fun {β_f} N hN hIR ↦ hreset β_f N hN hIR }).2.2

/-! ## Section 3 (`CSKP3`): All-20-Family Bridges to `GroundedYangMills4D` & `ClayComplete` -/

/-- Statement-clean (`0` `let`/`have` binders) formulation of `J2`'s Layer-3A cover-to-quotient
transfer premise (`spanningCutSet_fourLayer_clayComplete4D`). -/
def CoverLayer3ATransferCleanHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf Δβ_1loop : ℝ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
    ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
    Tendsto δβ atTop (𝓝 0) →
    ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
        (dyadicConfBase M₁ m) ≤ 1 / 80) →
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m

/-- Mod-`5` (`dyadicConfBase M₀ (m + 5) = 16 * (2 * dyadicConfBase M₀ m)`) self-resetting
`≤ 7 / 720` step hypothesis along `faithfulTwoLoopBetaSchedule` from `5` cold initial rungs
`m < 5` (with **zero** summable `∑ ε_m` requirement). -/
def TwoLoopStride5SelfResettingColdHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (M₀ : ℕ) (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, m < 5 →
    swapDefect4D G_sc F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
  (∀ m : ℕ,
    swapDefect4D G_sc F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 5)) (2 * dyadicConfBase M₀ m) ≤
    swapDefect4D G_sc F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) + 7 / 720)

/-- **`CSKP3` (`grounded_and_clayComplete_of_localCubePeierls_or_selfResetting`).**
1. Bridges `KlineLocalCubeVarianceAndPeierlsSideAfterHyp` (`CSKP1b`, `§9CE`-repaired),
   `SelfResettingStepUNBSystem` (`CSKP2`), and `CompactPostBulkDressedColdHyp` (`IDDP3c`) to
   `Nonempty (GroundedYangMills4D G L)`;
2. Curried and bundled mod-`5` (`32 = 16 * 2`) strong-induction bridges from stride-5 `≤ 7 / 720`
   reset steps to `hcold_sc`, `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and
   `ClayCompleteFaithfulYangMills4D`. -/
theorem grounded_and_clayComplete_of_localCubePeierls_or_selfResetting :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G)
      (hfaith : Function.Injective L.carrier.rep.ρ)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
      (KlineLocalCubeVarianceAndPeierlsSideAfterHyp
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ∨
        Nonempty (SelfResettingStepUNBSystem G L) ∨
        ∃ S_iddp : KlineIteratedDressedDescentSystem
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith),
          CompactPostBulkDressedColdHyp S_iddp) →
      (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
          ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀)) →
      Nonempty (GroundedYangMills4D G L)) ∧
    (∀ {G_sc G : Type}
      [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      (∀ m : ℕ, m < 5 →
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 5)) (2 * dyadicConfBase M₀ m) ≤
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) + 7 / 720) →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
      ∀ (Δβ_1loop : ℝ),
        CoverLayer3ATransferCleanHyp F_sc L ℓ_conf Δβ_1loop →
        Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
          L_sc F_sc π_G L ℓ_conf Δβ_1loop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        Nonempty (GroundedYangMills4D G L) ∧
        Nonempty (ClayCompleteYangMills4D G L) ∧
        ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    (∀ {G_sc G : Type}
      [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      TwoLoopStride5SelfResettingColdHyp F_sc M₀ β_sc₀ δβ_sc →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
      ∀ (Δβ_1loop : ℝ),
        CoverLayer3ATransferCleanHyp F_sc L ℓ_conf Δβ_1loop →
        Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
          L_sc F_sc π_G L ℓ_conf Δβ_1loop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        Nonempty (GroundedYangMills4D G L) ∧
        Nonempty (ClayCompleteYangMills4D G L) ∧
        ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  have hcur_j2 : ∀ {G_sc G : Type}
      [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      (∀ m : ℕ, m < 5 →
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 5)) (2 * dyadicConfBase M₀ m) ≤
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) + 7 / 720) →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
      ∀ (Δβ_1loop : ℝ),
        CoverLayer3ATransferCleanHyp F_sc L ℓ_conf Δβ_1loop →
        Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
          L_sc F_sc π_G L ℓ_conf Δβ_1loop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        Nonempty (GroundedYangMills4D G L) ∧
        Nonempty (ClayCompleteYangMills4D G L) ∧
        ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
    intro G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L_sc d_sc F_sc L π_G hπG_ker_fin
      ℓ_conf hℓ M₀ _ β_sc₀ hβ_sc₀ δβ_sc hδ_lo hδ_zero hbase5 hstep5 hlayer2A Δβ_1loop h3A h3B
    have hcold_sc : ∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm5 : m < 5
        · exact hbase5 m hm5
        · set q : ℕ := m - 5
          have hm_eq : m = q + 5 := by omega
          have hq_lt : q < m := by omega
          have hq_cold := ih q hq_lt
          have hN_pos : 0 < dyadicConfBase M₀ q := dyadicConfBase_pos (NeZero.pos M₀) q
          let _ : NeZero (dyadicConfBase M₀ q) := ⟨hN_pos.ne'⟩
          have h16 := (selfResetting_singleStep_bar_and_harmonic_contrast.1 F_sc
            (by decide : 1 ≤ 2) hq_cold (hstep5 q)).2
          have hdyad : dyadicConfBase M₀ (q + 5) = 16 * (2 * dyadicConfBase M₀ q) := by
            unfold dyadicConfBase; ring
          rw [hm_eq, hdyad]
          exact h16
    refine ⟨hcold_sc, spanningCutSet_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ
      hβ_sc₀ hδ_lo hδ_zero hcold_sc hlayer2A Δβ_1loop ?_ h3B⟩
    intro M₁ _ β_cross hβc δβ hδ_l hδ_z K hK hc
    obtain ⟨r_UV, hr_pos, hr⟩ := h3A hβc hδ_l hδ_z K hK hc
    refine ⟨r_UV, hr_pos, ?_⟩
    intro _ hk _ hδ0 hδr
    obtain ⟨ε_seq, hε0, hε⟩ := hr hk hδ0 hδr
    exact ⟨ε_seq, hε0, hε⟩
  refine ⟨?_, hcur_j2, ?_⟩
  · intro G _ _ _ _ _ _ _ _ L hfaith ℓ_conf hℓ M₀ _ hdisj hlayer2A
    have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
      rcases hdisj with hloc | hsr | ⟨S_iddp, hpost⟩
      · exact ((klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)).2 hloc).2.1
      · rcases hsr with ⟨S⟩
        exact ((unboundedCold_of_selfResettingStep_without_summability G L).2 S).2.2
      · exact ((unboundedCold_of_iteratedDressedDescent_and_postBulkWindow
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) S_iddp).2 hpost).1
    exact groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L hfaith hℓ hunb hlayer2A
  · intro G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L_sc d_sc F_sc L π_G hπG_ker_fin
      ℓ_conf hℓ M₀ _ β_sc₀ hβ_sc₀ δβ_sc hδ_lo hδ_zero hstride5 hlayer2A Δβ_1loop h3A h3B
    exact hcur_j2 L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_lo hδ_zero
      hstride5.1 hstride5.2 hlayer2A Δβ_1loop h3A h3B

/-! ## Section 4 (`CSKP4`): Concrete `SU(2)` & `#P1 SU(3)` Checks -/

/-- **`CSKP4` (`cskp_su2_su3_duhamel_selfResetting_and_harmonic_anchor`, `0` open hypotheses).**
Unconditional `Rule 15.6` verification across `CSKP1`–`CSKP3` on `SUNGroup 2` (`SU(2)`) and `#P1
SUNGroup 3` (`SU(3)`), plus `¬ SimplyConnectedSpace (SONGroup 3)`. -/
theorem cskp_su2_su3_duhamel_selfResetting_and_harmonic_anchor :
    (∀ {β : ℝ} (L_c : ℕ) [NeZero L_c], 0 ≤ β →
      |dressedSwapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β 0 L_c
          (fun _ ↦ 0) (fun _ ↦ 0) -
        swapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β L_c| ≤ 0) ∧
    (∀ (r_sym : (PatchLinkIdx 2 → SUNGroup 3) → ℝ)
      (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
      combineCubeCumulantAndPeierls r_sym w_peierls 1 = w_peierls 1 ∧
      combineCubeCumulantAndPeierls r_sym w_peierls 3 = w_peierls 3) ∧
    (∀ (N : ℕ) [NeZero N] {β_lo β_hi : ℝ},
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_lo N ≤ 1 / 80 →
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_hi (2 * N) ≤
        swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_lo N +
          7 / 720 →
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_hi
        (16 * (2 * N)) ≤ 1 / 80) ∧
    (∀ (N : ℕ) [NeZero N] {β_lo β_hi : ℝ},
      swapDefect4D (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_lo N ≤ 1 / 80 →
      swapDefect4D (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_hi (2 * N) ≤
        swapDefect4D (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_lo N + 7 / 720 →
      swapDefect4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_hi (16 * (2 * N)) ≤ 1 / 80) ∧
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (103 + ((j : ℝ) + 1) * 1))
      atTop atTop ∧
    (∀ j : ℕ, (1 : ℝ) / (103 + ((j : ℝ) + 1) * 1) ≤ 7 / 720) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hharm := selfResetting_singleStep_bar_and_harmonic_contrast.2.2
    (one_pos : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 103) (one_pos : (0 : ℝ) < 1)
  refine ⟨?_, ?_, ?_, ?_, hharm.1, hharm.2 (by norm_num),
    so3_not_simplyConnectedSpace_and_guard_refusal.1⟩
  · intro β L_c _ hβ
    have hz := cskp_duhamel_singleCube_translation_cancel (SUNGroup 3) (L_c := L_c)
      (continuous_charPlaq (SUNGroup 3) (sunFundRep 3))
      (c_rect := 0) (c₀ := 0) (ε_per := 0) (B_wh := 0) (B_wf := 0) hβ
      (K_half := fun _ ↦ 0) (K_full := fun _ ↦ 0) continuous_const continuous_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) continuous_const continuous_const
      (fun _ ↦ by unfold symanzikPolymerTilt; simp)
      (fun _ ↦ by unfold symanzikPolymerTilt; simp)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ by
        unfold tiltedExpect4D
        simp only [mul_zero, integral_zero, zero_div, sub_self, abs_zero, le_rfl])
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    linarith
  · intro r_sym w_peierls
    refine ⟨?_, ?_⟩
    · funext P; unfold combineCubeCumulantAndPeierls; simp
    · funext P; unfold combineCubeCumulantAndPeierls; simp
  · intro N _ β_lo β_hi h80 hstep
    exact (selfResetting_singleStep_bar_and_harmonic_contrast.1
      (sunFaithfulGaugeCarrier 2 le_rfl) (by decide : 1 ≤ 2) h80 hstep).2
  · intro N _ β_lo β_hi h80 hstep
    exact (selfResetting_singleStep_bar_and_harmonic_contrast.1
      (sunFaithfulGaugeCarrier 3 (by decide)) (by decide : 1 ≤ 2) h80 hstep).2

end

end Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D
