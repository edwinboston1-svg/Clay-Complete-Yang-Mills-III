/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanSquareInterdependenceFromTheMixedRatio4D
import Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D

/-!
# The two mean-square hypotheses of the slope at a soft bottom rung
(`Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D`, `SBR1` to `SBR6`)

Statement S2 in its slope form (the paper's Theorem 8.21, root 1078's
`abs_defectSlope_le_of_meanSquare`) asks four things of the base of a ladder: (a) root 1066's
`KernelRatioCovBoundMS` with weighted rows below one, (b) its `FibreMeanMatchMS`, (c) the
oscillations of the half box's pinned block, (d) the mismatch `m` of the pinned blocks. This
module proves (a) and (b) for every depth, every bare coupling and every base box, from
`|s| ≤ b` and the size of the bottom width `a = aSeq 0` alone: with
`c = ((exp (4 |a| b) - 1) / 2) ^ 2`, the matrix of (a) is the constant `c`, and (b) holds with
the constant `4 |a| b`. Its rows are below one once `|Link4D (boxFull4D L_c)| · c < 1`.

## What it binds

Root 1064's Gibbs mean and its Schwarz inequality, root 1084's `gibbs_add_msi`,
`gibbs_le_gibbs_msi` and `kernelRatioCovBoundMS_of_mixedRatio`; `IMD`'s kernel ratio bounds,
the fibre mean of one block step, `stepStapledWeight_mixedRatio_of_fibreMean_le` and the
peeling of the bottom rung; root 1066's `seamSegment`, `exists_obs_seamLog` and
`fibreMeanMatchMS_of_fibreMeanMatch`; root 1058's `FibreMeanMatch`; root 1078's slope theorem.

## What it proves

1. **`SBR1` (`gibbs_const_sbr`, `gibbs_centred_mul`, `gibbs_sq_dev_le_of_bounds`,
   `gibbs_mul_le_of_bounds`).** Under any weight, for observables with values in `[lo, hi]`:
   the variance is at most `((hi - lo) / 2) ^ 2` (Popoviciu), and with `0 < lo`,
   `E[f f'] ≤ (1 + ((hi - lo) / (2 lo)) ^ 2) E[f] E[f']` (the Schwarz inequality on the
   covariance).
2. **`SBR2` (`linkKerRatio_le_exp`, `stepFibreMean_eq_gibbs`, `stepFibreMean_le_of_le_sbr`,
   `fibreMean_linkKerRatio_mem_sbr`, `stepFibreMean_mul_le_of_bound`).** The kernel ratio of a
   link lies in `[exp (-2 |a| b), exp (2 |a| b)]`; the fibre mean of one block step IS a Gibbs
   mean; hence `E_V[r r'] ≤ (1 + c) E_V[r] E_V[r']` at every coarse field and every pair of
   values.
3. **`SBR3` (`iterStapledBoltzmann4D_mixedRatio_le_of_bound`).** THE MIXED RATIO OF THE COARSEST
   WEIGHT OF THE LADDER at every depth, every box and every coupling is at most `1 + c`.
4. **`SBR4` (`tiltW_log_ratio_mixed_le`, `splitWeight_mixed_le`).** The geometric segment
   between two positive weights keeps a common bound of their mixed ratios; the split weight of
   a half box has the half box's bound at two links of one half and the ratio `1` at two links
   of different halves.
5. **`SBR5` (`kernelRatioCovBoundMS_of_bottomWidth`, `fibreMeanMatch_of_bottomWidth`,
   `fibreMeanMatchMS_of_bottomWidth`).** HYPOTHESES (a) AND (b) OF THE SLOPE THEOREM:
   `KernelRatioCovBoundMS` with the constant matrix `c`, `FibreMeanMatch` with the factor
   `exp (4 |a| b)`, `FibreMeanMatchMS` with the constant `4 |a| b`.
6. **`SBR6` (`abs_defectSlope_le_of_bottomWidth`).** THEOREM 8.21 AT A SOFT BOTTOM RUNG: with
   `α = |Link4D (boxFull4D L_c)| · c < 1`, the slope of the swap defect on the side
   `2 ^ (r + 1) L_c` is at most `4 |a| b (Σ d₀ + Σ d₁) / (1 - α) + m`; the oscillations of the
   pinned block and the mismatch are the only hypotheses.

## Its strength

Items 1 to 5 take no hypothesis beyond continuity of `s` and `|s| ≤ b`. Item 6 takes (c) and
(d). WHAT ITEM 6 SAYS ABOUT THE SEESAW. The proof of root 1078 writes the slope as the sum of
three brackets; the first two are bounded by the first two terms of item 6, the third is the
mismatch. At a bottom width where `4 |a| b` and `c` are small, the first two terms are small,
so the mismatch equals the slope up to them, and item 6 then bounds the slope by itself plus a
small term. The infrared information reaches the base weights only at widths where the bottom
kernel ratios vary by a factor of order one; there the constant matrix `c` of item 5 has rows
of order one, and (a) asks the decay of the fibre covariance of the bottom kernel ratios in the
distance of the two links (root 1039, `IMD4`). The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section SBRGeneral

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-! ## Section 1 (`SBR1`). Products of two observables with values in one interval -/

/-- **`SBR1` (`gibbs_const_sbr`).** The Gibbs mean of a constant is the constant. -/
theorem gibbs_const_sbr {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (c : ℝ) :
    gibbs μ W (fun _ ↦ c) = c := by
  classical
  unfold gibbs
  simp_rw [mul_comm _ c]
  rw [integral_const_mul, mul_div_assoc, div_self (integral_W_pos (μ := μ) hW).ne', mul_one]

/-- **`SBR1` (`gibbs_centred_mul`).** The Gibbs mean of the product of two centred observables
    is the mean of the product minus the product of the means. -/
theorem gibbs_centred_mul {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f f' : (S → G) → ℝ} {K K' : ℝ} (hf : Obs f K) (hf' : Obs f' K') :
    gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (f' ω - gibbs μ W f')) =
      gibbs μ W (fun ω ↦ f ω * f' ω) - gibbs μ W f * gibbs μ W f' := by
  classical
  have o1 : Obs (fun ω ↦ f ω * f' ω) _ := obs_mul_of_obs hf hf'
  have o2 : Obs (fun ω ↦ gibbs μ W f * f' ω) _ := obs_const_mul_of_obs hf' (gibbs μ W f)
  have o3 : Obs (fun ω ↦ gibbs μ W f' * f ω) _ := obs_const_mul_of_obs hf (gibbs μ W f')
  have o12 : Obs (fun ω ↦ f ω * f' ω - gibbs μ W f * f' ω) _ := obs_sub_of_obs o1 o2
  have o123 : Obs (fun ω ↦ f ω * f' ω - gibbs μ W f * f' ω - gibbs μ W f' * f ω) _ :=
    obs_sub_of_obs o12 o3
  have oc : Obs (fun _ : S → G ↦ gibbs μ W f * gibbs μ W f')
      |gibbs μ W f * gibbs μ W f'| := ⟨measurable_const, fun _ ↦ le_rfl⟩
  have e : (fun ω ↦ (f ω - gibbs μ W f) * (f' ω - gibbs μ W f')) =
      fun ω ↦ (f ω * f' ω - gibbs μ W f * f' ω - gibbs μ W f' * f ω) +
        gibbs μ W f * gibbs μ W f' := by
    funext ω
    ring
  rw [e, gibbs_add_msi hW o123 oc, gibbs_sub hW o12 o3, gibbs_sub hW o1 o2,
    gibbs_const_mul_fun, gibbs_const_mul_fun, gibbs_const_sbr (μ := μ) hW]
  ring

/-- **`SBR1` (`gibbs_sq_dev_le_of_bounds`).** POPOVICIU'S BOUND: for an observable with values
    in `[lo, hi]`, its variance under any weight is at most `((hi - lo) / 2) ^ 2`. -/
theorem gibbs_sq_dev_le_of_bounds {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) {lo hi : ℝ} (hfl : ∀ ω, lo ≤ f ω)
    (hfh : ∀ ω, f ω ≤ hi) :
    gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) ^ 2) ≤ ((hi - lo) / 2) ^ 2 := by
  classical
  have hc := gibbs_centred_mul (μ := μ) hW hf hf
  have e1 : (fun ω ↦ (f ω - gibbs μ W f) ^ 2) =
      fun ω ↦ (f ω - gibbs μ W f) * (f ω - gibbs μ W f) := by
    funext ω
    ring
  have oL : Obs (fun ω ↦ f ω * f ω) _ := obs_mul_of_obs hf hf
  have oa : Obs (fun ω ↦ (lo + hi) * f ω) _ := obs_const_mul_of_obs hf (lo + hi)
  have oc : Obs (fun _ : S → G ↦ lo * hi) |lo * hi| := ⟨measurable_const, fun _ ↦ le_rfl⟩
  have oR : Obs (fun ω ↦ (lo + hi) * f ω - lo * hi) _ := obs_sub_of_obs oa oc
  have hmono := gibbs_le_gibbs_msi (μ := μ) hW oL oR (fun ω ↦ by nlinarith [hfl ω, hfh ω])
  rw [gibbs_sub hW oa oc, gibbs_const_mul_fun, gibbs_const_sbr (μ := μ) hW] at hmono
  have hAlo : lo ≤ gibbs μ W f := le_gibbs_of_le hW hf lo hfl
  have hAhi : gibbs μ W f ≤ hi := gibbs_le_of_le hW hf hi hfh
  rw [e1, hc]
  nlinarith [sq_nonneg (gibbs μ W f - (lo + hi) / 2)]

/-- **`SBR1` (`gibbs_mul_le_of_bounds`).** For two observables with values in `[lo, hi]`,
    `0 < lo`: `E[f f'] ≤ (1 + ((hi - lo) / (2 lo)) ^ 2) E[f] E[f']` under any weight. -/
theorem gibbs_mul_le_of_bounds {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f f' : (S → G) → ℝ} {K K' : ℝ} (hf : Obs f K) (hf' : Obs f' K') {lo hi : ℝ}
    (hlo : 0 < lo) (hfl : ∀ ω, lo ≤ f ω) (hfh : ∀ ω, f ω ≤ hi) (hfl' : ∀ ω, lo ≤ f' ω)
    (hfh' : ∀ ω, f' ω ≤ hi) :
    gibbs μ W (fun ω ↦ f ω * f' ω) ≤
      (1 + ((hi - lo) / (2 * lo)) ^ 2) * (gibbs μ W f * gibbs μ W f') := by
  classical
  have hAlo : lo ≤ gibbs μ W f := le_gibbs_of_le hW hf lo hfl
  have hBlo : lo ≤ gibbs μ W f' := le_gibbs_of_le hW hf' lo hfl'
  have hcen := gibbs_centred_mul (μ := μ) hW hf hf'
  have hvf := gibbs_sq_dev_le_of_bounds (μ := μ) hW hf hfl hfh
  have hvf' := gibbs_sq_dev_le_of_bounds (μ := μ) hW hf' hfl' hfh'
  have oA : Obs (fun _ : S → G ↦ gibbs μ W f) |gibbs μ W f| := ⟨measurable_const, fun _ ↦ le_rfl⟩
  have oB : Obs (fun _ : S → G ↦ gibbs μ W f') |gibbs μ W f'| :=
    ⟨measurable_const, fun _ ↦ le_rfl⟩
  have oa : Obs (fun ω ↦ f ω - gibbs μ W f) _ := obs_sub_of_obs hf oA
  have ob : Obs (fun ω ↦ f' ω - gibbs μ W f') _ := obs_sub_of_obs hf' oB
  have hsch := sq_gibbs_mul_le (μ := μ) hW oa ob
  have hv0 : 0 ≤ gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) ^ 2) :=
    le_gibbs_of_le hW (obs_sq_of_obs oa) 0 (fun ω ↦ sq_nonneg _)
  have hv0' : 0 ≤ gibbs μ W (fun ω ↦ (f' ω - gibbs μ W f') ^ 2) :=
    le_gibbs_of_le hW (obs_sq_of_obs ob) 0 (fun ω ↦ sq_nonneg _)
  have hD0 : 0 ≤ ((hi - lo) / 2) ^ 2 := sq_nonneg _
  have hprod : gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (f' ω - gibbs μ W f')) ^ 2 ≤
      ((hi - lo) / 2) ^ 2 * ((hi - lo) / 2) ^ 2 :=
    le_trans hsch (mul_le_mul hvf hvf' hv0' hD0)
  have hcov : gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (f' ω - gibbs μ W f')) ≤
      ((hi - lo) / 2) ^ 2 := by
    by_contra hcon
    have hlt := not_le.mp hcon
    nlinarith [hprod, hlt, hD0]
  have hlo' : lo ≠ 0 := hlo.ne'
  have hcD : ((hi - lo) / (2 * lo)) ^ 2 * lo ^ 2 = ((hi - lo) / 2) ^ 2 := by
    field_simp
  have hlo2 : lo ^ 2 ≤ gibbs μ W f * gibbs μ W f' := by nlinarith
  have hc0 : 0 ≤ ((hi - lo) / (2 * lo)) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hlo2 hc0
  generalize ((hi - lo) / (2 * lo)) ^ 2 = c at hcD hc0 hmul ⊢
  nlinarith [hcen, hcov, hcD, hmul]

/-! ## Section 4, general part (`SBR4`). The geometric segment of two weights -/

omit [Fintype S] [MeasurableSpace G] [Nonempty G] in
/-- **`SBR4` (`tiltW_log_ratio_mixed_le`).** THE SEGMENT KEEPS A COMMON BOUND. For positive
    weights `W`, `W'` and `0 ≤ lam ≤ 1`, the weight `W ^ (1 - lam) W' ^ lam` (the tilt of `W`
    by `lam log (W' / W)`) satisfies at four points every bound `ρ` of the mixed ratio that `W`
    and `W'` both satisfy there. -/
theorem tiltW_log_ratio_mixed_le {W W' : (S → G) → ℝ} (hW : ∀ ω, 0 < W ω)
    (hW' : ∀ ω, 0 < W' ω) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (x x₁ x₂ x₁₂ : S → G) (h₁ : W x₁₂ * W x ≤ ρ * (W x₁ * W x₂))
    (h₂ : W' x₁₂ * W' x ≤ ρ * (W' x₁ * W' x₂)) :
    tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam x₁₂ *
        tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam x ≤
      ρ * (tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam x₁ *
        tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam x₂) := by
  have e : ∀ y, tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam y =
      Real.exp ((1 - lam) * Real.log (W y) + lam * Real.log (W' y)) := by
    intro y
    simp only [tiltW]
    rw [Real.log_div (hW' y).ne' (hW y).ne']
    calc W y * Real.exp (lam * (Real.log (W' y) - Real.log (W y)))
        = Real.exp (Real.log (W y)) *
            Real.exp (lam * (Real.log (W' y) - Real.log (W y))) := by
          rw [Real.exp_log (hW y)]
      _ = Real.exp ((1 - lam) * Real.log (W y) + lam * Real.log (W' y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have l₁ : Real.log (W x₁₂) + Real.log (W x) ≤
      Real.log ρ + (Real.log (W x₁) + Real.log (W x₂)) := by
    rw [← Real.log_mul (hW x₁₂).ne' (hW x).ne', ← Real.log_mul (hW x₁).ne' (hW x₂).ne',
      ← Real.log_mul hρ.ne' (mul_pos (hW x₁) (hW x₂)).ne']
    exact Real.log_le_log (mul_pos (hW x₁₂) (hW x)) h₁
  have l₂ : Real.log (W' x₁₂) + Real.log (W' x) ≤
      Real.log ρ + (Real.log (W' x₁) + Real.log (W' x₂)) := by
    rw [← Real.log_mul (hW' x₁₂).ne' (hW' x).ne', ← Real.log_mul (hW' x₁).ne' (hW' x₂).ne',
      ← Real.log_mul hρ.ne' (mul_pos (hW' x₁) (hW' x₂)).ne']
    exact Real.log_le_log (mul_pos (hW' x₁₂) (hW' x)) h₂
  rw [e x₁₂, e x, e x₁, e x₂, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log hρ,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left l₁ (sub_nonneg.mpr hl1),
    mul_le_mul_of_nonneg_left l₂ hl0]

end SBRGeneral

end

end Aperanton.Measure

namespace Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators

noncomputable section

section SBRLadder

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.MeanSquareInterdependenceFromTheMixedRatio4D

/-! ## Section 2 (`SBR2`). The kernel ratios of the bottom rung -/

/-- **`SBR2` (`linkKerRatio_le_exp`).** For `|s| ≤ b` the ratio of two values of a link kernel
    is at most `exp (2 |a| b)`: the mirror of `IMD4`'s lower bound. -/
theorem linkKerRatio_le_exp (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ) (ℓ : Link4D Nc) (v g : G)
    (U : Link4D Nf → G) :
    linkKerRatio G s a ℓ v g U ≤ Real.exp (2 * (|a| * b)) := by
  have hN : 0 < stapledLinkNorm G s a U ℓ := stapledLinkNorm_pos G hs a U ℓ
  have hg := abs_le.mp (abs_stapledLinkAct_le hb a U ℓ g)
  have hv := abs_le.mp (abs_stapledLinkAct_le hb a U ℓ v)
  unfold linkKerRatio stapledLinkKer
  rw [div_div_div_cancel_right₀ hN.ne', ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith [hg.2, hv.1])

/-- **`SBR2` (`stepFibreMean_eq_gibbs`).** The fibre mean of one block step at the coarse field
    `V` IS the Gibbs mean under the weight `stapledBlockKer(·, V) ω`. -/
theorem stepFibreMean_eq_gibbs (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (ω : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) (F : (Link4D Nf → G) → ℝ) :
    stepFibreMean G s a ω V F =
      Aperanton.Measure.gibbs (probHaar G)
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U) F := rfl

/-- **`SBR2` (`stepFibreMean_le_of_le_sbr`).** The fibre mean of a continuous function that is
    at most `c` is at most `c`: the mirror of `IMD4`'s `stepFibreMean_ge_of_ge`. -/
theorem stepFibreMean_le_of_le_sbr (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) {c : ℝ}
    (hc : ∀ U, F U ≤ c) :
    stepFibreMean G s a ω V F ≤ c := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
    (continuous_stapledBlockKer_left G hs a V).mul hω
  unfold stepFibreMean
  rw [div_le_iff₀ hW]
  unfold stepStapledWeight
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_linkHaar4D G (hκ.mul hF))
    (integrable_continuous_linkHaar4D G (continuous_const.mul hκ)) fun U ↦ ?_
  dsimp only
  have hpos : 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
    (mul_pos (stapledBlockKer_pos G hs a U V) (hωpos U)).le
  nlinarith [mul_le_mul_of_nonneg_left (hc U) hpos]

/-- **`SBR2` (`fibreMean_linkKerRatio_mem_sbr`).** The fibre mean of the bottom rung's kernel
    ratio of a link lies in `[exp (-2 |a| b), exp (2 |a| b)]`, at every depth and every field. -/
theorem fibreMean_linkKerRatio_mem_sbr (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    Real.exp (-(2 * (|aSeq 0| * b))) ≤
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) ∧
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) ≤
        Real.exp (2 * (|aSeq 0| * b)) :=
  ⟨stepFibreMean_ge_of_ge G hs (aSeq 0) (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
      (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V
      (continuous_linkKerRatio G hs (aSeq 0) ℓ (V ℓ) g)
      (fun U ↦ linkKerRatio_ge G hs hb (aSeq 0) ℓ (V ℓ) g U),
    stepFibreMean_le_of_le_sbr G hs (aSeq 0) (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
      (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V
      (continuous_linkKerRatio G hs (aSeq 0) ℓ (V ℓ) g)
      (fun U ↦ linkKerRatio_le_exp G hs hb (aSeq 0) ℓ (V ℓ) g U)⟩

/-- **`SBR2` (`stepFibreMean_mul_le_of_bound`).** THE FIBRE COVARIANCE OF TWO KERNEL RATIOS IS
    BOUNDED BY THE KERNEL ALONE: for `|s| ≤ b`, at every coarse field and every pair of values,
    `E_V[r r'] ≤ (1 + ((exp (4 |a| b) - 1) / 2) ^ 2) E_V[r] E_V[r']`. -/
theorem stepFibreMean_mul_le_of_bound (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (a : ℝ) {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) (ℓ ℓ' : Link4D Nc) (g h : G) :
    stepFibreMean G s a ω V
        (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) ≤
      (1 + ((Real.exp (4 * (|a| * b)) - 1) / 2) ^ 2) *
        (stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U)) := by
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
    (continuous_stapledBlockKer_left G hs a V).mul hω
  have hκpos : ∀ U, 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
    fun U ↦ mul_pos (stapledBlockKer_pos G hs a U V) (hωpos U)
  obtain ⟨m, M, hWt⟩ := weight_of_continuous_pos hκ hκpos
  have hr : Aperanton.Measure.Obs (fun U : Link4D Nf → G ↦ linkKerRatio G s a ℓ (V ℓ) g U)
      (Real.exp (2 * (|a| * b))) :=
    ⟨(continuous_linkKerRatio G hs a ℓ (V ℓ) g).measurable, fun U ↦ by
      rw [abs_of_pos (linkKerRatio_pos G hs a ℓ (V ℓ) g U)]
      exact linkKerRatio_le_exp G hs hb a ℓ (V ℓ) g U⟩
  have hr' : Aperanton.Measure.Obs (fun U : Link4D Nf → G ↦ linkKerRatio G s a ℓ' (V ℓ') h U)
      (Real.exp (2 * (|a| * b))) :=
    ⟨(continuous_linkKerRatio G hs a ℓ' (V ℓ') h).measurable, fun U ↦ by
      rw [abs_of_pos (linkKerRatio_pos G hs a ℓ' (V ℓ') h U)]
      exact linkKerRatio_le_exp G hs hb a ℓ' (V ℓ') h U⟩
  have key := Aperanton.Measure.gibbs_mul_le_of_bounds (μ := probHaar G) hWt hr hr'
    (Real.exp_pos (-(2 * (|a| * b))))
    (fun U ↦ linkKerRatio_ge G hs hb a ℓ (V ℓ) g U)
    (fun U ↦ linkKerRatio_le_exp G hs hb a ℓ (V ℓ) g U)
    (fun U ↦ linkKerRatio_ge G hs hb a ℓ' (V ℓ') h U)
    (fun U ↦ linkKerRatio_le_exp G hs hb a ℓ' (V ℓ') h U)
  have hc : (Real.exp (2 * (|a| * b)) - Real.exp (-(2 * (|a| * b)))) /
      (2 * Real.exp (-(2 * (|a| * b)))) = (Real.exp (4 * (|a| * b)) - 1) / 2 := by
    have hE : Real.exp (4 * (|a| * b)) * Real.exp (-(2 * (|a| * b))) =
        Real.exp (2 * (|a| * b)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hl : 0 < Real.exp (-(2 * (|a| * b))) := Real.exp_pos _
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2 : ℝ) * hE
  rw [hc] at key
  simpa only [stepFibreMean_eq_gibbs] using key

/-! ## Section 3 (`SBR3`). The mixed ratio of the coarsest weight of the ladder -/

/-- **`SBR3` (`iterStapledBoltzmann4D_mixedRatio_le_of_bound`).** THE MIXED RATIO OF THE
    COARSEST WEIGHT OF THE LADDER, at every depth, every box and every bare coupling, is at most
    `1 + ((exp (4 |aSeq 0| b) - 1) / 2) ^ 2`. -/
theorem iterStapledBoltzmann4D_mixedRatio_le_of_bound (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc}
    (hne : ℓ' ≠ ℓ) (g h : G) :
    iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1)
          (Function.update (Function.update V ℓ g) ℓ' h) *
        iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V ≤
      (1 + ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) *
        (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) (Function.update V ℓ g) *
          iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) (Function.update V ℓ' h)) := by
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
  exact stepStapledWeight_mixedRatio_of_fibreMean_le G hs (aSeq 0)
    (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
    (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V hne g h
    (stepFibreMean_mul_le_of_bound G hs hb (aSeq 0)
      (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
      (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V ℓ ℓ' g h)

/-! ## Section 4 (`SBR4`). The split weight -/

/-- **`SBR4` (`splitWeight_mixed_le`).** THE SPLIT WEIGHT OF A HALF BOX keeps the half box's
    bound `ρ ≥ 1` of the mixed ratio at two links of one half, and has the mixed ratio `1` at
    two links of different halves. -/
theorem splitWeight_mixed_le {G : Type*} [MeasurableSpace G] {L : ℕ} [NeZero L]
    {W_h : (Link4D (boxHalf4D L) → G) → ℝ} (hpos : ∀ v, 0 < W_h v) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hmix : ∀ (v : Link4D (boxHalf4D L) → G) {e e' : Link4D (boxHalf4D L)}, e' ≠ e →
      ∀ g h : G, W_h (Function.update (Function.update v e g) e' h) * W_h v ≤
        ρ * (W_h (Function.update v e g) * W_h (Function.update v e' h)))
    (V : Link4D (boxFull4D L) → G) {ℓ ℓ' : Link4D (boxFull4D L)} (hne : ℓ' ≠ ℓ) (g h : G) :
    splitWeight W_h (Function.update (Function.update V ℓ g) ℓ' h) * splitWeight W_h V ≤
      ρ * (splitWeight W_h (Function.update V ℓ g) *
        splitWeight W_h (Function.update V ℓ' h)) := by
  have hP := fun v ↦ (hpos v).le
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L).surjective ℓ
  obtain ⟨y, rfl⟩ := (splitLinkEquiv L).surjective ℓ'
  rcases x with e | e <;> rcases y with e' | e'
  · have hee : e' ≠ e := fun h' ↦ hne (by rw [h'])
    simp only [splitLinkEquiv_inl, splitWeight, halfProj0_update_embed0,
      halfProj1_update_embed0]
    nlinarith [mul_le_mul_of_nonneg_right (hmix (halfProj0 G L V) hee g h)
      (sq_nonneg (W_h (halfProj1 G L V)))]
  · simp only [splitLinkEquiv_inl, splitLinkEquiv_inr, splitWeight, halfProj0_update_embed0,
      halfProj1_update_embed0, halfProj0_update_embed1, halfProj1_update_embed1]
    have hQ : 0 ≤ W_h (Function.update (halfProj0 G L V) e g) *
        W_h (Function.update (halfProj1 G L V) e' h) *
        (W_h (halfProj0 G L V) * W_h (halfProj1 G L V)) :=
      mul_nonneg (mul_nonneg (hP _) (hP _)) (mul_nonneg (hP _) (hP _))
    nlinarith [mul_le_mul_of_nonneg_right hρ hQ]
  · simp only [splitLinkEquiv_inl, splitLinkEquiv_inr, splitWeight, halfProj0_update_embed0,
      halfProj1_update_embed0, halfProj0_update_embed1, halfProj1_update_embed1]
    have hQ : 0 ≤ W_h (Function.update (halfProj0 G L V) e' h) *
        W_h (Function.update (halfProj1 G L V) e g) *
        (W_h (halfProj0 G L V) * W_h (halfProj1 G L V)) :=
      mul_nonneg (mul_nonneg (hP _) (hP _)) (mul_nonneg (hP _) (hP _))
    nlinarith [mul_le_mul_of_nonneg_right hρ hQ]
  · have hee : e' ≠ e := fun h' ↦ hne (by rw [h'])
    simp only [splitLinkEquiv_inr, splitWeight, halfProj0_update_embed1,
      halfProj1_update_embed1]
    nlinarith [mul_le_mul_of_nonneg_right (hmix (halfProj1 G L V) hee g h)
      (sq_nonneg (W_h (halfProj0 G L V)))]

/-! ## Section 5 (`SBR5`). Hypotheses (a) and (b) of the slope theorem -/

/-- **`SBR5` (`kernelRatioCovBoundMS_of_bottomWidth`).** HYPOTHESIS (a): for `|s| ≤ b`, root
    1066's `KernelRatioCovBoundMS` holds at every depth, every coupling and every base box with
    the constant matrix `((exp (4 |aSeq 0| b) - 1) / 2) ^ 2`. -/
theorem kernelRatioCovBoundMS_of_bottomWidth (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    KernelRatioCovBoundMS G s aSeq β₀ L_c r
      (fun _ _ ↦ ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) := by
  have hc0 : 0 ≤ ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2 := sq_nonneg _
  refine kernelRatioCovBoundMS_of_mixedRatio G s aSeq β₀ L_c r
    (fun _ _ ↦ ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) (fun _ _ ↦ hc0) ?_
  intro lam hlam
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨K, hK⟩ := exists_obs_seamLog G hs aSeq β₀ L_c r
  refine ⟨_, _, Aperanton.Measure.weight_tiltW hWf hK lam, fun ℓ ℓ' hne V g h ↦ ?_⟩
  have hfpos := fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V
  have hhpos := fun v ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) v
  have hspos : ∀ V : Link4D (boxFull4D L_c) → G,
      0 < splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) V :=
    fun V ↦ mul_pos (hhpos _) (hhpos _)
  exact Aperanton.Measure.tiltW_log_ratio_mixed_le hfpos hspos hlam.1 hlam.2
    (by linarith) V (Function.update V ℓ g) (Function.update V ℓ' h)
    (Function.update (Function.update V ℓ g) ℓ' h)
    (iterStapledBoltzmann4D_mixedRatio_le_of_bound G hs hb aSeq β₀ (boxFull4D L_c) r V
      hne.symm g h)
    (splitWeight_mixed_le hhpos (le_add_of_nonneg_right hc0)
      (fun v _ _ hee g' h' ↦ iterStapledBoltzmann4D_mixedRatio_le_of_bound G hs hb aSeq β₀
        (boxHalf4D L_c) r v hee g' h') V hne.symm g h)

/-- **`SBR5` (`fibreMeanMatch_of_bottomWidth`).** Root 1058's `FibreMeanMatch` holds at every
    depth, every coupling and every base box with the factor `exp (4 |aSeq 0| b)` on both
    halves. -/
theorem fibreMeanMatch_of_bottomWidth (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    FibreMeanMatch G s aSeq β₀ L_c r (fun _ ↦ Real.exp (4 * (|aSeq 0| * b)))
      (fun _ ↦ Real.exp (4 * (|aSeq 0| * b))) := by
  have hE : Real.exp (2 * (|aSeq 0| * b)) =
      Real.exp (4 * (|aSeq 0| * b)) * Real.exp (-(2 * (|aSeq 0| * b))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hρ0 : 0 ≤ Real.exp (4 * (|aSeq 0| * b)) := (Real.exp_pos _).le
  have hm : ∀ x y : ℝ, Real.exp (-(2 * (|aSeq 0| * b))) ≤ y →
      x ≤ Real.exp (2 * (|aSeq 0| * b)) → x ≤ Real.exp (4 * (|aSeq 0| * b)) * y :=
    fun x y hy hx ↦ by rw [hE] at hx; nlinarith [mul_le_mul_of_nonneg_left hy hρ0]
  intro e V g
  have F0 := fibreMean_linkKerRatio_mem_sbr G hs hb aSeq β₀ (boxFull4D L_c) r V
    (embedSite0 L_c e.1, e.2) g
  have F1 := fibreMean_linkKerRatio_mem_sbr G hs hb aSeq β₀ (boxFull4D L_c) r V
    (embedSite1 L_c e.1, e.2) g
  have H0 := fibreMean_linkKerRatio_mem_sbr G hs hb aSeq β₀ (boxHalf4D L_c) r
    (halfProj0 G L_c V) e g
  have H1 := fibreMean_linkKerRatio_mem_sbr G hs hb aSeq β₀ (boxHalf4D L_c) r
    (halfProj1 G L_c V) e g
  exact ⟨⟨hm _ _ H0.1 F0.2, hm _ _ F0.1 H0.2⟩, ⟨hm _ _ H1.1 F1.2, hm _ _ F1.1 H1.2⟩⟩

/-- **`SBR5` (`fibreMeanMatchMS_of_bottomWidth`).** HYPOTHESIS (b): for `|s| ≤ b`, root 1066's
    `FibreMeanMatchMS` holds at every depth, every coupling and every base box with the
    constant `4 |aSeq 0| b` at every link. -/
theorem fibreMeanMatchMS_of_bottomWidth (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    FibreMeanMatchMS G s aSeq β₀ L_c r (fun _ ↦ 4 * (|aSeq 0| * b)) := by
  have h := fibreMeanMatchMS_of_fibreMeanMatch G hs aSeq β₀ L_c r
    (fibreMeanMatch_of_bottomWidth G hs hb aSeq β₀ L_c r)
  convert h using 1
  funext ℓ
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective ℓ
  rcases x with e | e <;> simp [Real.log_exp]

end SBRLadder

/-! ## Section 6 (`SBR6`). The slope theorem at a soft bottom rung -/

section SBRSlope

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D

/-- **`SBR6` (`abs_defectSlope_le_of_bottomWidth`).** THEOREM 8.21 AT A SOFT BOTTOM RUNG. For
    `|s| ≤ b` and a bottom width with `|Link4D (boxFull4D L_c)| · c < 1`,
    `c = ((exp (4 |aSeq 0| b) - 1) / 2) ^ 2`: FROM the oscillations `d₀`, `d₁` of the half box's
    pinned block of the plaquette sum read on the two halves of the full base box and a bound
    `m` of the mismatch of the pinned blocks, the slope of the swap defect on the side
    `2 ^ (r + 1) L_c` is at most `4 |aSeq 0| b (Σ d₀ + Σ d₁) / (1 - α) + m` in absolute value,
    with `α = |Link4D (boxFull4D L_c)| · c`. -/
theorem abs_defectSlope_le_of_bottomWidth (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (hsmall : (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) *
      ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2 < 1)
    (d₀ d₁ : Link4D (boxFull4D L_c) → ℝ)
    (hd₀ : Aperanton.Measure.OscBound (fun V : Link4D (boxFull4D L_c) → G ↦
      pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V)) d₀)
    (hd₁ : Aperanton.Measure.OscBound (fun V : Link4D (boxFull4D L_c) → G ↦
      pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V)) d₁)
    {m : ℝ}
    (hmis : |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))| ≤ m) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤
      4 * (|aSeq 0| * b) * (∑ ℓ, d₀ ℓ) /
          (1 - (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) *
            ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) +
        4 * (|aSeq 0| * b) * (∑ ℓ, d₁ ℓ) /
          (1 - (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) *
            ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) + m := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hB0 : 0 ≤ 4 * (|aSeq 0| * b) :=
    mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hb0)
  have h := abs_defectSlope_le_of_meanSquare G hs aSeq β₀ L_c r
    (fun _ _ ↦ ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (TheTwoMeanSquareHypothesesAtASoftBottomRung4D.kernelRatioCovBoundMS_of_bottomWidth
      G hs hb aSeq β₀ L_c r)
    (fun _ ↦ 1) (fun _ ↦ one_pos) hsmall
    (fun ℓ ↦ by
      simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_refl _)
    (fun _ ↦ 4 * (|aSeq 0| * b))
    (TheTwoMeanSquareHypothesesAtASoftBottomRung4D.fibreMeanMatchMS_of_bottomWidth
      G hs hb aSeq β₀ L_c r)
    (4 * (|aSeq 0| * b)) hB0 (fun _ ↦ le_of_eq (mul_one _).symm) d₀ d₁ hd₀ hd₁ hmis
  simpa only [one_mul] using h

end SBRSlope

end

end Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
