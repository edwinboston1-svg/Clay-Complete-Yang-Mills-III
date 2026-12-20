/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.VariableSharpnessOfTheStapledJet4D
import Aperanton.SU2CentredStapleCoercivity4D
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

/-!
# The radial sharpness response under the interacting Wilson measure

The local response of the normalized staple is evaluated at the random
sharpness a r, including r = 0. The cell estimate and reflection positivity
bound the cost of replacing its radial contribution by the leading
inverse-sharpness term. All volumes use the same error constant.
-/
namespace Aperanton.WilsonStapleRadialResponse4D
open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.SU2StapledNormalizer4D
open Aperanton.SU2CentredStapleCoercivity4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false
noncomputable section

def residual (t : ℝ) := 3 / 2 - t * (2 - 2 * su2CharRatio1 (2 * t))

theorem cont_residual : Continuous residual := by
  have h : Continuous su2CharRatio1 :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_su2WeylI1 x).continuousAt).div
      (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_su2WeylI0 x).continuousAt)
      (fun x ↦ (su2WeylI0_pos_and_ratio_lt_one x).1.ne')
  exact continuous_const.sub (continuous_id.mul (continuous_const.sub
    (continuous_const.mul (h.comp (continuous_const.mul continuous_id)))))

theorem residual_range {t : ℝ} (ht : 0 ≤ t) : 0 ≤ residual t ∧ residual t ≤ 3 / 2 := by
  unfold residual
  constructor
  · linarith [ratio_global (show 0 ≤ 2 * t by positivity)]
  · have hh := (su2WeylI0_pos_and_ratio_lt_one (2 * t)).2.2
    exact sub_le_self _ (mul_nonneg ht (by linarith))

theorem residual_asymptotic {a : ℝ} (ha : 1 ≤ a) :
    |a ^ 2 * residual a - 3 * a / 16| ≤ 5 / 16 := by
  have hp : 0 < a := by linarith
  have he := abs_le.mp (ratio_bound (x := 2 * a) (by linarith))
  obtain ⟨h₁,h₂⟩ := he
  field_simp at h₁ h₂
  unfold residual
  rw [abs_le]
  constructor <;> linarith

/-- Uniform through a vanishing path mean. The loss of radius costs
only a second moment, including on the region of low effective sharpness. -/
theorem residual_uniform {a r : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    |a ^ 2 * residual (a * r) - 3 * a / 16| ≤ 2 + 6 * (a * (1 - r)) ^ 2 := by
  have hp : 0 < a := by linarith
  rcases le_or_gt (1 / 2 : ℝ) r with h|h
  · have ht : 1 ≤ a * r := by nlinarith
    have h₁ := residual_asymptotic ht
    have h₂ : 0 ≤ a * (1 - r) := mul_nonneg hp.le (sub_nonneg.mpr hr')
    have hh : 1 / 4 ≤ r ^ 2 := by nlinarith
    have h₃ : 0 ≤ a * (1 - r) * r := mul_nonneg h₂ hr
    have h₄ : a * (1 - r) * r ≤ a * (1 - r) :=
      mul_le_of_le_one_right h₂ hr'
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 1 / 4)
    refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul]
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith [sq_nonneg (a * (1 - r) - 1 / 2),
      sq_nonneg (a * (1 - r))]
  · have he := residual_range (mul_nonneg hp.le hr)
    have hq : a / 2 ≤ a * (1 - r) := by nlinarith
    have hc := pow_le_pow_left₀ (by positivity) hq 2
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg a) he.1]
    · linarith [mul_le_mul_of_nonneg_left he.2 (sq_nonneg a)]

section Wilson
variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nf μ)] in
/-- The rough and smooth cells obey the same deterministic estimate. -/
theorem loss_sq_cell (hN : ∀ μ, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)
    (U : Link4D Nf → SU2Group) :
    (1 - pathRadius U ℓ) ^ 2 ≤
      1024 * ∑ p ∈ cellPlaqFinset ℓ.1, (2 - chi (plaquetteHolonomy4D U p)) ^ 2 := by
  let f := fun p ↦ 2 - chi (plaquetteHolonomy4D U p)
  let s := ∑ p ∈ cellPlaqFinset ℓ.1, (f p) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm (p) (hp : p ∈ cellPlaqFinset (Nf := Nf) ℓ.1) : f p ≤ Real.sqrt s :=
    (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun q ↦ (f q) ^ 2) (fun _ _ ↦ sq_nonneg _) hp))
  let v := longTwoStep U (dblSite4D ℓ.1) ℓ.2
  have hh := stapledPathDeficit_corner_le su2FundRep hN (U := U)
    (Real.sqrt_nonneg s) ℓ (by simpa only [Nat.cast_ofNat] using hm)
  have ht : 1 - pathRadius U ℓ ≤ 32 * Real.sqrt s := by
    linarith [radial_deficit U ℓ v]
  have he := pow_le_pow_left₀ (sub_nonneg.mpr (radius_le_one U ℓ)) ht 2
  rw [mul_pow, Real.sq_sqrt hs] at he
  exact he.trans_eq (by norm_num [s, f])

private lemma square_cost (hN : ∀ μ, Nf μ = 2 * Nc μ) (hL : ∀ μ, 2 ≤ Nc μ)
    (ℓ : Link4D Nc) {β : ℝ} (hβ : 0 < β) :
    ymExpect4D SU2Group chi β Nf (fun U ↦ (β * (1 - pathRadius U ℓ)) ^ 2) ≤ 1572864 := by
  let f := fun (p : Plaquette4D Nf) (U : Link4D Nf → SU2Group) ↦
    (β * (2 - chi (plaquetteHolonomy4D U p))) ^ 2
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hc (p) : Continuous (f p) :=
    (continuous_const.mul (continuous_const.sub
      (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)))).pow 2
  have hh (p) : ymExpect4D SU2Group chi β Nf (f p) ≤ 16 := by
    refine (su2_plaquette_moment_bound_4D (p := p) p.2.1.1 (Or.inl rfl)
      (hN _) (hL _) hβ 2).trans ?_
    norm_num
    have he : 0 < Real.exp 1 := Real.exp_pos _
    have hx : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hy : 4 / Real.exp 1 ≤ 2 := (div_le_iff₀ he).mpr (by linarith)
    nlinarith [pow_le_pow_left₀ (by positivity) hy 2]
  let S := cellPlaqFinset (Nf := Nf) ℓ.1
  have hx (U : Link4D Nf → SU2Group) : (β * (1 - pathRadius U ℓ)) ^ 2 ≤
      1024 * ∑ p ∈ S, f p U := by
    simp only [f, mul_pow, ← Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (loss_sq_cell hN ℓ U) (sq_nonneg β)
  have h₁ : Continuous (fun U : Link4D Nf → SU2Group ↦ (β * (1 - pathRadius U ℓ)) ^ 2) :=
    (continuous_const.mul (continuous_const.sub (cont_radius ℓ))).pow 2
  have h₂ : Continuous (fun U ↦ 1024 * ∑ p ∈ S, f p U) :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦ hc p)
  refine (WilsonTimeSymmetries4D.ymExpect4D_mono SU2Group hs β Nf h₁ h₂ hx).trans ?_
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul, ymExpect4D_sum hs β S f (fun p _ ↦ hc p)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p (_ : p ∈ S) ↦ hh p))
    (by norm_num : (0 : ℝ) ≤ 1024)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hb : (S.card : ℝ) ≤ 96 := by exact_mod_cast card_cellPlaqFinset_le_96 (Nf := Nf) ℓ.1
  linarith

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
/-- Subtract the angular force from the exact log derivative before
taking an expectation. This also holds at a zero of the path mean. -/
theorem kernel_response (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) (a : ℝ) :
    3 / 2 - a * (deriv (fun t ↦ Real.log (stapledLinkKer SU2Group chi t U ℓ v)) a +
      angular U ℓ v) = residual (a * pathRadius U ℓ) := by
  simp_rw [log_exact]
  have h := ((peak_deriv (a * pathRadius U ℓ)).comp a
    ((hasDerivAt_id' a).mul_const (pathRadius U ℓ))).fun_sub
      ((hasDerivAt_id' a).mul_const (angular U ℓ v))
  unfold residual
  rw [show (fun t ↦ peak (t * pathRadius U ℓ) - t * angular U ℓ v) =
    (fun t ↦ (peak ∘ (fun x ↦ x * pathRadius U ℓ)) t - t * angular U ℓ v) from rfl,
    h.deriv]
  ring

/-- The two couplings are independent. No dependence on the box side or
cut on the fine field occurs in the remainder. -/
theorem mean_residual_bound (hN : ∀ μ, Nf μ = 2 * Nc μ) (hL : ∀ μ, 2 ≤ Nc μ)
    (ℓ : Link4D Nc) {β a : ℝ} (hβ : 0 < β) (ha : 2 ≤ a) :
    ymExpect4D SU2Group chi β Nf (fun U ↦ |residual (a * pathRadius U ℓ) - 3 / (16 * a)|) ≤
      2 / a ^ 2 + 9437184 / β ^ 2 := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hp : 0 < a := by linarith
  let K := fun U : Link4D Nf → SU2Group ↦ (β * (1 - pathRadius U ℓ)) ^ 2
  have hk : Continuous K :=
    (continuous_const.mul (continuous_const.sub (cont_radius ℓ))).pow 2
  have hb (U : Link4D Nf → SU2Group) :
      |residual (a * pathRadius U ℓ) - 3 / (16 * a)| ≤ 2 / a ^ 2 + 6 / β ^ 2 * K U := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [← abs_of_pos (sq_pos_of_pos hp), ← abs_mul]
    refine le_trans (le_of_eq ?_) ((residual_uniform ha (radius_nonneg U ℓ)
      (radius_le_one U ℓ)).trans_eq ?_)
    · congr 1
      field_simp
    · unfold K
      rw [abs_of_pos (sq_pos_of_pos hp)]
      field_simp
  have hc : Continuous (fun U : Link4D Nf → SU2Group ↦
      |residual (a * pathRadius U ℓ) - 3 / (16 * a)|) :=
    ((cont_residual.comp (continuous_const.mul (cont_radius ℓ))).sub continuous_const).abs
  refine (WilsonTimeSymmetries4D.ymExpect4D_mono SU2Group hs β Nf hc
    (continuous_const.add (continuous_const.mul hk)) hb).trans ?_
  change ymExpect4D SU2Group chi β Nf (fun U ↦ 2 / a ^ 2 + 6 / β ^ 2 * K U) ≤ _
  rw [WilsonTimeSymmetries4D.ymExpect4D_add SU2Group hs β Nf (F' := fun U ↦ 6 / β ^ 2 * K U)
    continuous_const (continuous_const.mul hk), ymExpect4D_const hs β,
    WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (square_cost hN hL ℓ hβ)
    (by positivity : 0 ≤ 6 / β ^ 2)).trans_eq (by ring)

/-- Exact radial derivative at any effective sharpness. The reference
penalty stays invertible even if the random sharpness vanishes. -/
theorem radial_identity (M : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    deriv (radialHeight M t) 0 - 3 / 2 * (logDetJet2 (penalty M a)).re =
      correction M * residual t := by
  let v := fun i : Idx M ↦ phaseVariance M i.1 i.2 / 2
  have hi (i : Idx M) : HasDerivAt (fun u : ℝ ↦ peak (t * (1 - u * v i)))
      ((2 - 2 * su2CharRatio1 (2 * t)) * (t * -(v i))) 0 := by
    have h : HasDerivAt (fun u : ℝ ↦ 1 - u * v i) (-(v i)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_sub 1
    simpa only [Function.comp_def, zero_mul, sub_zero, mul_one] using
      (peak_deriv (t * (1 - 0 * v i))).comp 0 (h.const_mul t)
  have hsum : ∑ i, v i = correction M := by simp only [v, correction, Finset.sum_div]
  have hd := (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦ hi i)).deriv
  unfold radialHeight
  rw [hd, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib, hsum,
    penalty_logDet M ha, Complex.neg_re, Complex.ofReal_re]
  unfold residual
  ring

/-- The actual local Haar response against any bounded fine insertion,
including indicators. The estimate keeps the original Wilson denominator. -/
theorem wilson_radial_response (hN : ∀ μ, Nf μ = 2 * Nc μ) (hL : ∀ μ, 2 ≤ Nc μ)
    (M : ℕ) (ℓ : Link4D Nc) {β a : ℝ} (hβ : 0 < β) (ha : 2 ≤ a)
    (W : (Link4D Nf → SU2Group) → ℝ) (hW : ∀ U, |W U| ≤ 1) :
    |ymExpect4D SU2Group chi β Nf (fun U ↦ W U *
      (deriv (radialHeight M (a * pathRadius U ℓ)) 0 -
        3 / 2 * (logDetJet2 (penalty M a)).re - 3 / (16 * a) * correction M))| ≤
      correction M * (2 / a ^ 2 + 9437184 / β ^ 2) := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hp : 0 < a := by linarith
  have hc : Continuous (fun U : Link4D Nf → SU2Group ↦ correction M *
      |residual (a * pathRadius U ℓ) - 3 / (16 * a)|) :=
    continuous_const.mul
      ((cont_residual.comp (continuous_const.mul (cont_radius ℓ))).sub continuous_const).abs
  refine (abs_ymExpect4D_le hs β _ hc ?_).trans ?_
  · intro U
    rw [radial_identity M hp, abs_mul, mul_comm (3 / (16 * a)), ← mul_sub, abs_mul,
      abs_of_nonneg (correction_nonneg M)]
    exact mul_le_of_le_one_left (mul_nonneg (correction_nonneg M) (abs_nonneg _)) (hW U)
  · rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_residual_bound hN hL ℓ hβ ha) (correction_nonneg M)

end Wilson
end
end Aperanton.WilsonStapleRadialResponse4D
