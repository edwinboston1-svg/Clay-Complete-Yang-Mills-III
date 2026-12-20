/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AngularCompensationInTheWilsonBlock4D
import Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D
import Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

/-!
# The connected angular response of the normalized Wilson block

Differentiate the exact log moment twice along a signed change of
sharpness. The Riccati equation of the SU(2) class integrals makes
the second derivative a sum of local terms even at zero radius.
-/
namespace Aperanton.WilsonAngularVariance4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.SU2StapledNormalizer4D
open Aperanton.SU2CentredStapleCoercivity4D Aperanton.WilsonStapleRadialResponse4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.AngularCompensationInTheWilsonBlock4D
open Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
  (expMean_add expMean_abs_le)

set_option autoImplicit false
noncomputable section

def susceptibility (x : ℝ) :=
  (su2WeylI2 x * su2WeylI0 x - su2WeylI1 x ^ 2) / su2WeylI0 x ^ 2

private lemma ratio_deriv (x : ℝ) :
    HasDerivAt su2CharRatio1 (susceptibility x) x := by
  refine ((hasDerivAt_su2WeylI1 x).div (hasDerivAt_su2WeylI0 x)
    (su2WeylI0_pos_and_ratio_lt_one x).1.ne').congr_deriv ?_
  unfold susceptibility
  ring

/-- No division by the path radius is needed. -/
theorem susceptibility_identity (t : ℝ) :
    (2 * t) ^ 2 * susceptibility (2 * t) =
      9 / 4 - residual t ^ 2 - 4 * t * residual t := by
  have h := (su2Weyl_three_I1_eq_beta_sin4 (2 * t)).2
  have hp := (su2WeylI0_pos_and_ratio_lt_one (2 * t)).1
  unfold susceptibility WilsonStapleRadialResponse4D.residual su2CharRatio1
  field_simp
  linear_combination 32 * t * su2WeylI0 (2 * t) * h

theorem susceptibility_bound {t : ℝ} (ht : 0 ≤ t) :
    (2 * t) ^ 2 * susceptibility (2 * t) ≤ 9 / 4 := by
  rw [susceptibility_identity]
  exact (sub_le_self _ (mul_nonneg (by positivity) (residual_range ht).1)).trans
    (sub_le_self _ (sq_nonneg _))

section Profile
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  (U : Link4D Nf → SU2Group) (a : ℝ) (q : Link4D Nc → ℝ)

private lemma hEnergy : Continuous (energy U q) := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  unfold energy angular stapledPathDeficit
  exact continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul ((continuous_const.sub
    (continuous_const.mul (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
      hs.comp (continuous_const.mul (continuous_apply ℓ))))).sub continuous_const)

private lemma hLog : Continuous (logDensity (Nc := Nc) U a) := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  apply Continuous.log _ (fun V ↦ (stapledBlockKer_pos SU2Group hs a U V).ne')
  unfold stapledBlockKer
  refine continuous_finsetProd _ fun ℓ _ ↦ (Continuous.div_const (Continuous.rexp ?_) _)
  simp_rw [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul (continuous_apply ℓ)))

def tilt (t : ℝ) (V : Link4D Nc → SU2Group) := logDensity U a V + t * energy U q V

private def m (a q r t : ℝ) :=
  (2 - 2 * su2CharRatio1 (2 * ((a - t * q) * r))) * (q * r)

private lemma dcost (a q r t : ℝ) :
    HasDerivAt (fun u ↦ peak (a * r) - peak ((a - u * q) * r)) (m a q r t) t := by
  have h := ((peak_deriv ((a - t * q) * r)).comp t
    ((((hasDerivAt_id' t).mul_const q).const_sub a).mul_const r)).const_sub (peak (a * r))
  refine h.congr_deriv ?_
  unfold m
  ring

private lemma dm (a q r t : ℝ) :
    HasDerivAt (m a q r)
      ((2 * q * r) ^ 2 * susceptibility (2 * ((a - t * q) * r))) t := by
  have h := (ratio_deriv (2 * ((a - t * q) * r))).comp t
    (((((hasDerivAt_id' t).mul_const q).const_sub a).mul_const r).const_mul 2)
  refine (((h.const_mul 2).const_sub 2).mul_const (q * r)).congr_deriv ?_
  ring

private lemma mean_formula (t : ℝ) :
    expMean SU2Group (tilt U a q t) (energy U q) =
      ∑ ℓ, m a (q ℓ) (pathRadius U ℓ) t := by
  have h := hasDerivAt_log_expZ_tilt SU2Group (hLog U a) (hEnergy U q) t
  simp_rw [angular_log_mgf] at h
  exact h.unique (HasDerivAt.fun_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
    dcost a (q ℓ) (pathRadius U ℓ) t)

/-- The exact variance along the entire interpolation, for arbitrary
signed changes on the bonds. -/
theorem angular_variance_law (t : ℝ) :
    expVar SU2Group (tilt U a q t) (energy U q) =
      ∑ ℓ, (2 * q ℓ * pathRadius U ℓ) ^ 2 *
        susceptibility (2 * ((a - t * q ℓ) * pathRadius U ℓ)) := by
  have h : HasDerivAt (fun x ↦ expMean SU2Group (tilt U a q x) (energy U q))
      (expVar SU2Group (tilt U a q t) (energy U q)) t :=
    hasDerivAt_expMean_tilt SU2Group (hLog U a) (hEnergy U q) (hEnergy U q) t
  simp_rw [mean_formula] at h
  exact h.unique (HasDerivAt.fun_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
    dm a (q ℓ) (pathRadius U ℓ) t)

/-- Only the sum of the squared changes enters. The lower bound b
is on the interpolated sharpness, independently of path coherence. -/
theorem variance_bound (t : ℝ) {b : ℝ} (hb : 0 < b) (hl : ∀ ℓ, b ≤ a - t * q ℓ) :
    expVar SU2Group (tilt U a q t) (energy U q) ≤ 9 / (4 * b ^ 2) * ∑ ℓ, q ℓ ^ 2 := by
  rw [angular_variance_law, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  let r := pathRadius U ℓ
  let c := a - t * q ℓ
  have hc : b ≤ c := hl ℓ
  have hp := hb.trans_le hc
  have hr : 0 ≤ r := radius_nonneg U ℓ
  have hh := susceptibility_bound (mul_nonneg hp.le hr)
  have hpos : 0 ≤ susceptibility (2 * (c * r)) := div_nonneg
    (su2Weyl_variance_pos _).le (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hc 2)
    (mul_nonneg (sq_nonneg _) hpos)).trans ?_
  calc
    _ = q ℓ ^ 2 * ((2 * (c * r)) ^ 2 * susceptibility (2 * (c * r))) := by
      unfold r c
      ring
    _ ≤ q ℓ ^ 2 * (9 / 4) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by field_simp

end Profile

section Insertion
variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S F R : (Link4D Nc → SU2Group) → ℝ}

private lemma mean_scale (S F : (Link4D Nc → SU2Group) → ℝ) (k : ℝ) :
    expMean SU2Group S (fun V ↦ k * F V) = k * expMean SU2Group S F := by
  unfold expMean
  simp_rw [mul_left_comm (Real.exp _) k]
  rw [integral_const_mul, mul_div_assoc]

private lemma mean_product_le (hS : Continuous S) (hR : Continuous R)
    (hn : ∀ V, 0 ≤ R V) {D : ℝ} (hD : ∀ V, |F V| ≤ D) :
    |expMean SU2Group S (fun V ↦ F V * R V)| ≤ D * expMean SU2Group S R := by
  unfold expMean
  rw [abs_div, abs_of_pos (expZ_pos SU2Group hS), ← mul_div_assoc, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le
    ((integrable_continuous_linkHaar4D SU2Group
      ((Real.continuous_exp.comp hS).mul hR)).const_mul D) ?_) (expZ_pos SU2Group hS).le
  refine Filter.Eventually.of_forall fun V ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hn V)]
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD V) (hn V)) (Real.exp_pos _).le

private lemma cum_bound (hS : Continuous S) (hF : Continuous F) (hR : Continuous R)
    {D : ℝ} (hD : ∀ V, |F V| ≤ D) :
    |expCum3 SU2Group S F R R| ≤ 2 * D * expVar SU2Group S R := by
  let c := expMean SU2Group S R
  let T := fun V ↦ (R V - c) ^ 2
  have ht : Continuous T := (hR.sub continuous_const).pow 2
  have he : expMean SU2Group S T = expVar SU2Group S R := by
    simpa [c] using expMean_sub_sq SU2Group hS hR c
  have hd : expCum3 SU2Group S F R R =
      expMean SU2Group S (fun V ↦ F V * T V) - expMean SU2Group S F * expVar SU2Group S R := by
    have h : (fun V ↦ F V * T V) = fun V ↦ F V * R V * R V +
        ((-2 * c) * (F V * R V) + c ^ 2 * F V) := by
      funext V
      unfold T
      ring
    rw [h, expMean_add SU2Group hS (F₁ := fun V ↦ F V * R V * R V)
      (F₂ := fun V ↦ (-2 * c) * (F V * R V) + c ^ 2 * F V) ((hF.mul hR).mul hR)
      ((continuous_const.mul (hF.mul hR)).add (continuous_const.mul hF)),
      expMean_add SU2Group hS (F₁ := fun V ↦ (-2 * c) * (F V * R V))
        (F₂ := fun V ↦ c ^ 2 * F V) (continuous_const.mul (hF.mul hR))
        (continuous_const.mul hF), mean_scale S (fun V ↦ F V * R V), mean_scale S F]
    unfold expCum3 expVar expCov c
    ring
  have hb := mean_product_le hS ht (fun V ↦ sq_nonneg _) hD
  rw [he] at hb
  rw [hd]
  refine (abs_sub _ _).trans ?_
  have hv := expVar_nonneg SU2Group hS hR
  rw [abs_mul, abs_of_nonneg hv]
  linarith [mul_le_mul_of_nonneg_right (expMean_abs_le SU2Group hS hF hD) hv]

private lemma taylor {f g k : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (h' : ∀ t, HasDerivAt g (k t) t) {B : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |k t| ≤ 2 * B) :
    |f 1 - f 0 - g 0| ≤ B := by
  have ht := le_add_of_deriv_le_affine (v := B) (a := g 0) h fun t ht ↦ by
    linarith [sub_le_mul_of_deriv_le h' (fun x hx ↦ (abs_le.mp (hb x hx)).2) ht]
  have hn := le_add_of_deriv_le_affine (v := B) (a := -g 0)
    (f := fun x ↦ -f x) (f' := fun x ↦ -g x) (fun x ↦ (h x).neg) fun t htx ↦ by
      have hu := sub_le_mul_of_deriv_le (v := 2 * B) (f := fun x ↦ -g x)
        (f' := fun x ↦ -k x) (fun x ↦ (h' x).neg)
        (fun x hx ↦ by linarith [(abs_le.mp (hb x hx)).1]) htx
      linarith
  rw [abs_le]
  constructor <;> linarith

end Insertion

/-- A finite change of sharpness on any subset of bonds. The signed
first correction is the connected correlation in the original block.
The quadratic error is independent of the number of unchanged bonds. -/
theorem insertion_expansion {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (U : Link4D Nf → SU2Group) (a : ℝ) (q : Link4D Nc → ℝ)
    {b D : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ ℓ, b ≤ a - q ℓ)
    {F : (Link4D Nc → SU2Group) → ℝ} (hF : Continuous F) (hD : ∀ V, |F V| ≤ D) :
    |(∫ V, density U a q 1 V * F V ∂(linkHaar4D SU2Group Nc)) -
      (∫ V, stapledBlockKer SU2Group chi a U V * F V ∂(linkHaar4D SU2Group Nc)) -
      expCov SU2Group (logDensity U a) F (energy U q)| ≤
        D * (9 / (4 * b ^ 2) * ∑ ℓ, q ℓ ^ 2) := by
  have hd : 0 ≤ D := (abs_nonneg _).trans (hD (fun _ ↦ 1))
  have hh := hLog (Nc := Nc) U a
  have he := hEnergy U q
  have hl (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : Link4D Nc) :
      b ≤ a - t * q ℓ := by
    nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left (hq ℓ) ht.1]
  have hc (t : ℝ) : Continuous (tilt U a q t) := hh.add (continuous_const.mul he)
  have h := taylor
    (fun t ↦ hasDerivAt_expMean_tilt SU2Group hh he hF t)
    (fun t ↦ hasDerivAt_expCov_tilt hh he hF he t)
    (B := D * (9 / (4 * b ^ 2) * ∑ ℓ, q ℓ ^ 2)) fun t ht ↦ by
      refine (cum_bound (hc t) hF he hD).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (variance_bound U a q t hb (hl t ht)) (by positivity)
  rw [mean_eq, mean_eq] at h
  simpa only [density, zero_mul, sub_zero, zero_add, add_zero, stapledBlockKer] using h

end
end Aperanton.WilsonAngularVariance4D
