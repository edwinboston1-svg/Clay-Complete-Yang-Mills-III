/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D

/-!
# A paired lower price at the first joint variance loss

For one configuration and each signed tuple ray separately, the closest violation on
a ray admits a lower bound for the product of the two conditional densities there.
It uses the logarithmic moments with their original torus denominator. Each factor
has ordinary expectation one under the box separation and locality conditions.

The strip attachment theorem works on the periodic four-torus.
The finite conjugation identity keeps the whole original quadratic form.
An exterior test has an exact signed covariance remainder under the same tilt.
The first loss result is pointwise. It gives no frequency bound for the loss and
does not discharge the joint excess variance or the oscillation hypothesis.
-/

open Filter Set Topology MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

namespace Aperanton.OppositeTiltsAtTheFirstLossOfTheJointWilsonVariance4D

noncomputable section

private theorem first_price {f d v : ℝ → ℝ}
    (h₁ : ∀ t, HasDerivAt f (d t) t) (h₂ : ∀ t, HasDerivAt d (-v t) t)
    (hc : Continuous v) (hz : f 0 = 0) {C : ℝ}
    (hbad : ∃ x : ℝ, |x| ≤ 1 ∧ v x ≤ -C) :
    ∃ t : ℝ, |t| ≤ 1 ∧ v t ≤ -C ∧ (∀ u, |u| < |t| → -C < v u) ∧
      -C * t ^ 2 ≤ -f t + -f (-t) := by
  obtain ⟨x, hx, hv⟩ := hbad
  have hs : IsCompact (Icc (-1 : ℝ) 1 ∩ {u | v u ≤ -C}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := hs.exists_isMinOn ⟨x, abs_le.mp hx, hv⟩
    (continuous_abs.continuousOn)
  have hsmall : ∀ u : ℝ, |u| < |t| → -C < v u := by
    intro u hu
    by_contra! hn
    exact hu.not_ge (isMinOn_iff.mp hmin u ⟨abs_le.mp (hu.le.trans (abs_le.mpr ht)), hn⟩)
  refine ⟨t, abs_le.mpr ht, ht', hsmall, ?_⟩
  by_cases h : t = 0
  · simp [h, hz]
  have pos := abs_pos.mpr h
  have hi : Ioo (-|t|) |t| ⊆ {u | -C ≤ v u} :=
    fun u hu ↦ (hsmall u (abs_lt.mpr hu)).le
  have hcl := closure_minimal hi (isClosed_le continuous_const hc)
  rw [closure_Ioo (by linarith : -|t| ≠ |t|)] at hcl
  have hbound : ∀ w : ℝ, |w| ≤ |t| → f w ≤ f 0 + d 0 * w + C * w ^ 2 / 2 := by
    intro w hw
    refine le_taylor_two_of_deriv2_le h₁ h₂ w ?_
    intro u hu
    have hmem : u ∈ Icc (-|t|) |t| := by
      rcases le_total 0 w with h0 | h0
      · rw [uIcc_of_le h0] at hu
        exact ⟨(neg_nonpos.mpr pos.le).trans hu.1, hu.2.trans (abs_le.mp hw).2⟩
      · rw [uIcc_of_ge h0] at hu
        exact ⟨(abs_le.mp hw).1.trans hu.1, hu.2.trans pos.le⟩
    have hvu : -C ≤ v u := hcl hmem
    linarith
  linarith [hbound t le_rfl, hbound (-t) (abs_neg t).le]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {J : Type*} [Fintype J]

/-- Likelihood of the simultaneous conditional fillings at the ray parameter `r`,
divided by the partition ratio of the *whole* signed tuple. -/
def rayPrice (s : G → ℝ) (β : ℝ) (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)]
    (H : J → (Link4D N → G) → ℝ) (a : J → ℝ) (r : ℝ) (W : Link4D N → G) : ℝ :=
  Real.exp ((∑ i, condLogMoment G s β (P i) (H i) (r * a i) W) -
    boxLogMoment G s β (sourceSum H a) r)

/-- Ordinary calibration for every positive or negative ray parameter. -/
theorem rayPrice_mean_one {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (a : J → ℝ) (r : ℝ) :
    ymExpect4D G s β N (rayPrice s β P H a r) = 1 := by
  have he : boxLogMoment G s β (sourceSum H fun i ↦ r * a i) 1 =
      boxLogMoment G s β (sourceSum H a) r := by
    simp only [boxLogMoment, sourceSum, one_mul, Finset.mul_sum, mul_assoc]
  have heq := ymExpect4D_exp_sum_condLogMoment_sub hs β P Q hPQ hdisj hH hloc
    (fun i ↦ r * a i)
  rw [he] at heq
  exact heq

/-- At the first joint loss in absolute parameter, the paired likelihood retains
a positive floor. The loss can occur at zero. No earlier good interval is assumed. -/
theorem paired_price_at_first_loss {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] {H : J → (Link4D N → G) → ℝ}
    (hH : ∀ i, Continuous (H i)) (a : J → ℝ) (W : Link4D N → G) {C : ℝ}
    (hbad : ∃ r : ℝ, |r| ≤ 1 ∧ jointExcessVar G s β P H a r W ≤ -C) :
    ∃ t : ℝ, |t| ≤ 1 ∧ jointExcessVar G s β P H a t W ≤ -C ∧
      (∀ u : ℝ, |u| < |t| → -C < jointExcessVar G s β P H a u W) ∧
      Real.exp (-C * t ^ 2) ≤ rayPrice s β P H a t W * rayPrice s β P H a (-t) W := by
  have h1 := fun i ↦ isProbabilityMeasure_condLaw hs β (P i) W
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hS : Continuous (sourceSum H a) := continuous_sourceSum hH a
  have hX : ∀ i, Continuous fun u : Subtype (P i) → G ↦ H i (patchLinks (P i) u W) := fun i ↦
    (hH i).comp (continuous_patchLinks_left (P i) W)
  have hK1 : ∀ i r, HasDerivAt
      (fun r ↦ cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W) (r * a i))
      (deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W)) (r * a i) *
        a i) r := fun i r ↦
    HasDerivAt.comp (h₂ := cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
      (h := fun r ↦ r * a i) r (hasDerivAt_cgf (hX i) (r * a i)) (hasDerivAt_mul_const (a i))
  have hK2 : ∀ i r, HasDerivAt
      (fun r ↦ deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
        (r * a i))
      (iteratedDeriv 2 (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
        (r * a i) * a i) r := fun i r ↦
    HasDerivAt.comp
      (h₂ := deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W)))
      (h := fun r ↦ r * a i) r (hasDerivAt_deriv_cgf (hX i) (r * a i))
      (hasDerivAt_mul_const (a i))
  have hd1 : ∀ r, HasDerivAt (fun r ↦ cgf (sourceSum H a) (wilsonLaw G s β N) r -
      ∑ i, cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W) (r * a i))
      (deriv (cgf (sourceSum H a) (wilsonLaw G s β N)) r -
        ∑ i, deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
          (r * a i) * a i) r := fun r ↦
    (hasDerivAt_cgf hS r).sub (HasDerivAt.fun_sum fun i _ ↦ hK1 i r)
  have hd2 : ∀ r, HasDerivAt (fun r ↦ deriv (cgf (sourceSum H a) (wilsonLaw G s β N)) r -
      ∑ i, deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
        (r * a i) * a i) (-jointExcessVar G s β P H a r W) r := by
    intro r
    refine ((hasDerivAt_deriv_cgf hS r).sub (HasDerivAt.fun_sum fun i _ ↦
      (hK2 i r).mul_const (a i))).congr_deriv ?_
    rw [jointExcessVar, torusTiltVar_eq_iteratedDeriv hs β hS, neg_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condTiltVar_eq_iteratedDeriv hs β (P i) (hH i)]
    ring
  have heV := fun i ↦ condTiltVar_eq_iteratedDeriv hs β (P i) (hH i)
  have hc : Continuous (fun r ↦ jointExcessVar G s β P H a r W) := by
    simp only [jointExcessVar, heV,
      torusTiltVar_eq_iteratedDeriv hs β hS]
    exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_iteratedDeriv_two_cgf (μ := condLaw G s β (P i) W) (hX i)).comp
        (continuous_id.mul continuous_const))).sub
      (continuous_iteratedDeriv_two_cgf hS)
  obtain ⟨t, ht, hvt, hsmall, hlog⟩ := first_price hd1 hd2 hc
    (by simp only [zero_mul, cgf_zero, Finset.sum_const_zero, sub_zero]) hbad
  refine ⟨t, ht, hvt, hsmall, ?_⟩
  simp only [rayPrice, ← Real.exp_add, Real.exp_le_exp, condLogMoment_eq_cgf,
    boxLogMoment_eq_cgf]
  simp only [neg_sub] at hlog
  exact hlog

open Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D

/-- Exact cost of testing the signed source against an exterior function.
The final covariance retains the entire error in predicting the conditional
score. Taking a finite linear combination as the test includes all cross terms. -/
theorem exterior_score_remainder {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (a : J → ℝ) (r : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hext : ∀ i, ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → F U = F V) :
    let K := torusTiltCov s β (sourceSum H a) r
    let M := sourceSum (fun i ↦ condTiltMean G s β (P i) (H i) (r * a i) (H i)) a
    (-torusTiltMean G s β (sourceSum H a) r (jointExcessVar G s β P H a r)) =
      2 * K F (sourceSum H a) - K F F + K (fun U ↦ M U - F U) (fun U ↦ M U - F U) := by
  classical
  have hS : Continuous (sourceSum H a) := continuous_sourceSum hH a
  let A : ((Link4D N → G) → ℝ) → ℝ := torusTiltMean G s β (sourceSum H a) r
  let M : J → (Link4D N → G) → ℝ := fun i ↦ condTiltMean G s β (P i) (H i) (r * a i) (H i)
  have hM : ∀ i, Continuous (M i) := fun i ↦
    continuous_condTiltMean hs β (P i) (hH i) (hH i) (r * a i)
  have hpull : ∀ (i : J) {T Φ : (Link4D N → G) → ℝ}, Continuous T → Continuous Φ →
      (∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → T U = T V) →
      A (fun U ↦ T U * condTiltMean G s β (P i) (H i) (r * a i) Φ U) =
        A (fun U ↦ T U * Φ U) := by
    intro i T Φ hT hΦ hT_ext
    refine torusTiltMean_mul_condTiltMean hs β (P i)
      (S' := fun U ↦ r * ∑ j ∈ Finset.univ.erase i, a j * H j U)
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hH j)))
      (hH i) hT hΦ (fun U ↦ ?_) (fun U V hUV ↦ ?_) hT_ext
    · rw [sourceSum, ← Finset.sum_erase_add Finset.univ (fun j ↦ a j * H j U)
        (Finset.mem_univ i)]
      ring
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hloc j U V fun e he ↦ hUV e (hdisj i j (Finset.ne_of_mem_erase hj).symm e he)]
  let R := sourceSum M a
  have hR : Continuous R := continuous_sourceSum hM a
  have htest : ∀ T : (Link4D N → G) → ℝ, Continuous T →
      (∀ i, ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → T U = T V) →
      A (fun U ↦ T U * R U) = A (fun U ↦ T U * sourceSum H a U) := by
    intro T hT hE
    have he : ∀ L : J → (Link4D N → G) → ℝ, (∀ i, Continuous (L i)) →
        A (fun U ↦ T U * sourceSum L a U) =
          ∑ i, a i * A (fun U ↦ T U * L i U) := by
      intro L hL
      have hf : (fun U ↦ T U * sourceSum L a U) =
          fun U ↦ ∑ i, a i * (T U * L i U) := funext fun U ↦ by
        rw [sourceSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hf]
      exact (torusTiltMean_sum hs β hS r Finset.univ (fun i U ↦ a i * (T U * L i U))
        (fun i _ ↦ continuous_const.mul (hT.mul (hL i)))).trans
          (Finset.sum_congr rfl fun i _ ↦
            torusTiltMean_const_mul s β (sourceSum H a) r (a i) (fun U ↦ T U * L i U))
    exact (he M hM).trans ((Finset.sum_congr rfl fun i _ ↦
      congrArg (fun x ↦ a i * x) (hpull i hT (hH i) (hE i))).trans (he H hH).symm)
  have hmean : A R = A (sourceSum H a) := by
    simpa only [one_mul] using htest (fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have hc := htest F hF hext
  have hrev : A (fun U ↦ R U * F U) = A (fun U ↦ F U * R U) :=
    congrArg A (funext fun U ↦ mul_comm (R U) (F U))
  have herr : A (fun U ↦ (R U - F U) * (R U - F U)) =
      (A (fun U ↦ R U * R U) - A (fun U ↦ R U * F U)) -
      (A (fun U ↦ F U * R U) - A (fun U ↦ F U * F U)) := by
    have he : (fun U ↦ (R U - F U) * (R U - F U)) =
        fun U ↦ (R U * R U - R U * F U) - (F U * R U - F U * F U) :=
      funext fun U ↦ by ring
    rw [he]
    exact (torusTiltMean_sub hs β hS r ((hR.mul hR).sub (hR.mul hF))
      ((hF.mul hR).sub (hF.mul hF))).trans (congrArg₂ (· - ·)
        (torusTiltMean_sub hs β hS r (hR.mul hR) (hR.mul hF))
        (torusTiltMean_sub hs β hS r (hF.mul hR) (hF.mul hF)))
  have hsub : A (fun U ↦ R U - F U) = A R - A F := torusTiltMean_sub hs β hS r hR hF
  rw [torusTiltMean_jointExcessVar hs β P Q hPQ hdisj hH hloc a r, neg_neg]
  change A (fun U ↦ R U * R U) - A R * A R =
    2 * (A (fun U ↦ F U * sourceSum H a U) - A F * A (sourceSum H a)) -
      (A (fun U ↦ F U * F U) - A F * A F) +
      (A (fun U ↦ (R U - F U) * (R U - F U)) -
        A (fun U ↦ R U - F U) * A (fun U ↦ R U - F U))
  rw [herr, hsub, hrev, hc, hmean]
  ring

section Weights

variable {I : Type*} [Fintype I]

/-- The extra symmetric multiplier. Its diagonal is zero, without dropping
the diagonal or any same-depth entry of the unweighted quadratic form. -/
def extra (v w : ℝ) : ℝ := (v - w) ^ 2 / (2 * v * w)

theorem extra_self (v : ℝ) : extra v v = 0 := by simp [extra]

/-- For A the matrix of block pairings at the weighted one-form, the entire
unweighted energy stays on the right, including the mixed end Hessians. -/
theorem conjugated_form (A : I → I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hA : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, w i / w j * A i j) = (∑ i, ∑ j, A i j) +
      ∑ i, ∑ j, extra (w i) (w j) * A i j := by
  have rev : (∑ i, ∑ j, w j / w i * A i j) = ∑ i, ∑ j, w i / w j * A i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (fun a ↦ w i / w j * a) (hA j i)
  have h : (∑ i, ∑ j, w i / w j * A i j) + (∑ i, ∑ j, w j / w i * A i j) =
      (∑ i, ∑ j, A i j) + (∑ i, ∑ j, A i j) +
      ((∑ i, ∑ j, extra (w i) (w j) * A i j) +
        ∑ i, ∑ j, extra (w i) (w j) * A i j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi := (hw i).ne'
    have hj := (hw j).ne'
    unfold extra
    field_simp
    ring
  rw [rev] at h
  linarith

/-- The row cost only needs the extra block pairings between distinct weights.
Here x is the squared norm in a component. No sign is imposed on A entrywise. -/
theorem conjugated_dissipation (A : I → I → ℝ) (w x : I → ℝ) (B : I → I → ℝ)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hpos : ∀ i j, 0 ≤ B i j) (c : ℝ) (hrow : ∀ i, ∑ j, B i j ≤ c)
    (hcost : ∀ i j, w i ≠ w j →
      -(extra (w i) (w j) * A i j) ≤ (B i j * x i + B i j * x j) / 2) :
    -(∑ i, ∑ j, w i / w j * A i j) ≤ -(∑ i, ∑ j, A i j) + c * ∑ i, x i := by
  have row : (∑ i, ∑ j, B i j * x i) ≤ c * ∑ i, x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (hx i)
  have col : (∑ i, ∑ j, B i j * x j) = ∑ i, ∑ j, B i j * x i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (fun a ↦ a * x i) (hB j i)
  have tot : (∑ i, ∑ j, -(extra (w i) (w j) * A i j)) ≤
      ∑ i, ∑ j, (B i j * x i + B i j * x j) / 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : w i = w j
    · rw [h, extra_self, zero_mul, neg_zero]
      exact div_nonneg (add_nonneg (mul_nonneg (hpos i j) (hx i))
        (mul_nonneg (hpos i j) (hx j))) (by norm_num)
    exact hcost i j h
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at tot
  rw [conjugated_form A w hw hA]
  linarith

end Weights

section Strip

variable {M : ℕ}

private def corner (x y : Site4D (cube4 M)) : Prop :=
  ∀ ρ, y ρ = x ρ ∨ y ρ = x ρ + 1

private theorem corner_step (x : Site4D (cube4 M)) (j : Fin 4) :
    corner x (shiftSite4D x j) := by
  intro ρ
  by_cases e : ρ = j
  · subst ρ
    right
    simp only [shiftSite4D, Function.update_self]
  · left
    exact Function.update_of_ne e _ _

private theorem corner_pair (x : Site4D (cube4 M)) (j k : Fin 4) (h : j ≠ k) :
    corner x (shiftSite4D (shiftSite4D x j) k) := by
  intro ρ
  by_cases e : ρ = k
  · subst ρ
    right
    simp only [shiftSite4D, Function.update_self, Function.update_of_ne h.symm]
  · rw [show shiftSite4D (shiftSite4D x j) k ρ = shiftSite4D x j ρ from
      Function.update_of_ne e _ _]
    exact corner_step x j ρ

private theorem corners_of_read (p : Plaquette4D (cube4 M)) {e : Link4D (cube4 M)}
    (he : plaqReads (fun d ↦ d = e) p) :
    corner p.1 e.1 ∧ corner p.1 (shiftSite4D e.1 e.2) := by
  have h : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have h0 : corner p.1 p.1 := fun _ ↦ Or.inl rfl
  unfold plaqReads at he
  rcases he with h' | h' | h' | h' <;> subst e
  · exact ⟨h0, corner_step _ _⟩
  · exact ⟨corner_step _ _, corner_pair _ _ _ h⟩
  · exact ⟨corner_step _ _, corner_pair _ _ _ h.symm⟩
  · exact ⟨h0, corner_step _ _⟩

variable [NeZero M]

private theorem corner_dist {x y z : Site4D (cube4 M)} (hy : corner x y) (hz : corner x z) :
    torusInfDist M y z ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun ρ _ ↦ ?_
  have h : torusCoordDist (cube4 M ρ) (x ρ) (x ρ + 1) ≤ 1 := by
    have h' : torusCoordDist M (x ρ) (shiftSite4D x ρ ρ) ≤ 1 :=
      (Finset.le_sup (f := fun j : Fin 4 ↦ torusCoordDist M (x j) (shiftSite4D x ρ j))
        (Finset.mem_univ ρ)).trans (torusInfDist_shiftSite4D_le_one x ρ)
    simp only [shiftSite4D, Function.update_self] at h'
    exact h'
  rcases hy ρ with hy' | hy' <;> rcases hz ρ with hz' | hz' <;> rw [hy', hz']
  · exact (torusCoordDist_self M (x ρ)).le.trans (Nat.zero_le _)
  · exact h
  · exact (torusCoordDist_symm M _ (x ρ)).le.trans h
  · exact (torusCoordDist_self M _).le.trans (Nat.zero_le _)

variable {Z : Finset (Site4D (cube4 M))}

/-- Minimum over all origins of the absolute difference from the central radius. -/
def depth (hZ : Z.Nonempty) (a : ℕ) (x : Site4D (cube4 M)) : ℕ :=
  Z.inf' hZ (fun z ↦ Nat.dist (torusInfDist M z x) a)

private theorem depth_le (hZ : Z.Nonempty) (a : ℕ) {x y : Site4D (cube4 M)}
    (hxy : torusInfDist M x y ≤ 1) : depth hZ a x ≤ depth hZ a y + 1 := by
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' hZ (fun z ↦ Nat.dist (torusInfDist M z y) a)
  unfold depth
  rw [he]
  refine (Finset.inf'_le (fun z ↦ Nat.dist (torusInfDist M z x) a) hz).trans ?_
  have h₁ := torusInfDist_triangle z x y
  have h₂ := torusInfDist_triangle z y x
  rw [torusInfDist_symm M y x] at h₂
  simp only [Nat.dist]
  omega

/-- Least depth of either endpoint of a link. -/
def low (hZ : Z.Nonempty) (a : ℕ) (e : Link4D (cube4 M)) : ℕ :=
  min (depth hZ a e.1) (depth hZ a (shiftSite4D e.1 e.2))

/-- Greatest depth of either endpoint of a link. -/
def high (hZ : Z.Nonempty) (a : ℕ) (e : Link4D (cube4 M)) : ℕ :=
  max (depth hZ a e.1) (depth hZ a (shiftSite4D e.1 e.2))

/-- The links occur in one plaquette in the original four-torus model. -/
def shareFace (e f : Link4D (cube4 M)) : Prop :=
  ∃ p : Plaquette4D (cube4 M), plaqReads (fun d ↦ d = e) p ∧ plaqReads (fun d ↦ d = f) p

/-- A face changes depth by at most one, including across a periodic seam. -/
theorem shared_span (hZ : Z.Nonempty) (a : ℕ) {e f : Link4D (cube4 M)}
    (h : shareFace e f) : high hZ a e ≤ low hZ a f + 1 := by
  obtain ⟨p, he, hf⟩ := h
  obtain ⟨he₀, he₁⟩ := corners_of_read p he
  obtain ⟨hf₀, hf₁⟩ := corners_of_read p hf
  have h₀₀ := depth_le hZ a (corner_dist he₀ hf₀)
  have h₀₁ := depth_le hZ a (corner_dist he₀ hf₁)
  have h₁₀ := depth_le hZ a (corner_dist he₁ hf₀)
  have h₁₁ := depth_le hZ a (corner_dist he₁ hf₁)
  unfold high low
  omega

/-- An overgraph of the integrated links. Whole near and far regions may
each have arbitrary internal interactions. Only a face can cross regions. -/
def omittedStep (hZ : Z.Nonempty) (a i j : ℕ) (e f : Link4D (cube4 M)) : Prop :=
  (low hZ a e < i ∨ j < high hZ a e) ∧ (low hZ a f < i ∨ j < high hZ a f) ∧
    (shareFace e f ∨ (low hZ a e < i ∧ low hZ a f < i) ∨
      (i ≤ low hZ a e ∧ i ≤ low hZ a f))

omit [NeZero M] in
private theorem rev_share {e f : Link4D (cube4 M)} (h : shareFace e f) : shareFace f e := by
  obtain ⟨p, he, hf⟩ := h
  exact ⟨p, hf, he⟩

/-- The two attachments of any omitted path to the closed strip are
tangents at equal depth, even if the component connects many origins. -/
theorem same_depth_at_attachments (hZ : Z.Nonempty) (a i j : ℕ) (hij : i ≤ j)
    {e f x y : Link4D (cube4 M)}
    (path : Relation.ReflTransGen (omittedStep hZ a i j) e f)
    (he : low hZ a e < i ∨ j < high hZ a e) (hf : low hZ a f < i ∨ j < high hZ a f)
    (hx : i ≤ low hZ a x ∧ high hZ a x ≤ j) (hy : i ≤ low hZ a y ∧ high hZ a y ≤ j)
    (hex : shareFace e x) (hfy : shareFace f y) :
    (low hZ a x = i ∧ high hZ a x = i ∧ low hZ a y = i ∧ high hZ a y = i) ∨
    (low hZ a x = j ∧ high hZ a x = j ∧ low hZ a y = j ∧ high hZ a y = j) := by
  have move : ∀ {v z}, omittedStep hZ a i j v z → (low hZ a v < i ↔ low hZ a z < i) := by
    intro v z h
    obtain ⟨h₁, h₂, h₃⟩ := h
    rcases h₃ with hp | hp | hp
    · have h₄ := shared_span hZ a hp
      have h₅ := shared_span hZ a (rev_share hp)
      omega
    · exact iff_of_true hp.1 hp.2
    · exact iff_of_false (not_lt_of_ge hp.1) (not_lt_of_ge hp.2)
  have inv : ∀ {v z}, Relation.ReflTransGen (omittedStep hZ a i j) v z →
      (low hZ a v < i ↔ low hZ a z < i) := by
    intro v z chain
    induction chain with
    | refl => exact Iff.rfl
    | tail _ h ih => exact ih.trans (move h)
  have hh := inv path
  have h₁ := shared_span hZ a hex
  have h₂ := shared_span hZ a (rev_share hex)
  have h₃ := shared_span hZ a hfy
  have h₄ := shared_span hZ a (rev_share hfy)
  have h₅ : low hZ a x ≤ high hZ a x := by
    unfold low high
    omega
  have h₆ : low hZ a y ≤ high hZ a y := by
    unfold low high
    omega
  omega

end Strip

end

end Aperanton.OppositeTiltsAtTheFirstLossOfTheJointWilsonVariance4D
