/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D
import Aperanton.ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D

/-!
# The joint annulus estimate from one capped integral for each signed source

Keep the signs through the core oscillation, the radius sum and the entire variance
integral. The log of the reference partition is always that of the simultaneous
tilt. A cap at exp(gamma R) suffices. The exceptional set is constructed in
the original Wilson law and does not depend on the radius index or the sign.
No pointwise variance hypothesis, independent boxes under the exterior law,
or uniform choice of a good set over a continuum of tilts is used.
The estimate of the capped integral remains a physical input.
-/

open Aperanton.ClaySpecLatticeVariance4D (fieldMean)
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

namespace Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D

noncomputable section

private theorem exact_area {f d v : ℝ → ℝ}
    (h₁ : ∀ t, HasDerivAt f (d t) t) (h₂ : ∀ t, HasDerivAt d (-v t) t)
    (hc : Continuous v) :
    (∫ t in (0 : ℝ)..1, (1 - t) * v t) = f 0 + d 0 - f 1 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ (x - 1) * d x - f x)
      ((1 - t) * v t) t := by
    intro t _
    refine ((((hasDerivAt_id' t).sub_const (1 : ℝ)).mul (h₂ t)).sub (h₁ t)).congr_deriv ?_
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _)
  rw [hi]
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {J : Type*} [Fintype J]

/-- Taylor identity with the actual torus variance and the signed conditional ray. -/
theorem signed_area {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] {H : J → (Link4D N → G) → ℝ}
    (hH : ∀ i, Continuous (H i)) (a : J → ℝ) (W : Link4D N → G) :
    (∫ r in (0 : ℝ)..1, (1 - r) * jointExcessVar G s β P H a r W) =
      (∑ i, condLogMoment G s β (P i) (H i) (a i) W -
        boxLogMoment G s β (sourceSum H a) 1) -
      ∑ i, a i * (regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)) := by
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
  have h := exact_area hd1 hd2 hc
  have d1 : ∀ i, deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W)) 0 =
      regionCondExpect G s β (P i) (H i) W := fun i ↦ by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet (hX i) 0), probReal_univ, div_one,
      integral_condLaw]
  have d2 : deriv (cgf (sourceSum H a) (wilsonLaw G s β N)) 0 =
      ∑ i, a i * ymExpect4D G s β N (H i) := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hS 0), probReal_univ, div_one,
      integral_wilsonLaw, ymExpect4D_sourceSum hs β hH a]
  have e : ∑ i, a i * (regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)) =
      ∑ i, regionCondExpect G s β (P i) (H i) W * a i -
        ∑ i, a i * ymExpect4D G s β N (H i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [zero_mul, one_mul, cgf_zero, d1, d2, Finset.sum_const_zero,
    sub_zero, zero_add] at h
  rw [e, boxLogMoment_eq_cgf]
  simp only [condLogMoment_eq_cgf]
  rw [h]
  ring

variable {M : ℕ} [NeZero M]

section Definitions

variable (s : G → ℝ) (β : ℝ) (R : ℕ) (z : J → Site4D (cube4 M))
    (ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (Y : J → Finset (Site4D (cube4 M))) (a : J → ℝ)

/-- Cost before capping. Both differences are signed. -/
def rayLoss (W : Link4D (cube4 M) → G) : ℝ :=
  (∑ i, a i * coreOsc s β R (ψ i) (Y i) (z i) W) -
    1 / (R : ℝ) * ∑ j : Fin R, ∫ t in (0 : ℝ)..1,
      (1 - t) * jointExcessVar G s β (fun i ↦ ballLinkPred M (R + j.val) (z i))
        (fun i ↦ coreSum (ψ i) (Y i)) a t W

/-- Logarithm of the density relative to the ordinary torus, at a single radius. -/
def logRay (j : Fin R) (W : Link4D (cube4 M) → G) : ℝ :=
  (∑ i, condLogMoment G s β (ballLinkPred M (R + j.val) (z i))
    (coreSum (ψ i) (Y i)) (a i) W) -
    boxLogMoment G s β (sourceSum (fun i ↦ coreSum (ψ i) (Y i)) a) 1

end Definitions

theorem rayLoss_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ) (R : ℕ)
    (z : J → Site4D (cube4 M))
    {ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ i x, Continuous (ψ i x))
    (hcov : ∀ i (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ i (x + v) (shiftConfig v U) = ψ i x U)
    (Y : J → Finset (Site4D (cube4 M)))
    (a : J → ℝ) (W : Link4D (cube4 M) → G) :
    rayLoss s β R z ψ Y a W =
      (∑ i, a i * ((Y i).card * annulusCondCentred G s β M R (ψ i) (z i) W)) -
        1 / (R : ℝ) * ∑ j : Fin R, logRay s β R z ψ Y a j W := by
  have hcore : ∀ i, Continuous (coreSum (ψ i) (Y i)) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  let x := fun (i : J) (j : Fin R) ↦ regionCondExpect G s β
    (ballLinkPred M (R + j.val) (z i)) (coreSum (ψ i) (Y i)) W -
      ymExpect4D G s β (cube4 M) (coreSum (ψ i) (Y i))
  have hsum : (∑ i, a i * ((Y i).card * annulusCondCentred G s β M R (ψ i) (z i) W)) =
      1 / (R : ℝ) * (∑ j : Fin R, ∑ i, a i * x i j) +
        ∑ i, a i * coreOsc s β R (ψ i) (Y i) (z i) W := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ a i * x i j), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [card_mul_annulusCondCentred hs β R (hψ i) (hcov i) (Y i) (z i) W, ← Finset.mul_sum]
    dsimp only [x]
    ring
  have harea := fun j : Fin R ↦ signed_area hs β
    (fun i ↦ ballLinkPred M (R + j.val) (z i)) hcore a W
  unfold rayLoss
  rw [hsum, Finset.sum_congr rfl (fun j _ ↦ harea j),
    Finset.sum_sub_distrib]
  change _ - 1 / (R : ℝ) * ((∑ j : Fin R, logRay s β R z ψ Y a j W) -
    ∑ j : Fin R, ∑ i, a i * x i j) = _
  ring

private theorem sign_and_radius {R : ℕ} (hR : 1 ≤ R) (x k lam σ : J → ℝ)
    (hσ : ∀ i, 2 * lam i ≤ σ i * k i)
    (v : (J → ℝ) → Fin R → ℝ) (d : (J → ℝ) → ℝ)
    (hid : ∀ a, d a = (∑ i, a i * (k i * x i)) -
      1 / (R : ℝ) * ∑ j, v a j)
    [DecidableEq J] (sgn : Finset J → J → ℝ)
    (hsgn : ∀ A i, sgn A i = if i ∈ A then σ i else -σ i)
    {T : ℝ} (hT : 0 < T) :
    min (Real.exp (∑ i, lam i * |x i|)) (T / 2) ≤
      1 / 2 * (∑ A : Finset J, ((1 / (R : ℝ) * ∑ j, Real.exp (v (sgn A) j)) +
        min (Real.exp (d (sgn A))) T)) := by
  let A : Finset J := Finset.univ.filter fun i ↦ 0 ≤ x i
  have ha : 2 * (∑ i, lam i * |x i|) ≤ ∑ i, sgn A i * (k i * x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hh := mul_le_mul_of_nonneg_right (hσ i) (abs_nonneg (x i))
    rw [hsgn]
    by_cases hi : 0 ≤ x i
    · have hm : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [ite_eq_left hm]
      rw [abs_of_nonneg hi] at hh ⊢
      linarith
    · have hm : i ∉ A := fun h ↦ hi (Finset.mem_filter.mp h).2
      rw [ite_eq_right hm]
      rw [abs_of_neg (not_le.mp hi)] at hh ⊢
      linarith
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp : (0 : ℝ) ≤ 1 / R := (one_div_pos.mpr hr).le
  let w : ℝ := 1 / (R : ℝ) * ∑ j, v (sgn A) j
  let g : Finset J → ℝ := fun B ↦ 1 / (R : ℝ) * ∑ j, Real.exp (v (sgn B) j)
  have hg0 : ∀ B, 0 ≤ g B := fun _ ↦ mul_nonneg hp
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hg : Real.exp w ≤ g A := by
    have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin R ↦ 1 / (R : ℝ))
      (p := v (sgn A)) (fun _ _ ↦ hp)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hr.ne']) fun _ _ ↦ Set.mem_univ _
    simp only [smul_eq_mul] at h
    unfold w g
    rw [Finset.mul_sum, Finset.mul_sum]
    exact h
  have hb : Real.exp (∑ i, lam i * |x i|) ≤
      1 / 2 * (g A + Real.exp (d (sgn A))) := by
    have hw : d (sgn A) = (∑ i, sgn A i * (k i * x i)) - w := hid _
    have he := Real.exp_le_exp.mpr (show (∑ i, lam i * |x i|) ≤
        1 / 2 * w + 1 / 2 * d (sgn A) by linarith)
    have hc := convexOn_exp.2 (Set.mem_univ w) (Set.mem_univ (d (sgn A)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun B ↦ g B + min (Real.exp (d (sgn B))) T)
      (fun B _ ↦ add_nonneg (hg0 B) (le_min (Real.exp_pos _).le hT.le))
      (Finset.mem_univ A)) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rcases le_total (Real.exp (d (sgn A))) T with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hb
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    linarith [hg0 A]

private theorem ordinary_cut {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {X : (Link4D N → G) → ℝ} (hx : Continuous X) (hx0 : ∀ W, 0 ≤ X W)
    {T D : ℝ} (hT : 0 < T)
    (hcut : ymExpect4D G s β N (fun W ↦ min (X W) (T / 2)) ≤ D) :
    ∃ E : Set (Link4D N → G), MeasurableSet E ∧
      ymExpect4D G s β N (E.indicator X) ≤ D ∧
      ymExpect4D G s β N (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 2 * D * T⁻¹ := by
  let E := {W | X W ≤ T / 2}
  have hE : MeasurableSet E := (isClosed_le hx continuous_const).measurableSet
  let μ := wilsonLaw G s β N
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hc : Continuous (fun W ↦ min (X W) (T / 2)) := hx.min continuous_const
  have hI : Integrable (fun W ↦ min (X W) (T / 2)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_wilsonLaw] at hcut
  refine ⟨E, hE, ?_, ?_⟩
  · rw [← integral_wilsonLaw]
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun W ↦
      Set.indicator_nonneg (fun W _ ↦ hx0 W) W) hI (Eventually.of_forall fun W ↦ ?_)) hcut
    dsimp only
    by_cases hW : W ∈ E
    · rw [Set.indicator_of_mem hW, min_eq_left (show X W ≤ T / 2 from hW)]
    · rw [Set.indicator_of_notMem hW]
      exact le_min (hx0 W) (by positivity)
  · have hb : ∫ W, T / 2 * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) W ∂μ ≤ D := by
      refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun W ↦
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W))
        hI (Eventually.of_forall fun W ↦ ?_)) hcut
      dsimp only
      by_cases hW : W ∈ Eᶜ
      · have hn : ¬ X W ≤ T / 2 := hW
        rw [Set.indicator_of_mem hW, min_eq_right (not_le.mp hn).le, mul_one]
      · rw [Set.indicator_of_notMem hW, mul_zero]
        exact le_min (hx0 W) (by positivity)
    rw [integral_const_mul] at hb
    rw [← integral_wilsonLaw, ← div_eq_mul_inv, le_div_iff₀ hT]
    change (∫ W, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) W ∂μ) * T ≤ 2 * D
    linarith

/-- Finite-volume reduction. Every fixed sign uses its own integral. The cap precedes
taking the ordinary expectation, and no event or separate oscillation bound is assumed. -/
theorem annulus_from_capped_rays {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (z : J → Site4D (cube4 M))
    (hsep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (z i) (z j))
    {ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ i x, Continuous (ψ i x))
    (hcov : ∀ i (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ i (x + v) (shiftConfig v U) = ψ i x U)
    (Y : J → Finset (Site4D (cube4 M)))
    (hloc : ∀ i (U V : Link4D (cube4 M) → G),
      (∀ e, ballLinkPred M (R + 2) (z i) e → U e = V e) →
      coreSum (ψ i) (Y i) U = coreSum (ψ i) (Y i) V)
    {lam σ : J → ℝ} (hσ0 : ∀ i, 0 ≤ σ i) (hσ : ∀ i, 2 * lam i ≤ σ i * (Y i).card)
    {T D : ℝ} (hT : 0 < T)
    (hcost : ∀ a : J → ℝ, (∀ i, |a i| = σ i) →
      ymExpect4D G s β (cube4 M) (fun W ↦ min (Real.exp (rayLoss s β R z ψ Y a W)) T) ≤ D) :
    ∃ E : Set (Link4D (cube4 M) → G), MeasurableSet E ∧
      ymExpect4D G s β (cube4 M) (E.indicator fun W ↦
        Real.exp (∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W|)) ≤
          1 / 2 * (2 ^ Fintype.card J * (1 + D)) ∧
      ymExpect4D G s β (cube4 M) (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        2 * (1 / 2 * (2 ^ Fintype.card J * (1 + D))) * T⁻¹ := by
  classical
  have hcore : ∀ i, Continuous (coreSum (ψ i) (Y i)) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  have hd : ∀ (j : Fin R) (i i' : J), i ≠ i' → ∀ e : Link4D (cube4 M),
      ballLinkPred M (R + j.1 + 2) (z i') e → ¬ ballLinkPred M (R + j.1) (z i) e := by
    intro j i i' hne e he he'
    have h1 := hsep i i' hne
    have h2 := torusInfDist_triangle (z i) e.1 (z i')
    have h3 := torusInfDist_symm M e.1 (z i')
    have h4 := j.2
    unfold ballLinkPred at he he'
    omega
  let sgn : Finset J → J → ℝ := fun A i ↦ if i ∈ A then σ i else -σ i
  have habs : ∀ A i, |sgn A i| = σ i := fun A i ↦ by
    change |if i ∈ A then σ i else -σ i| = σ i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, abs_of_nonneg (hσ0 i)]
    · rw [ite_eq_right hi, abs_neg, abs_of_nonneg (hσ0 i)]
  have hc : ∀ a j, Continuous (logRay s β R z ψ Y a j) := fun a j ↦
    (continuous_finsetSum _ fun i _ ↦
      continuous_condLogMoment hs β (ballLinkPred M (R + j.val) (z i))
        (hcore i) (a i)).sub continuous_const
  have hl : ∀ a, Continuous (rayLoss s β R z ψ Y a) := by
    intro a
    rw [show rayLoss s β R z ψ Y a = _ from funext (rayLoss_eq hs β R z hψ hcov Y a)]
    exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_const.mul
      (continuous_annulusCondCentred G hs β (hψ i) (z i)))).sub
        (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hc a j))
  let F := fun a j W ↦ Real.exp (logRay s β R z ψ Y a j W)
  have hF : ∀ a j, Continuous (F a j) := fun a j ↦ Real.continuous_exp.comp (hc a j)
  have hm : ∀ a j, ymExpect4D G s β (cube4 M) (F a j) = 1 := fun a j ↦
    ymExpect4D_exp_sum_condLogMoment_sub hs β
      (fun i ↦ ballLinkPred M (R + j.val) (z i))
      (fun i ↦ ballLinkPred M (R + j.val + 2) (z i))
      (fun _ p hp ↦ plaqInside_ball_of_reads p hp) (hd j) hcore
      (fun i U V hUV ↦ hloc i U V fun e he ↦ hUV e (by
        unfold ballLinkPred at he ⊢
        omega)) a
  let g := fun (A : Finset J) W ↦ 1 / (R : ℝ) * (∑ j, F (sgn A) j W) +
    min (Real.exp (rayLoss s β R z ψ Y (sgn A) W)) T
  have hg : ∀ A, Continuous (g A) := fun A ↦
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hF (sgn A) j)).add
      ((Real.continuous_exp.comp (hl (sgn A))).min continuous_const)
  have hmean : ∀ A, ymExpect4D G s β (cube4 M) (g A) ≤ 1 + D := by
    intro A
    have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    unfold g
    rw [ymExpect4D_add G hs β (cube4 M)
        (F := fun W ↦ 1 / (R : ℝ) * ∑ j, F (sgn A) j W)
        (F' := fun W ↦ min (Real.exp (rayLoss s β R z ψ Y (sgn A) W)) T)
        (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hF (sgn A) j))
        ((Real.continuous_exp.comp (hl (sgn A))).min continuous_const),
      ymExpect4D_const_mul G s β (cube4 M),
      ymExpect4D_sum (N := cube4 M) hs β Finset.univ (F (sgn A)) fun j _ ↦ hF _ j,
      Finset.sum_congr rfl fun j _ ↦ hm (sgn A) j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, one_div_mul_cancel hr.ne']
    exact add_le_add le_rfl (hcost (sgn A) (habs A))
  have hX : Continuous fun W ↦ Real.exp (∑ i,
      lam i * |annulusCondCentred G s β M R (ψ i) (z i) W|) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_annulusCondCentred G hs β (hψ i) (z i)).abs)
  refine ordinary_cut hs β hX (fun _ ↦ (Real.exp_pos _).le) hT ?_
  have hmp : ∀ W,
      min (Real.exp (∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W|)) (T / 2) ≤
      1 / 2 * ∑ A : Finset J, g A W := fun W ↦
    sign_and_radius hR (fun i ↦ annulusCondCentred G s β M R (ψ i) (z i) W)
      (fun i ↦ ((Y i).card : ℝ)) lam σ hσ
      (fun a j ↦ logRay s β R z ψ Y a j W) (fun a ↦ rayLoss s β R z ψ Y a W)
      (fun a ↦ rayLoss_eq hs β R z hψ hcov Y a W) sgn (fun _ _ ↦ rfl) hT
  refine (ymExpect4D_mono G hs β (cube4 M) (hX.min continuous_const)
    (continuous_const.mul (continuous_finsetSum _ fun A _ ↦ hg A)) hmp).trans ?_
  change ymExpect4D G s β (cube4 M) (fun W ↦ 1 / 2 * ∑ A : Finset J, g A W) ≤ _
  rw [ymExpect4D_const_mul G s β (cube4 M),
    ymExpect4D_sum (N := cube4 M) hs β Finset.univ g fun A _ ↦ hg A]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.sum_le_sum fun A _ ↦ hmean A).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- One expectation at each signed source, with the cap before expectation.
The number of channels and the separation precede the cutoff onset. -/
def CappedRayHyp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) (r_UV γ_lf D : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
    ∀ᶠ m : ℕ in atTop,
      ∀ z : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
          (torusInfDist (twoLoopTorusSide M₁ K m) (z i) (z j) : ℝ)) →
        ∀ a : Fin n → ℝ, (∀ i, |a i| = boxTilt (c_weib (αs i)) (p_uv (αs i))
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))) →
        ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun W ↦ min (Real.exp (rayLoss s (β_sc m)
            (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) z
            (fun i ↦ ψ_sc (αs i) m)
            (fun i ↦ coreBoxAt (twoLoopTorusSide M₁ K m)
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (z i)) a W))
            (Real.exp (γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ≤ D ^ n

/-- The common ordinary event and the joint clause at exponent one. -/
theorem jointMomentClause_of_cappedRays
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {ℓ_conf r_UV γ_lf D : ℝ} (hℓ : 0 < ℓ_conf) (hD : 1 ≤ D) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    {ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ}
    (hψ : ∀ α m z, Continuous (ψ_sc α m z))
    (hψ_shift : ∀ α m (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ α m (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) m x e.1 → U e = V e) →
      ψ_sc α m x U = ψ_sc α m x V)
    (hjoint : CappedRayHyp s ℓ_conf M₁ K β_sc p_uv c_weib ψ_sc r_UV γ_lf D) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
            (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ 1) ∧
            Integrable (fun U ↦ wilsonBoltzmann4D s (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
            ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                (2 * D) ^ n ∧
            ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint *
                Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) := by
  intro n hn αs δ hδ hδ_uv
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hev := hjoint n hn αs hδ hδ_uv
  refine ⟨2 * (2 * D) ^ n, by positivity, ?_⟩
  filter_upwards [hev, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm hR σ hσ
  obtain ⟨hR1, hRm, hRM, hRsep⟩ := hR
  set R := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) with hRdef
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR1
  have hlam : ∀ i, 0 < (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) := fun i ↦
    mul_pos (inv_pos.mpr (hc _)) (pow_pos hR0 _)
  obtain ⟨E, hE, hgood, hbad⟩ := annulus_from_capped_rays hs (β_sc m) hR1 σ
      (fun i j hij ↦ hRsep (σ i) (σ j) (hσ i j hij)) (ψ := fun i ↦ ψ_sc (αs i) m)
      (fun i ↦ hψ (αs i) m) (fun i ↦ hψ_shift (αs i) m)
      (fun i ↦ coreBoxAt (twoLoopTorusSide M₁ K m) R (σ i))
      (fun i U V hUV ↦ coreSum_coreBoxAt_congr hRm (hψ_loc (αs i) m) hUV)
      (lam := fun i ↦ (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i))
      (σ := fun i ↦ boxTilt (c_weib (αs i)) (p_uv (αs i)) R)
      (fun i ↦ boxTilt_nonneg (hc _) _ _)
      (fun i ↦ two_mul_le_boxTilt_mul_card (hc _) _ hR1 hRM (σ i)) (Real.exp_pos _) (hm σ hσ)
  have hlevel : 1 / 2 * (2 ^ Fintype.card (Fin n) * (1 + D ^ n)) ≤ (2 * D) ^ n := by
    rw [Fintype.card_fin, mul_pow]
    have hx : (1 : ℝ) ≤ D ^ n := one_le_pow₀ hD
    linarith [mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  have hYc : Continuous fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      Real.exp (∑ i, (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
        |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m) (σ i) W|) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_annulusCondCentred G hs (β_sc m) (hψ (αs i) m) (σ i)).abs)
  refine ⟨E, fun i W ↦ (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
    |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m) (σ i) W|,
    hE, fun i U _ ↦ mul_nonneg (hlam i).le (abs_nonneg _), fun i U _ ↦ ?_, ?_,
    hgood.trans hlevel, ?_⟩
  · have h1 : c_weib (αs i) * (c_weib (αs i))⁻¹ = 1 := mul_inv_cancel₀ (hc _).ne'
    have h2 : ((R : ℝ)⁻¹) ^ p_uv (αs i) * (R : ℝ) ^ p_uv (αs i) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow]
    refine le_of_eq ?_
    rw [pow_one]
    calc |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m) (σ i) U|
        = (c_weib (αs i) * (c_weib (αs i))⁻¹) *
            (((R : ℝ)⁻¹) ^ p_uv (αs i) * (R : ℝ) ^ p_uv (αs i)) *
          |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m)
            (σ i) U| := by rw [h1, h2, one_mul, one_mul]
      _ = _ := by ring
  · have e : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        wilsonBoltzmann4D s (β_sc m) U * E.indicator (fun W ↦ Real.exp (∑ i,
          (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
            |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m)
              (σ i) W|)) U) = E.indicator fun U ↦ wilsonBoltzmann4D s (β_sc m) U *
          Real.exp (∑ i, (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
            |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m)
              (σ i) U|) :=
      funext fun U ↦ (Set.indicator_mul_right E _ _).symm
    rw [e]
    exact (integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs (β_sc m)).mul hYc)).indicator hE
  · rw [Real.exp_neg]
    exact hbad.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlevel (by norm_num)) (by positivity))

/-- The raw channels, with no new hypothesis on the locality of their representatives. -/
theorem idc_jointMomentClause_of_cappedRays
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_UV γ_lf D : ℝ} (hℓ : 0 < ℓ_conf) (hD : 1 ≤ D) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    (hjoint : CappedRayHyp F_sc.wilsonPlaq ℓ_conf M₁ K β_sc p_uv c_weib
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv) r_UV γ_lf D) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
            (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (αs i) m) (σ i) U| ≤
                c_weib (αs i) *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ 1) ∧
            Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                (2 * D) ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint *
                Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
  have hlaws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  jointMomentClause_of_cappedRays (continuous_charPlaq G F_sc.rep) hℓ hD hK β_sc p_uv hc
    (fun α m ↦ (hlaws α m).1) (fun α m ↦ (hlaws α m).2.1) (fun α m ↦ (hlaws α m).2.2) hjoint

/-! ## A single inner surface suffices for all the radii -/

/-- A convex continuation of the exponential, affine after the cutoff. -/
def ramp (b x : ℝ) : ℝ := Real.exp (min x b) * (1 + (x - min x b))

private theorem continuous_ramp (b : ℝ) : Continuous (ramp b) :=
  (Real.continuous_exp.comp (continuous_id.min continuous_const)).mul
    (continuous_const.add (continuous_id.sub (continuous_id.min continuous_const)))

private theorem tangent (b x t : ℝ) (ht : t ≤ b) :
    Real.exp t * (1 + (x - t)) ≤ ramp b x := by
  let m := min x b
  have h : Real.exp t * (1 + (m - t)) ≤ Real.exp m := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m - t)) (Real.exp_pos t).le
    rw [← Real.exp_add, show t + (m - t) = m by ring] at h1
    linarith
  have h' : Real.exp t * (x - m) ≤ Real.exp m * (x - m) := by
    by_cases hx : x ≤ b
    · simp [m, min_eq_left hx]
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (show t ≤ m by rw [show m = b from min_eq_right (not_le.mp hx).le]; exact ht))
        (sub_nonneg.mpr (min_le_left _ _))
  change _ ≤ Real.exp m * (1 + (x - m))
  linarith

private theorem tangent_log (b x y l k : ℝ) :
    ramp b (x - l) ≤ ramp b (y - k) +
      Real.exp (min (x - l) b) * (x - y) +
      Real.exp (min (x - l) b - l) * (Real.exp k - Real.exp l) := by
  let t := min (x - l) b
  have h := tangent b (y - k) t (min_le_right _ _)
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k - l)) (Real.exp_pos t).le
  have he : Real.exp t * Real.exp (k - l) = Real.exp (t - l) * Real.exp k := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he' : Real.exp (t - l) * Real.exp l = Real.exp t := by
    rw [← Real.exp_add, sub_add_cancel]
  change Real.exp t * (1 + (x - l - t)) ≤ ramp b (y - k) +
    Real.exp t * (x - y) + Real.exp (t - l) * (Real.exp k - Real.exp l)
  linarith only [h, hi, he, he']

private theorem ramp_mean {R : ℕ} (hR : 1 ≤ R) (b : ℝ) (x : Fin R → ℝ) :
    min (Real.exp (1 / (R : ℝ) * ∑ j, x j)) (Real.exp b) ≤
      1 / (R : ℝ) * ∑ j, ramp b (x j) := by
  let z := 1 / (R : ℝ) * ∑ j, x j
  let t := min z b
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have ht : t ≤ b := min_le_right _ _
  have hh := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ tangent b (x j) t ht)
    (by positivity : (0 : ℝ) ≤ 1 / R)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at hh
  have he : min (Real.exp z) (Real.exp b) = Real.exp t := by
    rcases le_total z b with h | h
    · rw [min_eq_left (Real.exp_le_exp.mpr h), show t = z from min_eq_left h]
    · rw [min_eq_right (Real.exp_le_exp.mpr h), show t = b from min_eq_right h]
  change min (Real.exp z) (Real.exp b) ≤ _
  rw [he]
  refine le_trans ?_ hh
  have hz : t ≤ z := min_le_left _ _
  have hp := mul_le_mul_of_nonneg_left hz (Real.exp_pos t).le
  dsimp only [z] at hp
  have h1 := one_div_mul_cancel hr.ne'
  linarith only [hp, congrArg (fun y : ℝ ↦ y * Real.exp t) h1,
    congrArg (fun y : ℝ ↦ y * Real.exp t * t) h1]

/-- Two tests of conditional expectation suffice. Both depend on the
outer log density and must be interchanged with the original measure. -/
private theorem ramp_pull {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {X Y L K : (Link4D N → G) → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hl : Continuous L) (hk : Continuous K) (b : ℝ)
    (h₁ : ymExpect4D G s β N (fun U ↦
      Real.exp (min (X U - L U) b) * (X U - Y U)) = 0)
    (h₂ : ymExpect4D G s β N (fun U ↦
      Real.exp (min (X U - L U) b - L U) * (Real.exp (K U) - Real.exp (L U))) = 0) :
    ymExpect4D G s β N (fun U ↦ ramp b (X U - L U)) ≤
      ymExpect4D G s β N (fun U ↦ ramp b (Y U - K U)) := by
  have hv : Continuous (fun U ↦ min (X U - L U) b) := (hx.sub hl).min continuous_const
  have hc : Continuous (fun U ↦ ramp b (Y U - K U)) := (continuous_ramp b).comp (hy.sub hk)
  have hc₁ : Continuous (fun U ↦ Real.exp (min (X U - L U) b) * (X U - Y U)) :=
    (Real.continuous_exp.comp hv).mul (hx.sub hy)
  have hc₂ : Continuous (fun U ↦
      Real.exp (min (X U - L U) b - L U) * (Real.exp (K U) - Real.exp (L U))) :=
    (Real.continuous_exp.comp (hv.sub hl)).mul
      ((Real.continuous_exp.comp hk).sub (Real.continuous_exp.comp hl))
  have hh := ymExpect4D_mono G hs β N ((continuous_ramp b).comp (hx.sub hl))
    ((hc.add hc₁).add hc₂) fun U ↦ tangent_log b (X U) (Y U) (L U) (K U)
  have hp := ymExpect4D_add G hs β N (hc.add hc₁) hc₂
  have hq := ymExpect4D_add G hs β N hc hc₁
  rw [h₁, add_zero] at hq
  rw [h₂, add_zero] at hp
  exact hh.trans_eq (hp.trans hq)

private theorem pull_price {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (a : J → ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (he : ∀ i, ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → F U = F V) :
    ymExpect4D G s β N (fun U ↦ F U * Real.exp
      ((∑ i, condLogMoment G s β (P i) (H i) (a i) U) -
        boxLogMoment G s β (sourceSum H a) 1)) =
    ymExpect4D G s β N (fun U ↦ (F U * Real.exp (-boxLogMoment G s β (sourceSum H a) 1)) *
      ∏ i, Real.exp (a i * H i U)) := by
  let c := Real.exp (-boxLogMoment G s β (sourceSum H a) 1)
  have h := ymExpect4D_mul_prod_regionCondExpect_eq hs β P Q
    (fun i U ↦ Real.exp (a i * H i U)) (fun i ↦ continuous_exp_mul (hH i) (a i)) Finset.univ
    (fun i _ ↦ hPQ i) (fun i _ j _ ↦ hdisj i j)
    (fun i _ U V hUV ↦ by rw [hloc i U V hUV]) (fun U ↦ F U * c)
    (hF.mul continuous_const) fun i _ U V hUV ↦ by rw [he i U V hUV]
  refine Eq.trans ?_ h
  congr 1
  funext U
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_sum]
  have hprod := Finset.prod_congr (rfl : (Finset.univ : Finset J) = Finset.univ)
    (fun i _ ↦ exp_condLogMoment hs β (P i) (hH i) (a i) U)
  rw [hprod]
  unfold c
  ring

private theorem pull_linear {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)]
    (Q : J → Link4D N → Prop) [∀ i, DecidablePred (Q i)]
    (hpq : ∀ i e, Q i e → P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (a d m : J → ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (he : ∀ i, ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → F U = F V) :
    ymExpect4D G s β N (fun U ↦ F U * ((∑ i, a i * (d i *
        (regionCondExpect G s β (P i) (H i) U - m i))) -
      ∑ i, a i * (d i * (regionCondExpect G s β (Q i) (H i) U - m i)))) = 0 := by
  let V := fun i U ↦ F U * (a i * (d i *
    (regionCondExpect G s β (P i) (H i) U - m i)) -
    a i * (d i * (regionCondExpect G s β (Q i) (H i) U - m i)))
  have hc := fun i ↦ (continuous_regionCondExpect G hs β (P i) (hH i)).2
  have hd := fun i ↦ (continuous_regionCondExpect G hs β (Q i) (hH i)).2
  have hv : ∀ i, Continuous (V i) := fun i ↦ hF.mul
    ((continuous_const.mul (continuous_const.mul ((hc i).sub continuous_const))).sub
      (continuous_const.mul (continuous_const.mul ((hd i).sub continuous_const))))
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [ymExpect4D_sum (N := N) hs β Finset.univ V fun i _ ↦ hv i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let T := fun U ↦ F U * (a i * d i)
  have ht : Continuous T := hF.mul continuous_const
  have hte : ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → T U = T V :=
    fun U V hUV ↦ by unfold T; rw [he i U V hUV]
  have h1 := ymExpect4D_mul_regionCondExpect_eq G hs β (P i) ht (hH i) hte
  have h2 := ymExpect4D_mul_regionCondExpect_eq G hs β (Q i) ht (hH i)
    (fun U V hUV ↦ hte U V fun e hn ↦ hUV e (fun h ↦ hn (hpq i e h)))
  have ev : V i = fun U ↦ T U * regionCondExpect G s β (P i) (H i) U -
      T U * regionCondExpect G s β (Q i) (H i) U := by
    funext U
    unfold V T
    ring
  rw [ev]
  exact (ymExpect4D_sub G hs β N (ht.mul (hc i)) (ht.mul (hd i))).trans
    (sub_eq_zero.mpr (h1.symm.trans h2))

/-- The signed conditional sites with the actual core cardinalities. -/
def siteRay (s : G → ℝ) (β : ℝ) (R : ℕ) (z : J → Site4D (cube4 M))
    (ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (Y : J → Finset (Site4D (cube4 M))) (a : J → ℝ) (j : Fin R)
    (W : Link4D (cube4 M) → G) : ℝ :=
  ∑ i, a i * ((Y i).card * (ballCondExpect G s β M (R + j.val) (z i) (ψ i (z i)) W -
    fieldMean s β (cube4 M) (ψ i)))

/-- The signed one-radius test can only decrease when the radii increase.
All posterior tests are continuous functions of the shared outer exterior.
The two tilts have the same unconditioned partition and arbitrary real signs. -/
theorem inner_ramp {s : G → ℝ} (hs : Continuous s) (β : ℝ) {R : ℕ} (z : J → Site4D (cube4 M))
    (hsep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (z i) (z j))
    {ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ i x, Continuous (ψ i x))
    (Y : J → Finset (Site4D (cube4 M)))
    (hloc : ∀ i (U V : Link4D (cube4 M) → G),
      (∀ e, ballLinkPred M (R + 2) (z i) e → U e = V e) →
      coreSum (ψ i) (Y i) U = coreSum (ψ i) (Y i) V)
    (hsite : ∀ i (U V : Link4D (cube4 M) → G),
      (∀ e, ballLinkPred M (R + 2) (z i) e → U e = V e) → ψ i (z i) U = ψ i (z i) V)
    (a : J → ℝ) (b : ℝ) (k j : Fin R) (hkj : k ≤ j) :
    ymExpect4D G s β (cube4 M) (fun W ↦ ramp b (siteRay s β R z ψ Y a j W -
      logRay s β R z ψ Y a j W)) ≤
    ymExpect4D G s β (cube4 M) (fun W ↦ ramp b (siteRay s β R z ψ Y a k W -
      logRay s β R z ψ Y a k W)) := by
  have hcore : ∀ i, Continuous (coreSum (ψ i) (Y i)) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  have hd : ∀ (j : Fin R) (i i' : J), i ≠ i' → ∀ e : Link4D (cube4 M),
      ballLinkPred M (R + j.1 + 2) (z i') e → ¬ ballLinkPred M (R + j.1) (z i) e := by
    intro j i i' hne e he he'
    have h1 := hsep i i' hne
    have h2 := torusInfDist_triangle (z i) e.1 (z i')
    have h3 := torusInfDist_symm M e.1 (z i')
    have h4 := j.2
    unfold ballLinkPred at he he'
    omega
  let P := fun (l : Fin R) i ↦ ballLinkPred M (R + l.val) (z i)
  let Q := fun (l : Fin R) i ↦ ballLinkPred M (R + l.val + 2) (z i)
  let X := siteRay s β R z ψ Y a
  let L := logRay s β R z ψ Y a
  have hpq : ∀ i e, P k i e → P j i e := by
    intro i e he
    have : k.val ≤ j.val := hkj
    unfold P ballLinkPred at he ⊢
    omega
  have hq : ∀ (l : Fin R) i e, ballLinkPred M (R + 2) (z i) e → Q l i e := by
    intro l i e he
    unfold Q ballLinkPred
    unfold ballLinkPred at he
    omega
  have hx : ∀ l, Continuous (X l) := fun l ↦ continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_const.mul
      (((continuous_ballCondExpect G hs β M (R + l.val) (z i) (hψ i (z i))).2).sub
        continuous_const))
  have hl : ∀ l, Continuous (L l) := fun l ↦
    (continuous_finsetSum _ fun i _ ↦
      continuous_condLogMoment hs β (ballLinkPred M (R + l.val) (z i))
        (hcore i) (a i)).sub continuous_const
  have hloc' : ∀ l i, ∀ U V : Link4D (cube4 M) → G, (∀ e, Q l i e → U e = V e) →
      coreSum (ψ i) (Y i) U = coreSum (ψ i) (Y i) V :=
    fun l i U V h ↦ hloc i U V fun e he ↦ h e (hq l i e he)
  have hext : ∀ i, ∀ U V : Link4D (cube4 M) → G, (∀ e, ¬ P j i e → U e = V e) →
      X j U = X j V ∧ L j U = L j V := by
    intro i U V h
    have hf : ∀ i' e, Q j i' e → ¬ P j i' e → U e = V e := by
      intro i' e h₁ h₂
      by_cases hi : i = i'
      · subst i'
        exact h e h₂
      · exact h e (hd j i i' hi e h₁)
    constructor
    · unfold X siteRay
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have h1 := regionCondExpect_congr_closure G s β (P j i') (Q := Q j i')
        (fun p hp ↦ plaqInside_ball_of_reads p hp) (Φ := ψ i' (z i'))
        (fun A B hab ↦ hsite i' A B fun e he ↦ hab e (hq j i' e he)) (hf i')
      exact congrArg (fun w ↦ a i' * ((Y i').card *
        (w - fieldMean s β (cube4 M) (ψ i')))) h1
    · unfold L logRay
      apply congrArg (fun w ↦ w - boxLogMoment G s β
        (sourceSum (fun i' ↦ coreSum (ψ i') (Y i')) a) 1)
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      exact congrArg Real.log
        (regionCondExpect_congr_closure G s β (P j i') (Q := Q j i')
          (fun p hp ↦ plaqInside_ball_of_reads p hp)
          (Φ := fun A ↦ Real.exp (a i' * coreSum (ψ i') (Y i') A))
          (fun A B hab ↦ by rw [hloc' j i' A B hab]) (hf i'))
  let t := fun W ↦ min (X j W - L j W) b
  have ht : Continuous t := ((hx j).sub (hl j)).min continuous_const
  refine ramp_pull hs β (hx j) (hx k) (hl j) (hl k) b ?_ ?_
  · exact pull_linear hs β (P j) (P k) hpq (H := fun i ↦ ψ i (z i))
      (fun i ↦ hψ i (z i)) a (fun i ↦ (Y i).card)
      (fun i ↦ fieldMean s β (cube4 M) (ψ i)) (F := fun W ↦ Real.exp (t W))
      (Real.continuous_exp.comp ht) fun i U V h ↦ by
        unfold t
        rw [(hext i U V h).1, (hext i U V h).2]
  · let F := fun U ↦ Real.exp (t U - L j U)
    have hc : Continuous F := Real.continuous_exp.comp (ht.sub (hl j))
    have he : ∀ i, ∀ U V : Link4D (cube4 M) → G, (∀ e, ¬ P j i e → U e = V e) → F U = F V :=
      fun i U V h ↦ by unfold F t; rw [(hext i U V h).1, (hext i U V h).2]
    have eq : ymExpect4D G s β (cube4 M) (fun U ↦ F U * Real.exp (L k U)) =
        ymExpect4D G s β (cube4 M) (fun U ↦ F U * Real.exp (L j U)) :=
      (pull_price hs β (P k) (Q k) (fun _ p hp ↦ plaqInside_ball_of_reads p hp)
        (hd k) hcore (hloc' k) a hc
        (fun i U V h ↦ he i U V fun e hn ↦ h e (fun hh ↦ hn (hpq i e hh)))).trans
        (pull_price hs β (P j) (Q j) (fun _ p hp ↦ plaqInside_ball_of_reads p hp)
          (hd j) hcore (hloc' j) a hc he).symm
    change ymExpect4D G s β (cube4 M)
      (fun U ↦ F U * (Real.exp (L k U) - Real.exp (L j U))) = 0
    simp_rw [mul_sub]
    exact (ymExpect4D_sub G hs β (cube4 M) (hc.mul (Real.continuous_exp.comp (hl k)))
      (hc.mul (Real.continuous_exp.comp (hl j)))).trans (sub_eq_zero.mpr eq)

/-- At all finite cutoffs the one-radius ramp pays the cap of the entire
signed integral, with constant one. No test at the other radii remains. -/
theorem cap_le_inner {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (z : J → Site4D (cube4 M))
    (hsep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (z i) (z j))
    {ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ i x, Continuous (ψ i x))
    (hcov : ∀ i (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ i (x + v) (shiftConfig v U) = ψ i x U)
    (Y : J → Finset (Site4D (cube4 M)))
    (hloc : ∀ i (U V : Link4D (cube4 M) → G),
      (∀ e, ballLinkPred M (R + 2) (z i) e → U e = V e) →
      coreSum (ψ i) (Y i) U = coreSum (ψ i) (Y i) V)
    (hsite : ∀ i (U V : Link4D (cube4 M) → G),
      (∀ e, ballLinkPred M (R + 2) (z i) e → U e = V e) → ψ i (z i) U = ψ i (z i) V)
    (a : J → ℝ) (b : ℝ) :
    ymExpect4D G s β (cube4 M) (fun W ↦ min (Real.exp (rayLoss s β R z ψ Y a W)) (Real.exp b)) ≤
    ymExpect4D G s β (cube4 M) (fun W ↦ ramp b (siteRay s β R z ψ Y a ⟨0, hR⟩ W -
      logRay s β R z ψ Y a ⟨0, hR⟩ W)) := by
  let X := siteRay s β R z ψ Y a
  let L := logRay s β R z ψ Y a
  let F := fun j W ↦ ramp b (X j W - L j W)
  let k : Fin R := ⟨0, hR⟩
  have hcore : ∀ i, Continuous (coreSum (ψ i) (Y i)) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  have hx : ∀ l, Continuous (X l) := fun l ↦ continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_const.mul
      (((continuous_ballCondExpect G hs β M (R + l.val) (z i) (hψ i (z i))).2).sub
        continuous_const))
  have hl : ∀ l, Continuous (L l) := fun l ↦
    (continuous_finsetSum _ fun i _ ↦
      continuous_condLogMoment hs β (ballLinkPred M (R + l.val) (z i))
        (hcore i) (a i)).sub continuous_const
  have hf : ∀ j, Continuous (F j) := fun j ↦ (continuous_ramp b).comp ((hx j).sub (hl j))
  have hmean : ∀ j, ymExpect4D G s β (cube4 M) (F j) ≤
      ymExpect4D G s β (cube4 M) (F k) := fun j ↦
    inner_ramp hs β z hsep hψ Y hloc hsite a b k j (Nat.zero_le _)
  have he : rayLoss s β R z ψ Y a = fun W ↦
      1 / (R : ℝ) * ∑ j : Fin R, (X j W - L j W) := by
    funext W
    rw [rayLoss_eq hs β R z hψ hcov Y a W, Finset.sum_sub_distrib, mul_sub]
    refine congrArg (fun v ↦ v - 1 / (R : ℝ) * ∑ j, L j W) ?_
    unfold X siteRay
    rw [Finset.sum_comm (f := fun (j : Fin R) i ↦ a i * ((Y i).card *
      (ballCondExpect G s β M (R + j.val) (z i) (ψ i (z i)) W -
        fieldMean s β (cube4 M) (ψ i)))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [annulusCondCentred, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcont : Continuous (rayLoss s β R z ψ Y a) := by
    rw [he]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hx j).sub (hl j))
  have hm : ∀ W, min (Real.exp (rayLoss s β R z ψ Y a W)) (Real.exp b) ≤
      1 / (R : ℝ) * ∑ j, F j W := by
    intro W
    rw [he]
    exact ramp_mean hR b (fun j ↦ X j W - L j W)
  refine (ymExpect4D_mono G hs β (cube4 M) ((Real.continuous_exp.comp hcont).min continuous_const)
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hf j)) hm).trans ?_
  change ymExpect4D G s β (cube4 M) (fun W ↦ 1 / (R : ℝ) * ∑ j, F j W) ≤ _
  rw [ymExpect4D_const_mul G s β (cube4 M),
    ymExpect4D_sum (N := cube4 M) hs β Finset.univ F fun j _ ↦ hf j]
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hmean j)
    (by positivity : (0 : ℝ) ≤ 1 / R)).trans ?_
  change _ ≤ ymExpect4D G s β (cube4 M) (F k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]

/-- The only radius in this input is the innermost. The last branch of
the exponential test pays the tail linearly, including its probability. -/
def InnerRayHyp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) (r_UV γ_lf D : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
    ∀ᶠ m : ℕ in atTop,
      ∀ z : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
          (torusInfDist (twoLoopTorusSide M₁ K m) (z i) (z j) : ℝ)) →
        ∀ a : Fin n → ℝ, (∀ i, |a i| = boxTilt (c_weib (αs i)) (p_uv (αs i))
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))) →
        let R := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        let f := fun i ↦ ψ_sc (αs i) m
        let Y := fun i ↦ coreBoxAt (twoLoopTorusSide M₁ K m) R (z i)
        ∀ h : 1 ≤ R, ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun W ↦ ramp (γ_lf * R)
            (siteRay s (β_sc m) R z f Y a ⟨0, h⟩ W - logRay s (β_sc m) R z f Y a ⟨0, h⟩ W)) ≤ D ^ n

theorem capped_of_inner
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {ℓ_conf r_UV γ_lf D : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ}
    {ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ}
    (hψ : ∀ α m z, Continuous (ψ_sc α m z))
    (hψ_shift : ∀ α m (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ α m (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) m x e.1 → U e = V e) →
      ψ_sc α m x U = ψ_sc α m x V)
    (hjoint : InnerRayHyp s ℓ_conf M₁ K β_sc p_uv c_weib ψ_sc r_UV γ_lf D) :
    CappedRayHyp s ℓ_conf M₁ K β_sc p_uv c_weib ψ_sc r_UV γ_lf D := by
  intro n hn αs δ hδ hδu
  filter_upwards [hjoint n hn αs hδ hδu, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK]
    with m hm hR z hz a ha
  obtain ⟨hr, hmR, _, hsep⟩ := hR
  let R := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
  refine (cap_le_inner hs (β_sc m) hr z (fun i j hij ↦ hsep _ _ (hz i j hij))
    (ψ := fun i ↦ ψ_sc (αs i) m) (fun i ↦ hψ (αs i) m)
    (fun i ↦ hψ_shift (αs i) m)
    (fun i ↦ coreBoxAt (twoLoopTorusSide M₁ K m) R (z i))
    (fun i U V hUV ↦ coreSum_coreBoxAt_congr hmR (hψ_loc (αs i) m) hUV) ?_
    a (γ_lf * R)).trans (hm z hz a ha hr)
  intro i U V hUV
  refine hψ_loc (αs i) m (z i) U V fun e he ↦ hUV e ?_
  have hdist := siteNear4D_imp_torusInfDist_le he
  unfold ballLinkPred
  omega

/-- Joint exponent-one clause for the actual raw fields from just the inner surface. -/
theorem idc_jointMomentClause_of_inner
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_UV γ_lf D : ℝ} (hℓ : 0 < ℓ_conf) (hD : 1 ≤ D) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    (hjoint : InnerRayHyp F_sc.wilsonPlaq ℓ_conf M₁ K β_sc p_uv c_weib
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv) r_UV γ_lf D) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
            (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (αs i) m) (σ i) U| ≤
                c_weib (αs i) *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ 1) ∧
            Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                (2 * D) ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint *
                Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
  have hlaws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  idc_jointMomentClause_of_cappedRays F_sc L F_faith hℓ hD β_cross δβ β_sc hK base p_uv hc
    (capped_of_inner (continuous_charPlaq G F_sc.rep) hℓ hK β_sc p_uv
      (fun α m ↦ (hlaws α m).1) (fun α m ↦ (hlaws α m).2.1) (fun α m ↦ (hlaws α m).2.2) hjoint)

/-! ## A terminal quadratic test with the original partition of the electric heads -/

/-- The two normalized errors at a common exterior. Here X is already
globally centered, and l is the log likelihood of this exterior. -/
def pairCost (x l : ℝ) : ℝ :=
  ((Real.exp l - 1) ^ 2 + (x - (Real.exp l - 1)) ^ 2) / (1 + Real.exp l)

private theorem ramp_upper (b z p : ℝ) (hp : 0 ≤ p) (hz : z ≤ 3 + p) :
    ramp b z ≤ Real.exp 3 + Real.exp b * p := by
  let t := min z b
  have ht : t ≤ b := min_le_right _ _
  have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3 - t)) (Real.exp_pos t).le
  rw [← Real.exp_add, show t + (3 - t) = 3 by ring] at h₀
  have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) hp
  have h₂ := mul_le_mul_of_nonneg_left hz (Real.exp_pos t).le
  change Real.exp t * (1 + (z - t)) ≤ _
  linarith

theorem ramp_le_pairCost (b x l H : ℝ) (hH : 0 ≤ H) (hl : -H ≤ l) :
    ramp b (x - l) ≤ Real.exp 3 +
      (Real.exp b * (2 + 8 * H)) * max 0 (pairCost x l - 1/32) := by
  let u := Real.exp l - 1
  let h := x - u
  let q := pairCost x l
  let p := max 0 (q - 1/32)
  have hp : 0 ≤ p := le_max_left _ _
  have hq : q - 1/32 ≤ p := le_max_right _ _
  have he : q * (2 + u) = u ^ 2 + h ^ 2 := by
    have hd : 2 + u = 1 + Real.exp l := by unfold u; ring
    rw [hd]
    exact div_mul_cancel₀ _ (by positivity : 1 + Real.exp l ≠ 0)
  have hv : 0 < 2 + u := by unfold u; linarith [Real.exp_pos l]
  have hx : x ≤ 1 + 2 * q := by
    have hx' : x = u + h := by unfold h; ring
    rw [hx']
    apply le_of_mul_le_mul_right _ hv
    linarith only [he, sq_nonneg (u - h), sq_nonneg (u - 1), sq_nonneg (h - 2/3)]
  have hn : -l ≤ 1 + 8 * H * p := by
    by_cases ht : -l ≤ 1
    · exact ht.trans (le_add_of_nonneg_right (by positivity))
    · have hlt : Real.exp l ≤ 1/2 := by
        have h1 := Real.add_one_le_exp (-l)
        rw [Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_right (show 2 ≤ (Real.exp l)⁻¹ by linarith)
          (Real.exp_pos l).le
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
        linarith
      have hu : u ≤ -1/2 := by unfold u; linarith
      have h6 : 1/6 ≤ q := by
        apply le_of_mul_le_mul_right _ hv
        linarith only [he, hu, sq_nonneg (u + 1/2), sq_nonneg h]
      have h8 : 1 ≤ 8 * p := by linarith
      linarith [mul_le_mul_of_nonneg_left h8 hH]
  change _ ≤ Real.exp 3 + (Real.exp b * (2 + 8 * H)) * p
  rw [mul_assoc]
  refine ramp_upper _ _ _ (by positivity) ?_
  change x - l ≤ 3 + (2 + 8 * H) * p
  linarith

theorem logRay_lower {s : G → ℝ} (hs : Continuous s) (β : ℝ) (R : ℕ)
    (z : J → Site4D (cube4 M))
    {ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ i x, Continuous (ψ i x))
    (Y : J → Finset (Site4D (cube4 M))) (a B : J → ℝ)
    (hb : ∀ i U, |a i * coreSum (ψ i) (Y i) U| ≤ B i) (k : Fin R) (W : Link4D (cube4 M) → G) :
    -(2 * ∑ i, B i) ≤ logRay s β R z ψ Y a k W := by
  let H := fun i ↦ coreSum (ψ i) (Y i)
  have hcore : ∀ i, Continuous (H i) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  let P := fun i ↦ ballLinkPred M (R + k.val) (z i)
  have hc : ∀ i, -B i ≤ condLogMoment G s β (P i) (H i) (a i) W := by
    intro i
    rw [← Real.exp_le_exp, exp_condLogMoment hs β (P i) (hcore i) (a i) W,
      ← integral_condLaw]
    have hμ := isProbabilityMeasure_condLaw hs β (P i) W
    have hF := (continuous_exp_mul (hcore i) (a i)).comp (continuous_patchLinks_left (P i) W)
    have hi : Integrable (fun u ↦ Real.exp (a i * H i (patchLinks (P i) u W)))
        (condLaw G s β (P i) W) :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_mono (integrable_const (Real.exp (-B i))) hi
      (show (fun _ ↦ Real.exp (-B i)) ≤ _ from fun u ↦
        Real.exp_le_exp.mpr (abs_le.mp (hb i (patchLinks (P i) u W))).1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  have ht : boxLogMoment G s β (sourceSum H a) 1 ≤ ∑ i, B i := by
    have hu := continuous_exp_mul (continuous_sourceSum hcore a) 1
    have hp := ymExpect4D_pos_of_pos hs β hu (fun _ ↦ Real.exp_pos _)
    rw [← Real.exp_le_exp, boxLogMoment, Real.exp_log hp]
    refine (ymExpect4D_mono G hs β (cube4 M) hu
      (show Continuous (fun _ : Link4D (cube4 M) → G ↦ Real.exp (∑ i, B i)) from continuous_const)
      fun U ↦ ?_).trans_eq (ymExpect4D_const G hs β (cube4 M) _)
    rw [Real.exp_le_exp, one_mul, sourceSum]
    exact Finset.sum_le_sum fun i _ ↦ (abs_le.mp (hb i U)).2
  have ht' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hc i
  rw [Finset.sum_neg_distrib] at ht'
  change _ ≤ (∑ i, condLogMoment G s β (P i) (H i) (a i) W) -
    boxLogMoment G s β (sourceSum H a) 1
  linarith only [ht, ht']

open Aperanton.WilsonContactHead (raw raw_cont raw_eq)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear)

omit [NeZero M] in
theorem abs_raw (k l : Fin 4) (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → SU2Group) :
    |raw k l x U| ≤ 16 := by
  have h : ∀ A B : SU2Group, |curvBilinear chi A B| ≤ 4 := by
    intro A B
    have hh : ∀ g : SU2Group, |chi g| ≤ 2 := fun g ↦ by
      simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
    unfold curvBilinear
    exact (abs_sub _ _).trans ((add_le_add (hh _) (hh _)).trans (by norm_num))
  rw [raw_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _))).trans ?_
  norm_num

set_option maxHeartbeats 1200000 in
-- Elaborating the signed core observables inside all three integrals is expensive.
/-- In particular the maps i ↦ (1,2) and i ↦ (2,3) may be mixed in any order.
There is no height restriction, no bound on the number of occurrences and
no factor depending on the number of radii. -/
theorem raw_pair_transfer (β : ℝ) (R : ℕ) (z : J → Site4D (cube4 M))
    (k l : J → Fin 4) (Y : J → Finset (Site4D (cube4 M))) (a : J → ℝ) (j : Fin R) (b : ℝ) :
    let ψ := fun i ↦ (raw (k i) (l i) : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ)
    let X := siteRay chi β R z ψ Y a j
    let L := logRay chi β R z ψ Y a j
    ymExpect4D SU2Group chi β (cube4 M) (fun W ↦ ramp b (X W - L W)) ≤
      Real.exp 3 + (Real.exp b * (2 + 8 * (2 * ∑ i, |a i| * ((Y i).card * (16 : ℝ))))) *
        ymExpect4D SU2Group chi β (cube4 M)
          (fun W ↦ max 0 (pairCost (X W) (L W) - 1/32)) := by
  intro ψ X L
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hψ : ∀ i x, Continuous (ψ i x) := fun i x ↦ raw_cont _ _ x
  let B := fun i ↦ |a i| * ((Y i).card * (16 : ℝ))
  have hb : ∀ i U, |a i * coreSum (ψ i) (Y i) U| ≤ B i := by
    intro i U
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold coreSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ ↦ abs_raw (k i) (l i) y U).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hL := logRay_lower hs β R z hψ Y a B hb j
  have hc : Continuous X := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_const.mul
      (((continuous_ballCondExpect SU2Group hs β M (R + j.val) (z i) (hψ i (z i))).2).sub
        continuous_const))
  have hcore : ∀ i, Continuous (coreSum (ψ i) (Y i)) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  have hd : Continuous L :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_condLogMoment hs β (ballLinkPred M (R + j.val) (z i))
        (hcore i) (a i)).sub continuous_const
  let Z := fun W ↦ max 0 (pairCost (X W) (L W) - 1/32)
  have hz : Continuous Z := by
    have he : Continuous (fun W ↦ Real.exp (L W)) := Real.continuous_exp.comp hd
    have hu : Continuous (fun W ↦ Real.exp (L W) - 1) := he.sub continuous_const
    exact continuous_const.max ((((hu.pow 2).add ((hc.sub hu).pow 2)).div
      (continuous_const.add he) (fun W ↦ (add_pos zero_lt_one (Real.exp_pos (L W))).ne')).sub
      continuous_const)
  let H := 2 * ∑ i, B i
  let C := Real.exp b * (2 + 8 * H)
  have hh : 0 ≤ H := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have hm := ymExpect4D_mono SU2Group hs β (cube4 M)
    ((continuous_ramp b).comp (hc.sub hd))
    (show Continuous (fun W ↦ Real.exp 3 + C * Z W) from
      continuous_const.add (continuous_const.mul hz))
    fun W ↦ ramp_le_pairCost b (X W) (L W) H hh (hL W)
  rw [ymExpect4D_add SU2Group hs β (cube4 M) (F := fun _ ↦ Real.exp 3)
    (F' := fun W ↦ C * Z W) continuous_const (continuous_const.mul hz),
    ymExpect4D_const SU2Group hs β (cube4 M), ymExpect4D_const_mul SU2Group chi β (cube4 M)] at hm
  exact hm

open Aperanton.ClayCompleteJaffeWittenTarget4D (orientedPlaqHolonomy4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (icnrParTransSpatialPlaq)

omit [NeZero M] in
theorem raw_shift (k l : Fin 4) (x v : Site4D (cube4 M))
    (U : Link4D (cube4 M) → SU2Group) :
    raw k l (x + v) (shiftConfig v U) = raw k l x U := by
  simp only [raw_eq, icnrParTransSpatialPlaq, orientedPlaqHolonomy4D, shiftSite4D_add,
    shiftConfig_apply]

theorem raw_reads {R : ℕ} {x z : Site4D (cube4 M)} (hx : torusInfDist M z x ≤ R)
    (k l : Fin 4) {U V : Link4D (cube4 M) → SU2Group}
    (he : ∀ e, ballLinkPred M (R + 2) z e → U e = V e) :
    raw k l x U = raw k l x V := by
  have hn : ∀ y : Site4D (cube4 M), ∀ i : Fin 4,
      torusInfDist M z (shiftSite4D y i) ≤ torusInfDist M z y + 1 := fun y i ↦
    (torusInfDist_triangle z y _).trans
      (Nat.add_le_add_left (torusInfDist_shiftSite4D_le_one y i) _)
  have h₀ : ∀ i, U (x, i) = V (x, i) := fun i ↦ he (x, i) (by
    change torusInfDist M z x ≤ R + 2
    omega)
  have h₁ : ∀ i j, U (shiftSite4D x i, j) = V (shiftSite4D x i, j) := fun i j ↦
    he (shiftSite4D x i, j) (by
      change torusInfDist M z (shiftSite4D x i) ≤ R + 2
      have := hn x i
      omega)
  have h₂ : ∀ i j, U (shiftSite4D (shiftSite4D x 0) i, j) =
      V (shiftSite4D (shiftSite4D x 0) i, j) := fun i j ↦
    he (shiftSite4D (shiftSite4D x 0) i, j) (by
      change torusInfDist M z (shiftSite4D (shiftSite4D x 0) i) ≤ R + 2
      have h3 := hn x 0
      have h4 := hn (shiftSite4D x 0) i
      omega)
  simp only [raw_eq, icnrParTransSpatialPlaq, orientedPlaqHolonomy4D, h₀, h₁, h₂]

/-- An explicit ordinary-law price at the first radius. Its log likelihood
uses all signs simultaneously, also in the torus denominator. -/
def terminalPrice (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (z : J → Site4D (cube4 M))
    (k l : J → Fin 4) (a : J → ℝ) (b : ℝ) : ℝ :=
  let ψ := fun i ↦ (raw (k i) (l i) : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ)
  let Y := fun i ↦ coreBoxAt M R (z i)
  let X := siteRay chi β R z ψ Y a ⟨0, hR⟩
  let L := logRay chi β R z ψ Y a ⟨0, hR⟩
  Real.exp 3 + (Real.exp b * (2 + 8 * (2 * ∑ i, |a i| * ((Y i).card * (16 : ℝ))))) *
    ymExpect4D SU2Group chi β (cube4 M)
      (fun W ↦ max 0 (pairCost (X W) (L W) - 1/32))

/-- All signs at strength 32 R / c. The price for any fixed sign is taken
at the innermost radius and uses the actual raw heads with exponent five. -/
theorem electric_cap (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (z : J → Site4D (cube4 M))
    (hsep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (z i) (z j))
    (k l : J → Fin 4) (a : J → ℝ) (b : ℝ) :
    ymExpect4D SU2Group chi β (cube4 M) (fun W ↦ min (Real.exp (rayLoss chi β R z
      (fun i ↦ raw (k i) (l i)) (fun i ↦ coreBoxAt M R (z i)) a W)) (Real.exp b)) ≤
    terminalPrice β hR z k l a b := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  refine (cap_le_inner hs β hR z hsep (ψ := fun i ↦ raw (k i) (l i))
    (fun i ↦ raw_cont _ _) (fun i ↦ raw_shift _ _)
    (fun i ↦ coreBoxAt M R (z i)) ?_ ?_ a b).trans
    (raw_pair_transfer β R z k l (fun i ↦ coreBoxAt M R (z i)) a ⟨0, hR⟩ b)
  · intro i U V he
    unfold coreSum
    refine Finset.sum_congr rfl fun y hy ↦ raw_reads ?_ _ _ he
    have := torusInfDist_le_of_mem_coreBoxAt hy
    omega
  · intro i U V he
    exact raw_reads (by rw [torusInfDist_self]; exact Nat.zero_le _) _ _ he

/-- No energy or tail hypothesis. A single worst deterministic sign vector
for the ordinary expectation controls a common set, its complement and the
joint exponential moment on it. The size of terminalPrice is left explicit. -/
theorem electric_joint (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (hRM : R / 2 < M)
    (z : J → Site4D (cube4 M))
    (hsep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (z i) (z j))
    (k l : J → Fin 4) (c : J → ℝ) (hc : ∀ i, 0 < c i) (b : ℝ) :
    ∃ a : J → ℝ, (∀ i, |a i| = 32 * (R : ℝ) / c i) ∧
      (∀ v : J → ℝ, (∀ i, |v i| = 32 * (R : ℝ) / c i) →
        terminalPrice β hR z k l v b ≤ terminalPrice β hR z k l a b) ∧
      ∃ E : Set (Link4D (cube4 M) → SU2Group), MeasurableSet E ∧
        ymExpect4D SU2Group chi β (cube4 M) (E.indicator fun W ↦
          Real.exp (∑ i, (c i)⁻¹ * (R : ℝ) ^ 5 *
            |annulusCondCentred SU2Group chi β M R (raw (k i) (l i)) (z i) W|)) ≤
          1 / 2 * (2 ^ Fintype.card J * (1 + terminalPrice β hR z k l a b)) ∧
        ymExpect4D SU2Group chi β (cube4 M) (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          2 * (1 / 2 * (2 ^ Fintype.card J * (1 + terminalPrice β hR z k l a b))) *
            (Real.exp b)⁻¹ := by
  classical
  let σ := fun i ↦ 32 * (R : ℝ) / c i
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have heq : ∀ i, σ i = boxTilt (c i) 5 R := by
    intro i
    have hi := hc i
    unfold σ boxTilt
    field_simp
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (boxTilt_nonneg (hc i) 5 R).trans_eq (heq i).symm
  let sgn := fun (A : Finset J) i ↦ if i ∈ A then σ i else -σ i
  obtain ⟨A, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun B ↦ terminalPrice β hR z k l (sgn B) b) Finset.univ_nonempty
  have hmax : ∀ v : J → ℝ, (∀ i, |v i| = σ i) →
      terminalPrice β hR z k l v b ≤ terminalPrice β hR z k l (sgn A) b := by
    intro v hv
    let B := Finset.univ.filter fun i ↦ 0 ≤ v i
    have hv' : sgn B = v := by
      funext i
      unfold sgn B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hv i]
      split
      · exact abs_of_nonneg (by assumption)
      · rw [abs_of_neg (by linarith : v i < 0), neg_neg]
    rw [← hv']
    exact hm B (Finset.mem_univ B)
  refine ⟨sgn A, ?_, hmax, ?_⟩
  · intro i
    unfold sgn
    split
    · exact abs_of_nonneg (hσ0 i)
    · rw [abs_neg, abs_of_nonneg (hσ0 i)]
  · refine annulus_from_capped_rays hs β hR z hsep (ψ := fun i ↦ raw (k i) (l i))
      (fun i ↦ raw_cont _ _) (fun i ↦ raw_shift _ _)
      (fun i ↦ coreBoxAt M R (z i)) ?_ hσ0 ?_ (Real.exp_pos b)
      (fun v hv ↦ (electric_cap β hR z hsep k l v b).trans (hmax v hv))
    · intro i U V h
      unfold coreSum
      refine Finset.sum_congr rfl fun y hy ↦ raw_reads ?_ _ _ h
      have := torusInfDist_le_of_mem_coreBoxAt hy
      omega
    · intro i
      rw [heq]
      exact two_mul_le_boxTilt_mul_card (hc i) 5 hR hRM (z i)

end

end Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D
