import Aperanton.NestedBallConditionalTowerLaw4D
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

/-!
One step of the ordered calibration for annulus means.
T is an exterior weight. For normalized ratios one takes T equal to
the current weight divided by the positive outer conditional moment.
This is a local identity. It supplies no bound on the remaining pressure.
-/
set_option autoImplicit false
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.NestedBallConditionalTowerLaw4D

namespace Aperanton.OrderedWilsonAnnulusCalibration4D

/-- Replacing one outer conditional moment by an affine mixture with
the next inner one preserves the integral against any exterior weight. -/
theorem one_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r R : ℕ} [NeZero M] (hr : r ≤ R) (z : Site4D (cube4 M))
    {T Φ : (Link4D (cube4 M) → G) → ℝ} (hT : Continuous T) (hΦ : Continuous Φ)
    (hext : ∀ U V : Link4D (cube4 M) → G,
      (∀ e, ¬ ballLinkPred M R z e → U e = V e) → T U = T V) (p : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦
      (1 - p) * (T U * ballCondExpect G s β M R z Φ U) +
      p * (T U * ballCondExpect G s β M r z Φ U)) =
    ymExpect4D G s β (cube4 M) (fun U ↦ T U * ballCondExpect G s β M R z Φ U) := by
  have hc := (continuous_ballCondExpect G hs β M r z hΦ).2
  have hd := (continuous_ballCondExpect G hs β M R z hΦ).2
  have h := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R) z hT hc hext
  simp only [ballCondExpect_tower G hs β hr z hΦ] at h
  rw [ymExpect4D_add G hs β (cube4 M) (continuous_const.mul (hT.mul hd))
    (continuous_const.mul (hT.mul hc)), ymExpect4D_const_mul G s β (cube4 M),
    ymExpect4D_const_mul G s β (cube4 M), h]
  ring

/-- The improvement over geometric interpolation is nonnegative at each step. -/
theorem affine_gain {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (d : ℝ) :
    p * d ≤ Real.log ((1 - p) + p * Real.exp d) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ d)
    (sub_nonneg.mpr hp') hp (show (1 - p) + p = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h

/-- Reversing the last two observations changes the calibrated value
even though the product of the three readings is the same. -/
theorem order_witness :
    (1 / 3 + 2 / 3 * (2 : ℚ)) * (2 / 3 + 1 / 3 * ((1 / 2) / 2)) = 5 / 4 ∧
    (1 / 3 + 2 / 3 * (1 / 2 : ℚ)) * (2 / 3 + 1 / 3 * (2 / (1 / 2))) = 4 / 3 ∧
    (5 / 4 : ℚ) < 4 / 3 := by
  norm_num

end Aperanton.OrderedWilsonAnnulusCalibration4D

#print axioms Aperanton.OrderedWilsonAnnulusCalibration4D.one_step
#print axioms Aperanton.OrderedWilsonAnnulusCalibration4D.affine_gain
#print axioms Aperanton.OrderedWilsonAnnulusCalibration4D.order_witness
