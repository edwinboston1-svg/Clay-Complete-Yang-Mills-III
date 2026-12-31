import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D

/- Review source outside the root list. The weighted paths use half the
   trace deficit. Section 1 of the paper supplies the pressure hypothesis
   on cubic tori. The closed-tile argument of Section 10 is separate. -/
set_option autoImplicit false
namespace Aperanton.WilsonFaceBudget
open MeasureTheory Filter Topology
open LatticeGaugeModel4D Klitys ClayYangMillsDefs
open WilsonTimeSymmetries4D ContinuumRungBridge4D
open CentreFluxSwapSplit4D MonopoleFreeOpenCylinder4D WeakCouplingFloor4D
open PlaquetteChessboard4D PlaquetteLargeFieldRate4D
open EvenSideChessboard4D EvenBoxPlaquetteChessboard4D
open PlaquetteArrangementChessboardJointBound4D PlaquetteSetJointLargeFieldBound4D
open PlaquetteClassJointLargeFieldBound4D PlaquetteSetLargeFieldBoundAllClasses4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
noncomputable section

local notation "G" => SU2Group
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {β : ℝ}

/-- The source charge is the unhalved trace deficit.
    A tangent at the proposed log budget avoids differentiating a partition function. -/
theorem mean_charge_of_exp (a C : ℝ)
    (h : ymExpect4D G chi β N (fun U ↦ Real.exp (a * charge Finset.univ U)) ≤ Real.exp C) :
    a * ymExpect4D G chi β N (charge Finset.univ) ≤ C := by
  have hc : Continuous chi := continuous_charPlaq G su2FundRep
  have hq : Continuous (fun U : Link4D N → G ↦ a * charge Finset.univ U) :=
    continuous_const.mul (charge_cont Finset.univ)
  have ht : ymExpect4D G chi β N (fun U ↦ a * charge Finset.univ U + (1 - C)) ≤
      ymExpect4D G chi β N (fun U ↦ (Real.exp C)⁻¹ * Real.exp (a * charge Finset.univ U)) := by
    refine ymExpect4D_mono G hc β N (hq.add continuous_const)
      (continuous_const.mul (Real.continuous_exp.comp hq)) ?_
    intro U
    rw [← div_eq_inv_mul, ← Real.exp_sub]
    linarith only [Real.add_one_le_exp (a * charge Finset.univ U - C)]
  have hh : ymExpect4D G chi β N (fun U ↦ a * charge Finset.univ U + (1 - C)) ≤ 1 := by
    refine ht.trans ?_
    rw [ymExpect4D_const_mul, inv_mul_le_iff₀ (Real.exp_pos C), mul_one]
    exact h
  rw [ymExpect4D_add G hc β N hq continuous_const,
    ymExpect4D_const_mul G chi β N a (charge Finset.univ),
    ymExpect4D_const G hc β N (1 - C)] at hh
  linarith only [hh]

/-- Unconditional fallback using the existing half-coupling theorem of root 1690. -/
theorem mean_charge_half (ht : 0 ≤ β) (hside : β ≤ N 3) :
    β / 2 * ymExpect4D G chi β N (charge Finset.univ) ≤
      Fintype.card (Site4D N) * siteCost :=
  mean_charge_of_exp _ _ (full_moment ht hside)

/-- Conditional use of (3d). The pressure comparison itself remains a paper result.
    The rate 29/40 multiplies charge, so the rate on D is 29/20. -/
theorem mean_deficit_of_pressure
    (hp : Aperanton.SignedWilson.loss
            Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D.su2F N β -
          Aperanton.SignedWilson.loss
            Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D.su2F N
              (11 / 40 * β) ≤ 11561 / 1000 * Fintype.card (Site4D N)) :
    β * (ymExpect4D G chi β N (charge Finset.univ) / 2) ≤
      (1329 / 1000) * (6 * Fintype.card (Site4D N)) := by
  have h := mean_charge_of_exp (N := N) (β := β) (29 / 40 * β)
    (11561 / 1000 * Fintype.card (Site4D N)) (by
      rw [exponential_tilt, Real.exp_le_exp, show β - 29 / 40 * β = 11 / 40 * β by ring]
      exact hp)
  have hv : (0 : ℝ) ≤ Fintype.card (Site4D N) := by positivity
  linarith only [h, hv]

/-- Incidences are folded into b before the test. The set P has no repeats. -/
theorem weighted_faces (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ N i) (P : Finset (Plaquette4D N))
    (b : Plaquette4D N → ℝ) (t : ℝ) (hb : ∀ p ∈ P, 24 * t * b p ≤ β) :
    ymExpect4D G chi β N (fun U ↦ Real.exp (t * ∑ p ∈ P, b p * (deficit p U / 2))) ≤
      Real.exp (siteCost / 6) ^ P.card := by
  have hc : Continuous chi := continuous_charPlaq G su2FundRep
  have hw : Continuous (fun U ↦ Real.exp (t * ∑ p ∈ P, b p * (deficit p U / 2))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum P ?_))
    exact fun p _ ↦ continuous_const.mul ((deficit_cont p).div_const 2)
  have hq : Continuous (fun U ↦ Real.exp (β / 48 * charge P U)) :=
    Real.continuous_exp.comp (continuous_const.mul (charge_cont P))
  refine le_trans (ymExpect4D_mono G hc β N hw hq ?_) (joint_moment n hN n' hn' ht hside P)
  intro U
  apply Real.exp_le_exp.mpr
  unfold charge
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  linarith only [mul_le_mul_of_nonneg_right (hb p hp) (deficit_nonneg p U)]

/-- Maximum load 7/6 gives 1/28 at the normalization of joint_moment. -/
theorem single_staple (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ N i) (P : Finset (Plaquette4D N))
    (b : Plaquette4D N → ℝ) (hb : ∀ p ∈ P, b p ≤ 7 / 6)
    (v : (Link4D N → G) → ℝ) (hv : Continuous v)
    (hpath : ∀ U, v U ≤ ∑ p ∈ P, b p * (deficit p U / 2)) :
    ymExpect4D G chi β N (fun U ↦ Real.exp (β / 28 * v U)) ≤
      Real.exp (siteCost / 6) ^ P.card := by
  have hc : Continuous chi := continuous_charPlaq G su2FundRep
  have hp : ∀ p ∈ P, 24 * (β / 28) * b p ≤ β := by
    intro p h
    linarith only [mul_le_mul_of_nonneg_left (hb p h) ht]
  refine le_trans ?_ (weighted_faces n hN n' hn' ht hside P b (β / 28) hp)
  have hw : Continuous (fun U ↦ Real.exp (β / 28 * ∑ p ∈ P, b p * (deficit p U / 2))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum P ?_))
    exact fun p _ ↦ continuous_const.mul ((deficit_cont p).div_const 2)
  exact ymExpect4D_mono G hc β N (Real.continuous_exp.comp (continuous_const.mul hv)) hw
    fun U ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hpath U) (by positivity))
end
end Aperanton.WilsonFaceBudget

#print axioms Aperanton.WilsonFaceBudget.mean_charge_of_exp
#print axioms Aperanton.WilsonFaceBudget.mean_charge_half
#print axioms Aperanton.WilsonFaceBudget.mean_deficit_of_pressure
#print axioms Aperanton.WilsonFaceBudget.weighted_faces
#print axioms Aperanton.WilsonFaceBudget.single_staple
