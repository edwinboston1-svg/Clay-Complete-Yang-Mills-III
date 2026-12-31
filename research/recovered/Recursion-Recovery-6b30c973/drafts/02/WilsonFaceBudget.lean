import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D

/- Review source outside the root list. The exponent uses half the trace
   deficit. This is the direct bound from root 1690, before the stronger
   closed-unit-tile argument in the paper. -/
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

#print axioms Aperanton.WilsonFaceBudget.weighted_faces
#print axioms Aperanton.WilsonFaceBudget.single_staple
