import Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

/-!
# Probe of the Cramér-Rao bound of the fibre variance from a flow of one link (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul)
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/- PROBE 1 (a weight that the flow does not move): with the score `0` the derivative of an
   observable along the flow has the fibre mean `0` (the invariance of the Haar measure under
   the right multiplication of one link). -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (e : Link4D N) (γ : ℝ → G) (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    {κ p : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hp : Continuous p) (dw dp : ℝ → (Link4D N → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hdw : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D s β (linkRightMul e (γ τ) U) * κ (linkRightMul e (γ τ) U))
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ p (linkRightMul e (γ τ) U)) (dp σ U) σ)
    (hscore0 : ∀ U, dw 0 U = wilsonBoltzmann4D s β U * κ U * (0 : ℝ)) :
    softFibreMean G s β κ (dp 0) = 0 := by
  have h := softFibreMean_flowDeriv_sq_le_var_mul_scoreSq hs β e γ hγ hγ0 hκ hκpos hp
    (S := fun _ ↦ 0) continuous_const dw dp hdw_c hdp_c hdw hdp hscore0
  have hz : softFibreMean G s β κ (fun _ : Link4D N → G ↦ (0 : ℝ) ^ 2) = 0 := by
    unfold softFibreMean
    have e0 : (fun U : Link4D N → G ↦ κ U * (0 : ℝ) ^ 2) = fun _ ↦ 0 := by
      funext U
      ring
    rw [e0, WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0, zero_div]
  rw [hz, mul_zero] at h
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))

/- PROBE 2 (the Cauchy-Schwarz inequality against the constant `1`): the square of a fibre
   mean is at most the fibre mean of the square times the fibre mean of `1 ^ 2`. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hF : Continuous F) :
    softFibreMean G s β κ (fun U ↦ F U * 1) ^ 2 ≤
      softFibreMean G s β κ (fun U ↦ F U ^ 2) *
        softFibreMean G s β κ (fun _ ↦ (1 : ℝ) ^ 2) :=
  softFibreMean_cauchy_schwarz hs β hκ hκpos hF (H := fun _ ↦ 1) continuous_const
