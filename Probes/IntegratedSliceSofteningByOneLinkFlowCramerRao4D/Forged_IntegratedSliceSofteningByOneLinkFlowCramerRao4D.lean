import Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul)
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/- FORGED CONTROL. A false claim that must be rejected: the square of the fibre mean of the
   derivative of an observable along the flow claimed to be at most the fibre variance of the
   observable, the fibre mean of the square of the score left out. By the module's law the
   bound is the variance TIMES the mean of the square of the score; the two agree only where
   that mean is `1`, and at the score `0` (the probe's case) the law gives the mean `0` of the
   derivative while the claim gives no more than the variance. The statement that holds is
   taken from the module's law first; the false claim is then compared with it. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (e : Link4D N) (γ : ℝ → G) (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    {κ p S : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hp : Continuous p) (hS : Continuous S) (dw dp : ℝ → (Link4D N → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hdw : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D s β (linkRightMul e (γ τ) U) * κ (linkRightMul e (γ τ) U))
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ p (linkRightMul e (γ τ) U)) (dp σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D s β U * κ U * S U) :
    softFibreMean G s β κ (dp 0) ^ 2 ≤ softFibreVar G s β κ p := by
  have htrue := softFibreMean_flowDeriv_sq_le_var_mul_scoreSq hs β e γ hγ hγ0 hκ hκpos hp hS
    dw dp hdw_c hdp_c hdw hdp hscore
  exact htrue
