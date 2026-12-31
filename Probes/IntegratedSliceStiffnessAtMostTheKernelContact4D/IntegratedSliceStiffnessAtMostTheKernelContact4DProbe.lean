import Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

/-!
# Probe of the contact bound of the integrated slice (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

/- PROBE 1 (the function 0): its fibre mean is 0. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) :
    |softFibreMean G s β κ (fun _ ↦ 0)| ≤ 0 :=
  abs_softFibreMean_le hs β hκ hκpos continuous_const (fun _ ↦ by simp)

/- PROBE 2 (the sharpness zero, at the desk): the function differentiated is the constant 0,
   whose derivative is 0. -/
example (f : ℝ → ℝ) (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ -((0 : ℝ) * f τ)) 0 t := by
  simpa using hasDerivAt_const t (0 : ℝ)

/- PROBE 3 (the sharpness zero, through the contact bound): the second derivative is at most
   0, the answer of probe 2. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (β : ℝ) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -((0 : ℝ) * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) 0 U
            (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ 0 :=
  neg_log_coarse_stapled_second_variation_le_zero_sharpness L β ℓ₀ V X t
