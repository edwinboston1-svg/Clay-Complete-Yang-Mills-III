import Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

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
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/- FORGED CONTROL. A false claim that must be rejected: at the second rung of a pyramid the
   second derivative of the free energy of the coarsest field at most 0 at every sharpness
   `a ≥ 0` of the lower rung, the contact term of the lower kernel left out. By the module's
   law the bound is `a * entrySum (X * X)`, and it is 0 at the sharpness zero alone (the
   probe's case). The statement that holds is taken from the module's law first; the false
   claim is then compared with it. -/
example (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a₁ : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (β : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) 0
          (fun U ↦ firstRungWeight L Nff a₁ β U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ 0 := by
  have htrue : ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) 0
          (fun U ↦ firstRungWeight L Nff a₁ β U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ a * entrySum (X.1 * (X.1 * 1)) :=
    neg_log_twoRungCoarseWeight_second_variation_le L Nff (Nf := Nf) (Nc := Nc) a₁ ha β
      ℓ₀ V X t
  exact htrue
