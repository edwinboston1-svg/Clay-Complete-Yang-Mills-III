import Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

/-!
# Probe of the second variation of the integrated slice at every fine weight (known answers)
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
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/- PROBE 1 (the weight 1): the first variation at the weight 1 is the first variation of one
   block step over Wilson's weight (root 978's function), since `1 * kernel = kernel`. -/
example (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ (1 : ℝ) *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t) =
      softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t) := by
  simp only [one_mul]

example (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ (1 : ℝ) *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ))))
      (a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ (1 : ℝ) *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) t :=
  hasDerivAt_log_weighted_stapled_oneParam L a β continuous_const (fun _ ↦ one_pos) ℓ₀ V X t

/- PROBE 2 (the coupling zero): Wilson's mean of the constant 3 at the coupling 0 is the Haar
   integral of 3, which is 3. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) :
    ymExpect4D G s 0 N (fun _ ↦ (3 : ℝ)) = 3 := by
  rw [ymExpect4D_zero_eq_integral]
  simp

/- PROBE 3 (the lower kernel off): at the sharpness 0 of the lower rung the second derivative
   of the free energy of the coarsest field of a two-rung pyramid is at most 0, at every
   sharpness of the upper rung and every coupling. -/
example (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a₁ β : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -((0 : ℝ) * softFibreMean (carrierRange L) (matrixPlaq L) 0
          (fun U ↦ firstRungWeight L Nff a₁ β U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) 0 U
              (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ 0 := by
  obtain ⟨D, hD, hle⟩ := neg_log_twoRungCoarseWeight_second_variation_le L Nff (Nf := Nf)
    (Nc := Nc) a₁ (le_refl (0 : ℝ)) β ℓ₀ V X t
  exact ⟨D, hD, by simpa using hle⟩

/- PROBE 4 (the weight of the coarsest field is positive, so its logarithm is the free
   energy's): at every sharpness and coupling. -/
example (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a₁ a β : ℝ)
    (V : Link4D Nc → carrierRange L) :
    Real.exp (Real.log (twoRungCoarseWeight L Nff (Nf := Nf) a₁ a β V)) =
      twoRungCoarseWeight L Nff (Nf := Nf) a₁ a β V :=
  Real.exp_log (twoRungCoarseWeight_pos L Nff a₁ a β V)
