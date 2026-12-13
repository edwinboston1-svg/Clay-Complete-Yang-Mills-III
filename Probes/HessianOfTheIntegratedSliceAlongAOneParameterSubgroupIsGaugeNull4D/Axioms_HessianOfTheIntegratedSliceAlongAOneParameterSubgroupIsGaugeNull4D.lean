import Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D

/- KNOWN ANSWERS. -/

/-- The affine rule on the real line: with the square as the function and twice the point as
    its derivative function, `τ ↦ (x + (b + c τ))²` has at `t` the derivative
    `c (2 (x + (b + c t)))`. -/
theorem probe_affine_square (x b c t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ (Multiplicative.toAdd
        (Multiplicative.ofAdd x * (MonoidHom.id (Multiplicative ℝ))
          (Multiplicative.ofAdd (b + c * τ)))) ^ 2)
      (c * (2 * Multiplicative.toAdd
        (Multiplicative.ofAdd x * (MonoidHom.id (Multiplicative ℝ))
          (Multiplicative.ofAdd (b + c * t))))) t :=
  hasDerivAt_mul_oneParam (G := Multiplicative ℝ) (MonoidHom.id (Multiplicative ℝ))
    (r := fun g ↦ (Multiplicative.toAdd g) ^ 2) (r' := fun g ↦ 2 * Multiplicative.toAdd g)
    (fun g ↦ by
      have h1 := (hasDerivAt_id' (0 : ℝ)).const_add (Multiplicative.toAdd g)
      have h2 := h1.mul h1
      have hfun : (fun ε : ℝ ↦ (Multiplicative.toAdd g + ε) ^ 2) =
          fun ε ↦ (Multiplicative.toAdd g + ε) * (Multiplicative.toAdd g + ε) := by
        funext ε
        ring
      change HasDerivAt (fun ε : ℝ ↦ (Multiplicative.toAdd g + ε) ^ 2)
        (2 * Multiplicative.toAdd g) 0
      rw [hfun]
      exact h2.congr_deriv (by ring))
    (Multiplicative.ofAdd x) b c t

/-- With the zero weights the weighted force is zero. -/
theorem probe_weightedForce_zero_weights {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (r : G → ℝ) (a : ℝ) (φ : Multiplicative ℝ →* G)
    (A B : Link4D Nc → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    weightedForce r a φ A B (fun _ ↦ 0) τ U = 0 := by
  simp [weightedForce]

/-- The gauge-null law on the matrix range of a simple group, at an instance of its
    statement: every group of the target, every doubled pair of boxes, every vector of the
    tangent space. -/
theorem probe_simpleGroup_gaugeNull {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L)
    (lam : Site4D Nc → ℝ) (B : Link4D Nc → ℝ) :
    hessForm (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)
      (fun ℓ ↦ lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) B = 0 :=
  hessForm_gradient_left_simpleGroup L hNf a β X lam B

#print axioms hasDerivAt_mul_oneParam
#print axioms hasDerivAt_stapledLinkAct_oneParam
#print axioms continuous_stapledLinkAct_fineField
#print axioms abs_stapledLinkAct_le
#print axioms exists_abs_le_of_continuous
#print axioms linkKerRatio_eq_exp_sub
#print axioms unitKerRatio_eq_exp_sum
#print axioms stapledBlockKer_eq_unit_mul_exp_sum
#print axioms weightedForce_zero_zero
#print axioms rayExp_zero_zero
#print axioms hasDerivAt_rayExp
#print axioms hasDerivAt_weightedForce
#print axioms continuous_rayExp
#print axioms continuous_weightedForce
#print axioms continuous_forceSum
#print axioms abs_rayExp_le
#print axioms abs_weightedForce_le
#print axioms stapledBlockKer_oneParamField_ray
#print axioms ymExpect4D_stapledBlockKer_mul_gradientForce_eq_zero
#print axioms unitWeight_ray_zero
#print axioms hessForm_gradient_left
#print axioms hasDerivAt_neg_log_ymExpect4D_ray
#print axioms hasDerivAt_ray_force_mean
#print axioms simpleGroupOneParamRegular
#print axioms hessForm_gradient_left_simpleGroup
#print axioms hasDerivAt_ray_force_mean_simpleGroup
#print axioms probe_affine_square
#print axioms probe_weightedForce_zero_weights
#print axioms probe_simpleGroup_gaugeNull
