/-
  Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
  The two variations of the free energy of an integrated slice in one coarse link, at EVERY
  fine weight: Wilson's weight times any continuous positive function of the fine field. The
  second variation is `a` times a fibre mean plus `a²` times a fibre variance of the kernel's
  own pairing, and it is at most the kernel's contact term. With the fine weight the coarse
  weight of a first rung it is the statement of the second rung of a pyramid.
-/
import Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

set_option linter.style.header false

/-!
# The second variation of the integrated slice at every fine weight

## What it binds

Wilson's mean `ymExpect4D` of a fine box at the coupling `β`, a continuous positive weight
`ω` of the fine field, the stapled kernel `stapledBlockKer` of sharpness `a` to a coarse box,
the curve `coarseCurve` that moves one coarse link along `V(ℓ₀) · exp(t X)`, the fibre mean
`softFibreMean`, the fibre variance `softFibreVar`, the fibre pairing `stapledFibrePair`, and
the coarse weight `coarseBoltzmann4D` of a block step.

## What the module proves

* `ISV1` (`hasDerivAt_log_weighted_stapled_oneParam`). THE FIRST VARIATION AT EVERY FINE
  WEIGHT. For `ω` continuous and positive: the logarithm of
  `ymExpect4D β (ω · kernel(·, V_τ))` along the curve has the derivative `a` times the fibre
  mean, under the weight `ω · kernel`, of the pairing with `X`.
* `ISV2` (`hasDerivAt_weighted_stapled_first_variation_oneParam`). THE SECOND VARIATION. The
  derivative of that first variation is `a` times the fibre mean of the pairing with `X²`
  plus `a²` times the fibre variance of the pairing with `X`.
* `ISV3` (`neg_log_weighted_stapled_second_variation_le`). THE CONTACT BOUND AT EVERY FINE
  WEIGHT. For `0 ≤ a` the second derivative of the free energy `- log` along the curve is at
  most `a * entrySum (X * X)`.
* `ISV4` (`firstRungWeight`, `twoRungCoarseWeight`, `twoRungCoarseWeight_eq_ymExpect4D`,
  `twoRungCoarseWeight_pos`, `hasDerivAt_log_twoRungCoarseWeight_oneParam`,
  `neg_log_twoRungCoarseWeight_second_variation_le`). THE SECOND RUNG OF A PYRAMID. Three
  boxes: the finest with Wilson's weight at `β`, a middle box, a coarsest box. The weight of
  the coarsest field is the Haar integral over the middle field of the lower kernel (sharpness
  `a`) times the coarse weight of the upper rung (sharpness `a₁`). Its logarithm along the
  curve has the first variation of `ISV1` and the second variation of `ISV2` with the upper
  rung's coarse weight as `ω`; for `0 ≤ a` the second derivative of its free energy in a
  coarsest link is at most `a * entrySum (X * X)`, at every `a₁` and every `β`.
* `ymExpect4D_zero_eq_integral`: at the coupling `0` Wilson's mean is the Haar integral.
* `ISV5` (`stapledLinkDeficit`, `matrixPlaq_le_repDim`, `stapledLinkDeficit_nonneg`,
  `stapledLinkAct_eq_mul_sub_stapledLinkDeficit`, `continuous_stapledLinkDeficit`,
  `continuous_stapledLinkDeficit_left`, `continuous_stapledLinkDeficit_right`). THE
  MISALIGNMENT OF THE STAPLED PATHS OF ONE COARSE LINK at a link value `v`: the mean over the
  192 stapled paths of `d - Re tr (hol⁻¹ v)`. It is nonnegative, the kernel's action of the
  link is `a (d - misalignment)`, and it is continuous in the fine field and the link value
  together. Added 2026-12-09 as THE ONE DEFINITION of this quantity: the module of the
  adjoint softening (`GlobalConjugationSchurAdjointSofteningAndBandS24D`) reads it at
  `v = V ℓ₀`, and the single-link Haar identities read it as a function of `v`.

## How it meets the other roots

Root 978 is the case `ω = 1`. In both variations the pairing is the kernel's
(`stapledFibrePair` reads the stapled paths of the coarse link and the coarse link); the fine
weight enters through the law under which the mean and the variance are taken, and through
nothing else. So at the second rung the plaquette term of Wilson's weight is read by the
first rung's coarse weight alone: the formula of the second rung carries no plaquette term.
This is the lattice statement under the bed of Task X1-c of the plan of the seven statements
(the softening by the kernel at every rung), and the first lemma of part (d1) on a rung
below the finest one. The count read from root 961 stays seven.

## Its strength

`ISV1` and `ISV2` take `ω` continuous and positive and nothing else; `ISV3` and the bound of
`ISV4` add `0 ≤ a`. The statements are on variations of ONE coarse link.

## The domain of the theorems

Every compact connected simple Lie group in the range of its carrier, every boxes with
nonzero sides, every coupling, every sharpness (the bounds at `0 ≤ a`), every continuous
positive `ω`, every coarse field, every coarse link, every direction of the tangent space of
the range, every time `t`.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- At the coupling `0` Wilson's mean is the Haar integral. -/
theorem ymExpect4D_zero_eq_integral {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s 0 N F = ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]

/-- The weighted kernel along the curve is the weighted rest times the exponential of `a`
    times the pairing with the identity. -/
theorem weighted_stapledBlockKer_coarseCurve
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (ω : (Link4D Nf → carrierRange L) → ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    (fun U : Link4D Nf → carrierRange L ↦ ω U *
        stapledBlockKer (carrierRange L) (matrixPlaq L) a U (coarseCurve L ℓ₀ V X t)) =
      fun U ↦ (ω U * stapledBlockRest (carrierRange L) (matrixPlaq L) a ℓ₀ V U) *
        Real.exp (a * stapledFibrePair L ℓ₀ V X 1 t U) := by
  funext U
  rw [congrFun (stapledBlockKer_coarseCurve L (Nf := Nf) a ℓ₀ V X t) U, mul_assoc]

/-- **`ISV1` (`hasDerivAt_log_weighted_stapled_oneParam`).** THE FIRST VARIATION AT EVERY FINE
    WEIGHT: for `ω` continuous and positive, the logarithm of Wilson's mean of `ω` times the
    kernel along the curve has the derivative `a` times the fibre mean of the pairing with
    `X`. -/
theorem hasDerivAt_log_weighted_stapled_oneParam
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ))))
      (a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) t := by
  have hs := continuous_matrixPlaq L
  have hκ : Continuous fun U : Link4D Nf → carrierRange L ↦
      ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    hω.mul (continuous_stapledBlockRest (Nf := Nf) hs a ℓ₀ V)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockRest_pos (Nf := Nf) hs a ℓ₀ V U)
  have h := hasDerivAt_log_fibreWeight hs β a hκ hκpos
    (f := stapledFibrePair L (Nf := Nf) ℓ₀ V X 1)
    (f1 := stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1))
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ)
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X 1 τ U)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * 1) τ U)
    (fun τ U ↦ hasDerivAt_stapledFibrePair L ℓ₀ V X 1 τ U) t
  have hfun : (fun τ : ℝ ↦ Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ)))) =
      fun τ : ℝ ↦ Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ (ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U) *
          Real.exp (a * stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ U))) := by
    funext τ
    rw [weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X τ]
  rw [hfun, weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X t]
  exact h

/-- **`ISV2` (`hasDerivAt_weighted_stapled_first_variation_oneParam`).** THE SECOND VARIATION
    AT EVERY FINE WEIGHT: the first variation has the derivative `a` times the fibre mean of
    the pairing with `X²` plus `a²` times the fibre variance of the pairing with `X`. -/
theorem hasDerivAt_weighted_stapled_first_variation_oneParam
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))
      (a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X t))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t) +
        a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X t))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) t := by
  have hs := continuous_matrixPlaq L
  have hκ : Continuous fun U : Link4D Nf → carrierRange L ↦
      ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    hω.mul (continuous_stapledBlockRest (Nf := Nf) hs a ℓ₀ V)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockRest_pos (Nf := Nf) hs a ℓ₀ V U)
  have h := hasDerivAt_softFibreMean hs β a hκ hκpos
    (f := stapledFibrePair L (Nf := Nf) ℓ₀ V X 1)
    (f1 := stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1))
    (f2 := stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)))
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ)
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) τ)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X 1 τ U)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * 1) τ U)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * (X.1 * 1)) τ U)
    (fun τ U ↦ hasDerivAt_stapledFibrePair L ℓ₀ V X 1 τ U)
    (fun τ U ↦ hasDerivAt_stapledFibrePair L ℓ₀ V X (X.1 * 1) τ U) t
  have hfun : (fun τ : ℝ ↦ a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)) =
      fun τ : ℝ ↦ a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ (ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U) *
          Real.exp (a * stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ U))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ) := by
    funext τ
    rw [weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X τ]
  rw [hfun, weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X t]
  exact h

/-- **`ISV3` (`neg_log_weighted_stapled_second_variation_le`).** THE CONTACT BOUND AT EVERY
    FINE WEIGHT: for `0 ≤ a` and `ω` continuous and positive, the second derivative of the
    free energy along the curve that moves one coarse link in the direction `X` is at most
    `a * entrySum (X * X)`. -/
theorem neg_log_weighted_stapled_second_variation_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 ≤ a)
    (β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ a * entrySum (X.1 * (X.1 * 1)) := by
  have hs := continuous_matrixPlaq L
  have hκc : Continuous (fun U : Link4D Nf → carrierRange L ↦ ω U *
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t)) :=
    hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a _)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t) := fun U ↦
    mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U _)
  have hvar := softFibreVar_nonneg hs β hκc hκpos
    (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)
  have hmean := abs_softFibreMean_le hs β hκc hκpos
    (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t)
    (fun U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * (X.1 * 1)) t U)
  refine ⟨_, (hasDerivAt_weighted_stapled_first_variation_oneParam L (Nf := Nf) (Nc := Nc)
    a β hω hωpos ℓ₀ V X t).neg, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hmean).1 ha
  have h2 := mul_nonneg (sq_nonneg a) hvar
  linarith [h1, h2]

/-! ## The second rung of a pyramid -/

/-- The coarse weight of the upper rung (sharpness `a₁`, Wilson's weight at `β` on the finest
    box `Nff`) as a function of the middle field. -/
def firstRungWeight (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ)
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] (a₁ β : ℝ)
    (U : Link4D Nf → carrierRange L) : ℝ :=
  coarseBoltzmann4D (carrierRange L)
    (stapledBlockKer (carrierRange L) (Nf := Nff) (Nc := Nf) (matrixPlaq L) a₁)
    (matrixPlaq L) β U

theorem continuous_firstRungWeight (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ)
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] (a₁ β : ℝ) :
    Continuous (firstRungWeight L Nff (Nf := Nf) a₁ β) :=
  PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D (carrierRange L)
    (continuous_stapledBlockKer (carrierRange L) (Nf := Nff) (Nc := Nf)
      (continuous_matrixPlaq L) a₁) (continuous_matrixPlaq L) β

theorem firstRungWeight_pos (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ)
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] (a₁ β : ℝ)
    (U : Link4D Nf → carrierRange L) : 0 < firstRungWeight L Nff a₁ β U :=
  coarseBoltzmann4D_stapled_pos (carrierRange L) (continuous_matrixPlaq L) a₁ β U

/-- The weight of the coarsest field of a two-rung pyramid: the Haar integral over the middle
    field of the lower kernel (sharpness `a`) times the coarse weight of the upper rung. -/
def twoRungCoarseWeight (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a₁ a β : ℝ) (V : Link4D Nc → carrierRange L) : ℝ :=
  ∫ U : Link4D Nf → carrierRange L, firstRungWeight L Nff a₁ β U *
    stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V
      ∂(linkHaar4D (carrierRange L) Nf)

theorem twoRungCoarseWeight_eq_ymExpect4D (L : IsCompactConnectedSimpleLieGroup G)
    (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a₁ a β : ℝ) (V : Link4D Nc → carrierRange L) :
    twoRungCoarseWeight L Nff (Nf := Nf) a₁ a β V =
      ymExpect4D (carrierRange L) (matrixPlaq L) 0 Nf
        (fun U ↦ firstRungWeight L Nff a₁ β U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) :=
  (ymExpect4D_zero_eq_integral (matrixPlaq L) _).symm

theorem twoRungCoarseWeight_pos (L : IsCompactConnectedSimpleLieGroup G)
    (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a₁ a β : ℝ) (V : Link4D Nc → carrierRange L) :
    0 < twoRungCoarseWeight L Nff (Nf := Nf) a₁ a β V := by
  have hs := continuous_matrixPlaq L
  unfold twoRungCoarseWeight
  exact integral_linkHaar4D_pos
    ((continuous_firstRungWeight L Nff (Nf := Nf) a₁ β).mul
      (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V))
    (fun U ↦ mul_pos (firstRungWeight_pos L Nff a₁ β U)
      (stapledBlockKer_pos (carrierRange L) hs a U V))

/-- **`ISV4` (`hasDerivAt_log_twoRungCoarseWeight_oneParam`).** THE FIRST VARIATION OF THE
    SECOND RUNG: the logarithm of the weight of the coarsest field of a two-rung pyramid,
    along the curve that moves one coarsest link, has the derivative `a` times the mean,
    under the law of the middle field, of the pairing with `X`. -/
theorem hasDerivAt_log_twoRungCoarseWeight_oneParam
    (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a₁ a β : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (twoRungCoarseWeight L Nff (Nf := Nf) a₁ a β
        (coarseCurve L ℓ₀ V X τ)))
      (a * softFibreMean (carrierRange L) (matrixPlaq L) 0
        (fun U ↦ firstRungWeight L Nff a₁ β U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) t := by
  have h := hasDerivAt_log_weighted_stapled_oneParam L (Nf := Nf) (Nc := Nc) a 0
    (continuous_firstRungWeight L Nff (Nf := Nf) a₁ β) (firstRungWeight_pos L Nff a₁ β)
    ℓ₀ V X t
  have hfun : (fun τ : ℝ ↦ Real.log (twoRungCoarseWeight L Nff (Nf := Nf) a₁ a β
        (coarseCurve L ℓ₀ V X τ))) =
      fun τ : ℝ ↦ Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) 0 Nf
        (fun U ↦ firstRungWeight L Nff a₁ β U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ))) := by
    funext τ
    rw [twoRungCoarseWeight_eq_ymExpect4D]
  rw [hfun]
  exact h

/-- **`ISV4` (`neg_log_twoRungCoarseWeight_second_variation_le`).** THE CONTACT BOUND OF THE
    SECOND RUNG: for `0 ≤ a`, the second derivative of the free energy of the coarsest field
    of a two-rung pyramid in one coarsest link is at most `a * entrySum (X * X)`, at every
    sharpness `a₁` of the upper rung and every coupling `β` of the finest box. -/
theorem neg_log_twoRungCoarseWeight_second_variation_le
    (L : IsCompactConnectedSimpleLieGroup G) (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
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
      D ≤ a * entrySum (X.1 * (X.1 * 1)) :=
  neg_log_weighted_stapled_second_variation_le L (Nf := Nf) (Nc := Nc) ha 0
    (continuous_firstRungWeight L Nff (Nf := Nf) a₁ β) (firstRungWeight_pos L Nff a₁ β)
    ℓ₀ V X t

/-! ## The misalignment of the stapled paths of one coarse link -/

/-- The plaquette function of the range is at most the dimension of the representation. -/
theorem matrixPlaq_le_repDim (L : IsCompactConnectedSimpleLieGroup G) (H : carrierRange L) :
    matrixPlaq L H ≤ (L.repDim : ℝ) := by
  change (Matrix.trace H.1.1).re ≤ (L.repDim : ℝ)
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  calc ∑ i : Fin L.repDim, (H.1.1 i i).re
      ≤ ∑ _i : Fin L.repDim, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (H.1.1 i i).re ≤ |(H.1.1 i i).re| := le_abs_self _
        have h2 : |(H.1.1 i i).re| ≤ ‖H.1.1 i i‖ := Complex.abs_re_le_norm _
        have h3 : ‖H.1.1 i i‖ ≤ 1 := entry_norm_bound_of_unitary H.1.2 i i
        linarith
    _ = (L.repDim : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **`ISV5` (`stapledLinkDeficit`).** THE MISALIGNMENT OF THE STAPLED PATHS OF ONE COARSE LINK
    at the link value `v`: the mean, over the eight wires and the 24 orders, of
    `d - Re tr (hol⁻¹ v)`, `d` the dimension of the representation. The kernel's action of
    the link is `a (d - stapledLinkDeficit)` (`stapledLinkAct_eq_mul_sub_stapledLinkDeficit`).
    THE ONE DEFINITION of this quantity in the library: at a coarse field `V` it is read at
    `v = V ℓ₀`. -/
def stapledLinkDeficit (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) (v : carrierRange L) : ℝ :=
  (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
    ((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v))

/-- The misalignment is nonnegative at every fine field, coarse link and link value. -/
theorem stapledLinkDeficit_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) (v : carrierRange L) :
    0 ≤ stapledLinkDeficit L U ℓ₀ v := by
  unfold stapledLinkDeficit
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun η _ ↦ Finset.sum_nonneg fun σ _ ↦ ?_)
  linarith [matrixPlaq_le_repDim L ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)]

/-- The kernel's action of a coarse link is `a` times the dimension minus the misalignment. -/
theorem stapledLinkAct_eq_mul_sub_stapledLinkDeficit (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (v : carrierRange L) :
    stapledLinkAct (matrixPlaq L) a U ℓ₀ v =
      a * ((L.repDim : ℝ) - stapledLinkDeficit L U ℓ₀ v) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  rw [stapledLinkAct_def]
  unfold stapledLinkDeficit
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
    card_faceOffsets4D ℓ₀.2, nsmul_eq_mul]
  ring

private lemma continuous_stapledPathHolonomy_isv (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → carrierRange L ↦ stapledPathHolonomy U ℓ₀ η σ := by
  unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol
  have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous (fun U : Link4D Nf → carrierRange L ↦
        bif b then U (y, ν) else (1 : carrierRange L)) := by
    intro y ν b
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  exact (((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
    (hc_step _ _ _)).mul ((continuous_apply _).mul (continuous_apply _))).mul
    ((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
      (hc_step _ _ _)).inv

/-- The misalignment is continuous in the fine field and the link value together. -/
theorem continuous_stapledLinkDeficit (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc) :
    Continuous fun p : (Link4D Nf → carrierRange L) × carrierRange L ↦
      stapledLinkDeficit L p.1 ℓ₀ p.2 := by
  have hs := continuous_matrixPlaq L
  unfold stapledLinkDeficit
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ continuous_const.sub (hs.comp ?_))
  exact (((continuous_stapledPathHolonomy_isv L (Nf := Nf) ℓ₀ η σ).comp
    continuous_fst).inv).mul continuous_snd

/-- The misalignment is continuous in the fine field at a fixed link value. -/
theorem continuous_stapledLinkDeficit_left (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc) (v : carrierRange L) :
    Continuous fun U : Link4D Nf → carrierRange L ↦ stapledLinkDeficit L U ℓ₀ v := by
  have hs := continuous_matrixPlaq L
  unfold stapledLinkDeficit
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ continuous_const.sub (hs.comp ?_))
  exact ((continuous_stapledPathHolonomy_isv L (Nf := Nf) ℓ₀ η σ).inv).mul continuous_const

/-- The misalignment is continuous in the link value at a fixed fine field. -/
theorem continuous_stapledLinkDeficit_right (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) :
    Continuous fun v : carrierRange L ↦ stapledLinkDeficit L U ℓ₀ v := by
  have hs := continuous_matrixPlaq L
  unfold stapledLinkDeficit
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ continuous_const.sub (hs.comp ?_))
  exact continuous_const.mul continuous_id

end

end Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
