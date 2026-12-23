/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
import Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D
/-!
# The stapled reading meets the contraction of the split form step modulo gradients

Namespace
`Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stapledReading`, `transportTerm`, `stapledTransport` (root 1516); `centredReading`,
`centreTransport`, `siteGrad`, `blockDiff`, `stapledReading_siteGrad`, `centredReading_eq`
(root 1544); `sum_centredReading_le` (root 1545); `cellLin` (root 1558), `cellLin_sub_eq`
(root 1559); `linkL2NormSq`, `frobNormSqC`, `blockSiteEquiv`, `stepTorus` (root 1347);
`splitThrough`, `splitThrough_step`, `stepCompliance`, `stepCompliance_le` (root 2284).

## What it proves

1. `stapledReadingField`, `transportTerm_add`, `stapledReading_add`,
   `stapledReadingField_add`: the stapled reading as an additive map from the link fields of
   the box with doubled sides to the link fields of the box.
2. `cornerLift`, `stapledReadingField_siteGrad_cornerLift`: the stapled reading of the
   gradient of a function that is constant on the blocks is the gradient of the function of
   the blocks.
3. `stapledReadingField_sub_centreGradient`, `linkL2NormSq_stapledReadingField_sub_le`: the
   stapled reading less the reading of the gradient of the linear cell centres is the centred
   reading of root 1544, and its squared norm is at most `17 / 36` of the squared norm of the
   field, on every box with even sides.
4. `frobNormSqC_add_le`, `linkL2NormSq_nonneg`, `linkL2NormSq_add_le`: for `θ > 0` the
   squared norm of a sum of two link fields is at most `(1 + θ)` times the first plus
   `(1 + 1 / θ)` times the second.
5. `ReachesGradients T C`, `reachesGradients_id`, `reachesGradients_stapledReadingField`: a
   map into the link fields of a box reaches the gradients under `C` when every gradient is
   the image of an element whose addition does not change `C`; the identity does under every
   `C` that does not change when a gradient is added; the stapled reading after such a map
   does again.
6. `stapledReadingField_contraction_modulo_gradients`: THE HYPOTHESIS `hK2` OF
   `splitThrough_step` (root 2284) WITH `b2 = 17 / 36`, for every `T` that reaches the
   gradients.
7. `splitThrough_step_stapledReadingField`: THE STEP OF ROOT 2284 FOR THE STAPLED READING,
   with no hypothesis on the reading: the split form through the reading after `T`, at the
   compliance `(1 + (17 / 36) γ) / a`, is at most the split form through `T` at the
   compliance `γ / a` plus `a ‖Y - reading Z‖²`.
8. `stepCompliance_stapled_le`: every compliance factor is at most `max (γ₀, 36 / 19)`.

## The row

Root 2284 holds the step of the ladder below the top in the split form FROM a contraction of
the block average on the remainders, modulo the directions the form `C` of the finest level
does not see. Roots 1544, 1545 and 1559 hold that contraction for the centred reading, which
is the stapled reading less the difference of the two cell centres. That difference is the
reading of a gradient: the stapled reading of the gradient of a function constant on the
blocks is the gradient of the function of the blocks (root 1544's `stapledReading_siteGrad`),
so the reading of the gradient of `cornerLift (cellLin ρ)` is the difference of the centres
(root 1559's `cellLin_sub_eq`). A gradient of the box is reached from the finest level
through the readings below it, each reading carrying the gradients of block-constant
functions onto the gradients of the functions of the blocks: this is `ReachesGradients`, kept
by a reading (5), and true of the identity under a form that does not see gradients.

## The field it works towards

The hypothesis `hK2` of `splitThrough_step` (root 2284), and with that step the input `hcoer`
of the step of root 851 at every level below the top: the lower half of part (d1) of the
rung theorem (the plan of the seven statements, section 3), which the fields `hrung`,
`hpos`, `hneg` of root 2215 ask at the rungs below the top (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).

## The constant at the values its hypotheses force

`b2 = 17 / 36 = 0.4722` (root 1545; attained on boxes of a side divisible by four). The
compliance factors from `γ₀ = 1`: `1.4722`, `1.6952`, `1.8005`, with the limit
`36 / 19 = 1.8947`. No number of the lattice and no coupling enters.

## The controls

Without the subtraction the stapled reading is not a contraction: by hand, on the gradient
of the function that is `(-1)^(y₁ + y₂ + y₃ + y₄)` at the corner site of the block `y` and `0`
at the other sites (a box of even coarse sides), the fine field has the squared norm `8` a
block and its stapled reading `16` a block. On the same field the centred reading has the
squared norm `1 / 16` a block.

## The names it supplies

`stapledReadingField`; `transportTerm_add`; `stapledReading_add`; `stapledReadingField_add`;
`cornerLift`; `stapledReadingField_siteGrad_cornerLift`;
`stapledReadingField_sub_centreGradient`; `linkL2NormSq_stapledReadingField_sub_le`;
`frobNormSqC_add_le`; `linkL2NormSq_nonneg`; `linkL2NormSq_add_le`; `ReachesGradients`;
`reachesGradients_id`; `reachesGradients_stapledReadingField`;
`stapledReadingField_contraction_modulo_gradients`; `splitThrough_step_stapledReadingField`;
`stepCompliance_stapled_le`.

## The domain of the statements

Every periodic box of four dimensions with its box of doubled sides, every matrix size; 5 to
7: every source with an addition (7: an additive commutative group), every map into the
link fields.
-/

set_option autoImplicit false

namespace Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
open Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

noncomputable section

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}

/-! ## 1. The stapled reading as an additive map of link fields -/

/-- The stapled reading of root 1516 as a map from the link fields of the box with doubled
sides to the link fields of the box. -/
noncomputable def stapledReadingField
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ stapledReading X e.1 e.2

omit [∀ μ, NeZero (2 * N μ)] in
/-- One term of the transport is additive in the field. -/
theorem transportTerm_add (X Y : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    transportTerm (X + Y) y μ η σ k =
      transportTerm X y μ η σ k + transportTerm Y y μ η σ k := by
  unfold transportTerm
  split_ifs
  · simp only [Pi.add_apply]
    abel
  · exact (add_zero 0).symm

omit [∀ μ, NeZero (2 * N μ)] in
/-- The stapled reading is additive in the field. -/
theorem stapledReading_add (X Y : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    stapledReading (X + Y) y μ = stapledReading X y μ + stapledReading Y y μ := by
  unfold stapledReading stapledTransport
  simp only [transportTerm_add, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  abel

omit [∀ μ, NeZero (2 * N μ)] in
/-- `stapledReadingField` is additive. -/
theorem stapledReadingField_add
    (X Y : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    stapledReadingField (X + Y) = stapledReadingField X + stapledReadingField Y := by
  funext e
  exact stapledReading_add X Y e.1 e.2

/-! ## 2. Gradients are read as gradients, and every gradient of the box is reached -/

/-- The function of the sites of the box with doubled sides that is constant on the blocks:
the value of `g` at the block of the site. -/
def cornerLift (g : Torus4D N → Matrix (Fin d) (Fin d) ℂ) :
    Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ :=
  fun x ↦ g ((blockSiteEquiv (N := N)).symm x).1

/-- THE STAPLED READING OF THE GRADIENT OF A FUNCTION THAT IS CONSTANT ON THE BLOCKS IS THE
GRADIENT OF THE FUNCTION OF THE BLOCKS. -/
theorem stapledReadingField_siteGrad_cornerLift
    (g : Torus4D N → Matrix (Fin d) (Fin d) ℂ) :
    stapledReadingField (siteGrad (cornerLift g)) = siteGrad g := by
  funext e
  change stapledReading (siteGrad (cornerLift g)) e.1 e.2 = siteGrad g e
  rw [stapledReading_siteGrad]
  unfold blockDiff cornerLift siteGrad
  simp only [Equiv.symm_apply_apply]

/-! ## 3. The stapled reading less the reading of the gradient of the cell centres -/

/-- THE STAPLED READING LESS THE READING OF THE GRADIENT OF THE LINEAR CELL CENTRES IS THE
CENTRED READING of root 1544. -/
theorem stapledReadingField_sub_centreGradient
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    stapledReadingField X
        - stapledReadingField (siteGrad (cornerLift (fun y : Torus4D N ↦ cellLin X y)))
      = fun e : LinkTorus4D N ↦ centredReading X e.1 e.2 := by
  rw [stapledReadingField_siteGrad_cornerLift]
  funext e
  change stapledReading X e.1 e.2 - (cellLin X e.1 - cellLin X (stepTorus e.1 e.2))
    = centredReading X e.1 e.2
  have h := cellLin_sub_eq X e.1 e.2
  have h' : cellLin X e.1 - cellLin X (stepTorus e.1 e.2) = centreTransport X e.1 e.2 := h
  rw [h', centredReading_eq]

/-- THE CONTRACTION: the stapled reading less the reading of the gradient of the linear cell
centres has the squared norm at most `17 / 36` of the squared norm of the field. -/
theorem linkL2NormSq_stapledReadingField_sub_le
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    linkL2NormSq (stapledReadingField X
        - stapledReadingField (siteGrad (cornerLift (fun y : Torus4D N ↦ cellLin X y))))
      ≤ 17 / 36 * linkL2NormSq X := by
  rw [stapledReadingField_sub_centreGradient]
  have h := sum_centredReading_le X
  unfold linkL2NormSq
  rw [Fintype.sum_prod_type]
  exact h

/-! ## 4. The squared norm of the link fields: nonnegative, and the sum of two fields -/

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] in
/-- For `θ > 0`: `‖u + v‖² ≤ (1 + θ) ‖u‖² + (1 + 1/θ) ‖v‖²` in the squared norm of root 1347. -/
theorem frobNormSqC_add_le (u v : Matrix (Fin d) (Fin d) ℂ) {θ : ℝ} (hθ : 0 < θ) :
    frobNormSqC (u + v) ≤ (1 + θ) * frobNormSqC u + (1 + 1 / θ) * frobNormSqC v := by
  have hθt : θ * (1 / θ) = 1 := mul_one_div_cancel hθ.ne'
  have ht : 0 ≤ 1 / θ := (one_div_pos.mpr hθ).le
  have key : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 := fun x y ↦ by
    have e : (1 / θ) * (θ * x - y) ^ 2 = θ * x ^ 2 - 2 * x * y + (1 / θ) * y ^ 2 := by
      calc (1 / θ) * (θ * x - y) ^ 2
          = (θ * (1 / θ)) * θ * x ^ 2 - 2 * (θ * (1 / θ)) * x * y + (1 / θ) * y ^ 2 := by ring
        _ = θ * x ^ 2 - 2 * x * y + (1 / θ) * y ^ 2 := by rw [hθt]; ring
    have h0 : 0 ≤ (1 / θ) * (θ * x - y) ^ 2 := mul_nonneg ht (sq_nonneg _)
    nlinarith [h0, e]
  unfold frobNormSqC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  have h1 := key (u i j).re (v i j).re
  have h2 := key (u i j).im (v i j).im
  linarith

omit [∀ μ, NeZero (2 * N μ)] in
/-- The squared norm of a link field is nonnegative. -/
theorem linkL2NormSq_nonneg (X : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ linkL2NormSq X :=
  Finset.sum_nonneg fun e _ ↦ frobNormSqC_nonneg (X e)

omit [∀ μ, NeZero (2 * N μ)] in
/-- For `θ > 0`: the squared norm of a sum of two link fields is at most `(1 + θ)` times the
first plus `(1 + 1/θ)` times the second. -/
theorem linkL2NormSq_add_le (u v : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) {θ : ℝ}
    (hθ : 0 < θ) :
    linkL2NormSq (u + v) ≤ (1 + θ) * linkL2NormSq u + (1 + 1 / θ) * linkL2NormSq v := by
  unfold linkL2NormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ frobNormSqC_add_le (u e) (v e) hθ

/-! ## 5. The hypothesis of the step of root 2284, for the stapled reading -/

/-- A map `T` into the link fields of a box REACHES THE GRADIENTS under a function `C` of its
source: every gradient of a function of the sites is the image of an element whose addition
does not change `C`. -/
def ReachesGradients {E₀ : Type*} [Add E₀] {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (T : E₀ → LinkTorus4D M → Matrix (Fin d) (Fin d) ℂ) (C : E₀ → ℝ) : Prop :=
  ∀ lam : Torus4D M → Matrix (Fin d) (Fin d) ℂ,
    ∃ w : E₀, (∀ z, C (z + w) = C z) ∧ T w = siteGrad lam

omit [∀ μ, NeZero (2 * N μ)] in
/-- The identity map reaches the gradients under every function that does not change when a
gradient is added. -/
theorem reachesGradients_id
    {C : (LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) → ℝ}
    (hC : ∀ (z : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ)
      (lam : Torus4D N → Matrix (Fin d) (Fin d) ℂ), C (z + siteGrad lam) = C z) :
    ReachesGradients (fun z : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ ↦ z) C :=
  fun lam ↦ ⟨siteGrad lam, fun z ↦ hC z lam, rfl⟩

/-- THE STAPLED READING KEEPS THE REACH: if `T` reaches the gradients of the box with doubled
sides under `C`, the stapled reading after `T` reaches the gradients of the box under `C`. -/
theorem reachesGradients_stapledReadingField {E₀ : Type*} [Add E₀]
    {T : E₀ → LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ} {C : E₀ → ℝ}
    (h : ReachesGradients T C) :
    ReachesGradients (fun z ↦ stapledReadingField (N := N) (T z)) C := by
  intro g
  obtain ⟨w, hw, hT⟩ := h (cornerLift g)
  refine ⟨w, hw, ?_⟩
  change stapledReadingField (T w) = siteGrad g
  rw [hT]
  exact stapledReadingField_siteGrad_cornerLift g

/-- THE CONTRACTION MODULO THE DIRECTIONS `C` DOES NOT SEE, the hypothesis `hK2` of
`splitThrough_step` of root 2284 with `b2 = 17 / 36`: if `T` reaches the gradients under `C`,
then for every link field `ρ` of the box with doubled sides there is an element `w` whose
addition does not change `C` with
`‖reading ρ - reading (T w)‖² ≤ (17 / 36) ‖ρ‖²`. -/
theorem stapledReadingField_contraction_modulo_gradients {E₀ : Type*} [Add E₀]
    {T : E₀ → LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ} {C : E₀ → ℝ}
    (h : ReachesGradients T C)
    (ρ : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∃ w : E₀, (∀ z, C (z + w) = C z) ∧
      linkL2NormSq (stapledReadingField (N := N) ρ - stapledReadingField (T w))
        ≤ 17 / 36 * linkL2NormSq ρ := by
  obtain ⟨w, hw, hT⟩ := h (cornerLift (fun y : Torus4D N ↦ cellLin ρ y))
  refine ⟨w, hw, ?_⟩
  rw [hT]
  exact linkL2NormSq_stapledReadingField_sub_le ρ

/-- THE STEP OF ROOT 2284 FOR THE STAPLED READING, WITH NO HYPOTHESIS ON THE READING: for an
additive `T` into the link fields of the box with doubled sides that reaches the gradients
under a nonnegative `C`, every `c, a ≥ 0`, `γ > 0`, every fine field `Z` and coarse field `Y`:
the split form through the reading after `T`, at the compliance `(1 + (17 / 36) γ) / a`, is at
most the split form through `T` at the compliance `γ / a` plus `a ‖Y - reading Z‖²`. -/
theorem splitThrough_step_stapledReadingField {E₀ : Type*} [AddCommGroup E₀] [Nonempty E₀]
    (T : E₀ → LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) {C : E₀ → ℝ}
    (hT : ∀ z w, T (z + w) = T z + T w) (hC : ∀ z, 0 ≤ C z) (h : ReachesGradients T C)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ)
    (Z : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (Y : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) :
    splitThrough (fun z ↦ stapledReadingField (N := N) (T z)) C linkL2NormSq c
        (a / (1 + γ * (17 / 36))) Y ≤
      splitThrough T C linkL2NormSq c (a / γ) Z
        + a * linkL2NormSq (Y - stapledReadingField Z) :=
  splitThrough_step T (stapledReadingField (N := N)) hT stapledReadingField_add hC
    linkL2NormSq_nonneg (fun u v θ hθ ↦ linkL2NormSq_add_le u v hθ) (by norm_num)
    (stapledReadingField_contraction_modulo_gradients h) hc ha hγ Z Y

/-- THE COMPLIANCES OF THE STAPLED READING: with `b2 = 17 / 36` every factor is at most
`max (γ₀, 36 / 19)`. -/
theorem stepCompliance_stapled_le {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (k : ℕ) :
    stepCompliance (17 / 36) γ₀ k ≤ max γ₀ (36 / 19) := by
  have h := stepCompliance_le (b2 := 17 / 36) (by norm_num) (by norm_num) hγ₀ k
  have e : (1 : ℝ) / (1 - 17 / 36) = 36 / 19 := by norm_num
  rwa [e] at h

end

end Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
