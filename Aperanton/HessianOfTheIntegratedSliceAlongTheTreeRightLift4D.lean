/-
  Aperanton.HessianOfTheIntegratedSliceAlongTheTreeRightLift4D
  The Hessian form of the integrated slice along the right move in the block tree gauge by any
  fixed field of tangent vectors of the fine links: the form is the fibre mean of the second
  derivative of the fibre potential along the joint move minus the fibre variance of the first.
-/
import Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D
import Aperanton.HessianOfTheIntegratedSliceInTheWordsOfAnyLift4D
import Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D

set_option linter.style.header false

/-!
# The Hessian form of the integrated slice along the tree right lift

## What it binds

The Hessian form of the integrated slice at a coarse field (`hessFormAt`), the potential of the
fibre at the moved coarse field (`fibrePotentialAt`), the right move in the block tree gauge
(`treeRightMove`), the one-parameter subgroups of the matrix range (`oneParam`), the fibre mean
and the fibre variance (`softFibreMean`, `softFibreVar`), the two-derivative calculus of the
lattice's words (`PScalarJet`).

## What it proves

* `movedAlong_derivatives_of_flow`: FROM a flow of moves of the fine field and two derivative
  curves of the potential along the flow from every start, the two hypotheses of the lift law
  on the joint derivatives hold with `J`, `J₂` the two curves at the parameter `0`.
* `treeRightMove_treeRightMove`: two right moves in the block tree gauge compose to the move by
  the product of the turns, when the inner turns are the unit on the tree links; `treeLift_add`:
  the moves by a one-parameter field of turns are a flow.
* `fibrePotentialAt_eq_three`: THE POTENTIAL IN THREE PARTS: minus Wilson's action, minus the
  actions of the coarse links, plus the logarithms of the normalisations of the link kernels.
* `fibrePotentialAt_treeLift_eq_model`: along the lift the potential at a fine field is the
  three parts at the right move of the tree-gauge field (`treeLiftModel`).
* `treeLiftPotential_regular`: THE POTENTIAL ALONG THE JOINT MOVE (the coarse field along its
  subgroups, the fine field along the lift) has two derivatives at every parameter; the two
  derivatives at `0` are continuous functions of the fine field; both are bounded uniformly in
  the fine field and the parameter.
* `hessFormAt_eq_of_treeRightLift`: THE FORM ALONG THE TREE RIGHT LIFT. For every field `Yf` of
  tangent vectors of the fine links that vanishes on the tree links:
  `H_V(B, B) = E_V[J₂] − Var_V(J)`, `J` and `J₂` the first and the second derivative at `0` of the
  potential along the joint move, mean and variance under the kernel at `V`.
* `hessFormAt_le_of_treeRightLift`: THE UPPER SIDE FOR EVERY LIFT: `H_V(B, B) ≤ E_V[J₂]`.

## How it meets the other roots

Root 1207 holds the form in the words of any curve of Haar-preserving moves with given joint
derivatives. Root 1040 holds the right move in the block tree gauge, continuous and
Haar-preserving. The calculus of two derivatives of the words supplies the joint derivatives
with their continuity and bounds. It is step L2 of the route of the lower side of part (d1) of
the rung tool: the lift is free, and the saddle of root 556 is the choice that removes the
first order of `J` at the unit fine field.

## Its strength

An identity at every coarse field, sharpness and coupling, for every field of tangent vectors
that vanishes on the tree links. No bound of the variance is proved here.

## The domain of the theorems

Every compact connected simple Lie group, every doubled torus, every coarse field and every
field of tangent vectors of the matrix range, every real `a`, `β`.
-/

set_option autoImplicit false

namespace Aperanton.HessianOfTheIntegratedSliceAlongTheTreeRightLift4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.HessianOfTheIntegratedSliceInTheWordsOfAnyLift4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

noncomputable section

/-! ## Section 1 (`TRL1`). A flow of moves and the two hypotheses of the lift law -/

/-- **`TRL1` (`movedAlong_derivatives_of_flow`).** FROM a flow `T` of moves of the fine field
    and two derivative curves `G₁`, `G₂` of `e ↦ Φ (t + e) (T e U)` from every start `(t, U)`:
    the potential moved along `T` has the derivative `J` moved along `T`, and `J` moved along
    `T` has the derivative `J₂` moved along `T`, with `J`, `J₂` the curves at `0`. -/
theorem movedAlong_derivatives_of_flow {G : Type*} {N : Fin 4 → ℕ}
    (Φ : ℝ → (Link4D N → G) → ℝ) (T : ℝ → (Link4D N → G) → (Link4D N → G))
    (hflow : ∀ (a b : ℝ) (U : Link4D N → G), T (a + b) U = T a (T b U))
    (G₁ G₂ : ℝ → (Link4D N → G) → ℝ → ℝ)
    (h1 : ∀ t U ε, HasDerivAt (fun e : ℝ ↦ Φ (t + e) (T e U)) (G₁ t U ε) ε)
    (h2 : ∀ t U ε, HasDerivAt (G₁ t U) (G₂ t U ε) ε) :
    (∀ t k U, HasDerivAt (fun h : ℝ ↦ movedAlong Φ T t h U)
        (movedAlong (fun s W ↦ G₁ s W 0) T t k U) k) ∧
      (∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong (fun s W ↦ G₁ s W 0) T 0 h U)
        (movedAlong (fun s W ↦ G₂ s W 0) T 0 k U) k) := by
  have hshift : ∀ (t k : ℝ) (U : Link4D N → G),
      (fun e : ℝ ↦ Φ (t + k + e) (T e (T k U))) =
        fun e ↦ Φ (t + (k + e)) (T (k + e) U) := by
    intro t k U
    funext e
    rw [add_assoc, add_comm k e, hflow e k U]
  have hA : ∀ (t k : ℝ) (U : Link4D N → G) (e : ℝ),
      G₁ (t + k) (T k U) e = G₁ t U (k + e) := by
    intro t k U e
    have ha := h1 (t + k) (T k U) e
    rw [hshift t k U] at ha
    have hb : HasDerivAt (fun e' : ℝ ↦ Φ (t + (k + e')) (T (k + e') U)) (G₁ t U (k + e)) e :=
      HasDerivAt.comp_const_add k e (h1 t U (k + e))
    exact ha.unique hb
  have hB : ∀ (t k : ℝ) (U : Link4D N → G) (e : ℝ),
      G₂ (t + k) (T k U) e = G₂ t U (k + e) := by
    intro t k U e
    have ha := h2 (t + k) (T k U) e
    have hfun : G₁ (t + k) (T k U) = fun e' ↦ G₁ t U (k + e') :=
      funext fun e' ↦ hA t k U e'
    rw [hfun] at ha
    have hb : HasDerivAt (fun e' : ℝ ↦ G₁ t U (k + e')) (G₂ t U (k + e)) e :=
      HasDerivAt.comp_const_add k e (h2 t U (k + e))
    exact ha.unique hb
  refine ⟨?_, ?_⟩
  · intro t k U
    have hv : movedAlong (fun s W ↦ G₁ s W 0) T t k U = G₁ t U k := by
      change G₁ (t + k) (T k U) 0 = G₁ t U k
      rw [hA t k U 0, add_zero]
    rw [hv]
    exact h1 t U k
  · intro k U
    have hf : (fun h : ℝ ↦ movedAlong (fun s W ↦ G₁ s W 0) T 0 h U) = G₁ 0 U := by
      funext h
      change G₁ (0 + h) (T h U) 0 = G₁ 0 U h
      rw [hA 0 h U 0, add_zero]
    have hv : movedAlong (fun s W ↦ G₂ s W 0) T 0 k U = G₂ 0 U k := by
      change G₂ (0 + k) (T k U) 0 = G₂ 0 U k
      rw [hB 0 k U 0, add_zero]
    rw [hf, hv]
    exact h2 0 U k

/-! ## Section 2 (`TRL2`). The right moves in the block tree gauge compose -/

/-- **`TRL2` (`treeRightMove_treeRightMove`).** Two right moves in the block tree gauge compose
    to the move by the product of the turns, FROM the inner turns being the unit on the tree
    links: the tree of the moved field is the tree of the field. -/
theorem treeRightMove_treeRightMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {S S' : Link4D Nf → G}
    (hS' : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), S' e = 1) (U : Link4D Nf → G) :
    treeRightMove hNf S (treeRightMove hNf S' U) =
      treeRightMove hNf (fun e ↦ S' e * S e) U := by
  have hg : intraBlockTreeGauge hNf (treeRightMove hNf S' U) = intraBlockTreeGauge hNf U := by
    apply intraBlockTreeGauge_eq_of_tree_eq hNf
    intro e he
    change U e * endConj (intraBlockTreeGauge hNf U) S' e = U e
    rw [endConj_of_eq_one (intraBlockTreeGauge hNf U) (hS' e he), mul_one]
  funext e
  have h1 : treeRightMove hNf S (treeRightMove hNf S' U) e =
      U e * endConj (intraBlockTreeGauge hNf U) S' e *
        endConj (intraBlockTreeGauge hNf (treeRightMove hNf S' U)) S e := rfl
  have h2 : treeRightMove hNf (fun e ↦ S' e * S e) U e =
      U e * endConj (intraBlockTreeGauge hNf U) (fun e ↦ S' e * S e) e := rfl
  rw [h1, h2, hg]
  unfold endConj
  group

/-- **`TRL2` (`stapledLinkNorm_treeRightMove`).** The normalisation of a link kernel at the
    moved field is the normalisation at the right move of the tree-gauge field. -/
theorem stapledLinkNorm_treeRightMove (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a : ℝ) (S U : Link4D Nf → G) (ℓ : Link4D Nc) :
    stapledLinkNorm G s a (treeRightMove hNf S U) ℓ =
      stapledLinkNorm G s a (configRightMul S (treeGaugeConfig hNf U)) ℓ := by
  unfold stapledLinkNorm
  simp only [stapledLinkAct_treeRightMove hNf s a S U ℓ]

/-! ## Section 3 (`TRL3`). The potential of the fibre in three parts -/

/-- **`TRL3` (`fibrePotentialAt_eq_three`).** THE POTENTIAL IN THREE PARTS: minus Wilson's
    action, minus the actions of the coarse links at the moved coarse field, plus the logarithms
    of the normalisations of the link kernels. -/
theorem fibrePotentialAt_eq_three (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) :
    fibrePotentialAt G a β R V B τ U =
      -(wilsonAction4D s β U) +
          -(∑ ℓ : Link4D Nc, stapledLinkAct s a U ℓ (rightMoveField R V B τ ℓ)) +
        ∑ ℓ : Link4D Nc, Real.log (stapledLinkNorm G s a U ℓ) := by
  have hn : ∀ ℓ : Link4D Nc, 0 < stapledLinkNorm G s a U ℓ := fun ℓ ↦
    stapledLinkNorm_pos G hs a U ℓ
  have hk : ∀ ℓ : Link4D Nc, stapledLinkKer G s a U ℓ (rightMoveField R V B τ ℓ) ≠ 0 :=
    fun ℓ ↦ (stapledLinkKer_pos G hs a U ℓ _).ne'
  have hlk : ∀ ℓ : Link4D Nc,
      Real.log (stapledLinkKer G s a U ℓ (rightMoveField R V B τ ℓ)) =
        stapledLinkAct s a U ℓ (rightMoveField R V B τ ℓ) -
          Real.log (stapledLinkNorm G s a U ℓ) := by
    intro ℓ
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' (hn ℓ).ne', Real.log_exp]
  unfold fibrePotentialAt wilsonBoltzmann4D stapledBlockKer
  rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hk ℓ),
    Real.log_exp, Real.log_prod fun ℓ _ ↦ hk ℓ]
  simp only [hlk, Finset.sum_sub_distrib]
  ring

/-! ## Section 4 (`TRL4`). The lift by a field of tangent vectors of the matrix range -/

section Range

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`TRL4` (`turnField`).** The one-parameter field of turns of a field of tangent vectors. -/
def turnField {N : Fin 4 → ℕ} (Yf : Link4D N → rangeTangent L) (ε : ℝ) :
    Link4D N → carrierRange L :=
  fun e ↦ oneParam L (Yf e) ε

/-- The matrix of a one-parameter subgroup of the range is the exponential. -/
theorem carrierRangeRep_oneParam (X : rangeTangent L) (ε : ℝ) :
    (carrierRangeRep L).ρ (oneParam L X ε) = NormedSpace.exp (ε • X.1) := rfl

/-- The matrix of a one-parameter subgroup at a multiple of the parameter. -/
theorem carrierRangeRep_oneParam_mul (X : rangeTangent L) (b ε : ℝ) :
    (carrierRangeRep L).ρ (oneParam L X (b * ε)) = NormedSpace.exp (ε • (b • X.1)) := by
  rw [carrierRangeRep_oneParam, smul_smul, mul_comm]

/-- The one-parameter subgroup of the zero vector is the unit. -/
theorem oneParam_of_eq_zero {X : rangeTangent L} (hX : X = 0) (ε : ℝ) :
    oneParam L X ε = 1 := by
  subst hX
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp (ε • (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) = 1
  rw [smul_zero, NormedSpace.exp_zero]

/-- The turns at a sum of parameters. -/
theorem turnField_add {N : Fin 4 → ℕ} (Yf : Link4D N → rangeTangent L) (a b : ℝ)
    (e : Link4D N) :
    turnField L Yf (a + b) e = turnField L Yf b e * turnField L Yf a e := by
  change oneParam L (Yf e) (a + b) = oneParam L (Yf e) b * oneParam L (Yf e) a
  rw [add_comm, oneParam_add]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **`TRL4` (`treeLift`).** THE LIFT: the right move in the block tree gauge by the turns of a
    field of tangent vectors at the parameter `k`. -/
def treeLift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Yf : Link4D Nf → rangeTangent L) (k : ℝ) :
    (Link4D Nf → carrierRange L) → (Link4D Nf → carrierRange L) :=
  treeRightMove hNf (turnField L Yf k)

omit [∀ μ, NeZero (Nf μ)] in
/-- The lift is continuous in the fine field. -/
theorem continuous_treeLift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Yf : Link4D Nf → rangeTangent L) (k : ℝ) : Continuous (treeLift L hNf Yf k) :=
  continuous_treeRightMove hNf (turnField L Yf k)

omit [∀ μ, NeZero (Nf μ)] in
/-- The turns of a field that vanishes on the tree links are the unit there. -/
theorem turnField_eq_one_of_tree (Yf : Link4D Nf → rangeTangent L)
    (hY : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Yf e = 0) (k : ℝ) :
    ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), turnField L Yf k e = 1 :=
  fun e he ↦ oneParam_of_eq_zero L (hY e he) k

/-- The lift preserves the Haar measure of the fine links, FROM the field vanishing on the tree
    links. -/
theorem measurePreserving_treeLift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Yf : Link4D Nf → rangeTangent L)
    (hY : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Yf e = 0) (k : ℝ) :
    MeasurePreserving (treeLift L hNf Yf k) (linkHaar4D (carrierRange L) Nf)
      (linkHaar4D (carrierRange L) Nf) :=
  measurePreserving_treeRightMove_linkHaar4D hNf (turnField_eq_one_of_tree L Yf hY k)

omit [∀ μ, NeZero (Nf μ)] in
/-- At the parameter `0` the lift is the identity. -/
theorem treeLift_zero (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Yf : Link4D Nf → rangeTangent L)
    (U : Link4D Nf → carrierRange L) : treeLift L hNf Yf 0 U = U := by
  funext e
  change U e * endConj (intraBlockTreeGauge hNf U) (turnField L Yf 0) e = U e
  have h0 : turnField L Yf 0 e = 1 := oneParam_zero L (Yf e)
  rw [endConj_of_eq_one (intraBlockTreeGauge hNf U) h0, mul_one]

omit [∀ μ, NeZero (Nf μ)] in
/-- **`TRL4` (`treeLift_add`).** THE LIFTS ARE A FLOW, FROM the field vanishing on the tree
    links. -/
theorem treeLift_add (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Yf : Link4D Nf → rangeTangent L)
    (hY : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Yf e = 0) (a b : ℝ)
    (U : Link4D Nf → carrierRange L) :
    treeLift L hNf Yf (a + b) U = treeLift L hNf Yf a (treeLift L hNf Yf b U) := by
  change treeRightMove hNf (turnField L Yf (a + b)) U =
    treeRightMove hNf (turnField L Yf a) (treeRightMove hNf (turnField L Yf b) U)
  rw [treeRightMove_treeRightMove hNf (turnField_eq_one_of_tree L Yf hY b) U]
  congr 1
  funext e
  exact turnField_add L Yf a b e

/-- **`TRL4` (`treeLiftPotential`).** THE POTENTIAL ALONG THE JOINT MOVE: the coarse field at
    the parameter `ε` of its subgroups, the fine field at the lift of parameter `ε`. -/
def treeLiftPotential (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) (U : Link4D Nf → carrierRange L) (ε : ℝ) : ℝ :=
  fibrePotentialAt (carrierRange L) a β (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B ε
    (treeLift L hNf Yf ε U)

/-- **`TRL4` (`treeLiftModel`).** The three parts of the potential at the right move of a fine
    field `Z` by the turns, the coarse values moved from the parameter `t`. -/
def treeLiftModel (a β : ℝ) (Xf : Link4D Nc → rangeTangent L)
    (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ) (Yf : Link4D Nf → rangeTangent L)
    (t : ℝ) (Z : Link4D Nf → carrierRange L) (ε : ℝ) : ℝ :=
  -(wilsonAction4D (matrixPlaq L) β (configRightMul (turnField L Yf ε) Z)) +
      -(∑ ℓ : Link4D Nc, stapledLinkAct (matrixPlaq L) a (configRightMul (turnField L Yf ε) Z)
        ℓ (V ℓ * oneParam L (Xf ℓ) (B ℓ * t) * oneParam L (Xf ℓ) (B ℓ * ε))) +
    ∑ ℓ : Link4D Nc, Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
      (configRightMul (turnField L Yf ε) Z) ℓ)

/-- **`TRL4` (`fibrePotentialAt_treeLift_eq_model`).** Along the lift the potential at a fine
    field is the three parts at the right move of its tree-gauge field. -/
theorem fibrePotentialAt_treeLift_eq_model (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) (t ε : ℝ) (U : Link4D Nf → carrierRange L) :
    fibrePotentialAt (carrierRange L) a β (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B
        (t + ε) (treeLift L hNf Yf ε U) =
      treeLiftModel L a β Xf V B Yf t (treeGaugeConfig hNf U) ε := by
  have hconj : ∀ h u : carrierRange L, matrixPlaq L (h * u * h⁻¹) = matrixPlaq L u :=
    fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u
  have hv : ∀ ℓ : Link4D Nc,
      rightMoveField (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B (t + ε) ℓ =
        V ℓ * oneParam L (Xf ℓ) (B ℓ * t) * oneParam L (Xf ℓ) (B ℓ * ε) := by
    intro ℓ
    change V ℓ * oneParam L (Xf ℓ) (B ℓ * (t + ε)) = _
    rw [mul_add, oneParam_add, mul_assoc]
  rw [fibrePotentialAt_eq_three (carrierRange L) (continuous_matrixPlaq L)]
  unfold treeLiftModel treeLift
  rw [wilsonAction4D_treeRightMove hNf (matrixPlaq L) hconj β]
  simp only [stapledLinkAct_treeRightMove hNf, stapledLinkNorm_treeRightMove (carrierRange L) hNf,
    hv]

/-- The two derivative curves of the potential along the lift from every start, with their
    continuity in the fine field and their uniform bounds. -/
private lemma treeLift_data (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) :
    ∃ (G₁ G₂ : ℝ → (Link4D Nf → carrierRange L) → ℝ → ℝ) (C₁ C₂ : ℝ),
      (∀ t U ε, HasDerivAt (fun e : ℝ ↦ fibrePotentialAt (carrierRange L) a β
          (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B (t + e) (treeLift L hNf Yf e U))
        (G₁ t U ε) ε) ∧
      (∀ t U ε, HasDerivAt (G₁ t U) (G₂ t U ε) ε) ∧
      (∀ t ε, Continuous (fun U ↦ G₁ t U ε)) ∧ (∀ t ε, Continuous (fun U ↦ G₂ t U ε)) ∧
      (∀ t U ε, |G₁ t U ε| ≤ C₁) ∧ (∀ t U ε, |G₂ t U ε| ≤ C₂) := by
  have hS : ∀ (ε : ℝ) (e : Link4D Nf),
      (carrierRangeRep L).ρ (turnField L Yf ε e) = NormedSpace.exp (ε • (Yf e).1) :=
    fun ε e ↦ carrierRangeRep_oneParam L (Yf e) ε
  have hw : ∀ (ℓ : Link4D Nc) (ε : ℝ),
      (carrierRangeRep L).ρ (oneParam L (Xf ℓ) (B ℓ * ε)) =
        NormedSpace.exp (ε • (B ℓ • (Xf ℓ).1)) :=
    fun ℓ ε ↦ carrierRangeRep_oneParam_mul L (Xf ℓ) (B ℓ) ε
  have hjet : ∃ C₀ C₁ C₂ : ℝ, ∀ t : ℝ,
      PScalarJet (fun (Z : Link4D Nf → carrierRange L) ε ↦
        treeLiftModel L a β Xf V B Yf t Z ε) C₀ C₁ C₂ := by
    have hW := (pScalarJet_wilsonAction4D (carrierRangeRep L) β (turnField L Yf)
      (fun e ↦ (Yf e).1) hS).neg
    have hA := fun t : ℝ ↦ (PScalarJet.sum Finset.univ fun (ℓ : Link4D Nc) _ ↦
      pScalarJet_stapledLinkAct_moving (carrierRangeRep L) a (turnField L Yf)
        (fun e ↦ (Yf e).1) hS ℓ (V ℓ * oneParam L (Xf ℓ) (B ℓ * t))
        (fun ε ↦ oneParam L (Xf ℓ) (B ℓ * ε)) (B ℓ • (Xf ℓ).1) (hw ℓ)).neg
    have hN := PScalarJet.sum Finset.univ fun (ℓ : Link4D Nc) _ ↦
      pScalarJet_log_stapledLinkNorm (carrierRangeRep L) a (turnField L Yf)
        (fun e ↦ (Yf e).1) hS ℓ
    exact ⟨_, _, _, fun t ↦ by
      have h := (hW.add (hA t)).add hN
      unfold treeLiftModel
      exact h⟩
  obtain ⟨C₀, C₁, C₂, hjet⟩ := hjet
  unfold PScalarJet at hjet
  choose Ψ₁ Ψ₂ hd1 hd2 hc hc1 hc2 hb0 hb1 hb2 using hjet
  refine ⟨fun t U ε ↦ Ψ₁ t (treeGaugeConfig hNf U) ε,
    fun t U ε ↦ Ψ₂ t (treeGaugeConfig hNf U) ε, C₁, C₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t U ε
    have hf : (fun e : ℝ ↦ fibrePotentialAt (carrierRange L) a β
          (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B (t + e) (treeLift L hNf Yf e U)) =
        fun e ↦ treeLiftModel L a β Xf V B Yf t (treeGaugeConfig hNf U) e :=
      funext fun e ↦ fibrePotentialAt_treeLift_eq_model L a β hNf Xf V B Yf t e U
    rw [hf]
    exact hd1 t (treeGaugeConfig hNf U) ε
  · intro t U ε
    exact hd2 t (treeGaugeConfig hNf U) ε
  · intro t ε
    exact (hc1 t).comp ((continuous_treeGaugeConfig hNf).prodMk continuous_const)
  · intro t ε
    exact (hc2 t).comp ((continuous_treeGaugeConfig hNf).prodMk continuous_const)
  · intro t U ε
    exact hb1 t (treeGaugeConfig hNf U) ε
  · intro t U ε
    exact hb2 t (treeGaugeConfig hNf U) ε

/-- The potential along the lift from the parameter `0` is the potential along the joint
    move. -/
private lemma potential_zero_start (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) (U : Link4D Nf → carrierRange L) :
    (fun e : ℝ ↦ fibrePotentialAt (carrierRange L) a β
        (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B (0 + e) (treeLift L hNf Yf e U)) =
      treeLiftPotential L a β hNf Xf V B Yf U := by
  funext e
  rw [zero_add]
  rfl

/-- **`TRL4` (`treeLiftPotential_regular`).** THE POTENTIAL ALONG THE JOINT MOVE HAS TWO
    DERIVATIVES at every parameter; its two derivatives at `0` are continuous functions of the
    fine field; both derivatives are bounded uniformly in the fine field and the parameter. -/
theorem treeLiftPotential_regular (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) :
    ∃ C₁ C₂ : ℝ,
      (∀ U ε, HasDerivAt (treeLiftPotential L a β hNf Xf V B Yf U)
        (deriv (treeLiftPotential L a β hNf Xf V B Yf U) ε) ε) ∧
      (∀ U ε, HasDerivAt (deriv (treeLiftPotential L a β hNf Xf V B Yf U))
        (deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) ε) ε) ∧
      Continuous (fun U ↦ deriv (treeLiftPotential L a β hNf Xf V B Yf U) 0) ∧
      Continuous (fun U ↦ deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) 0) ∧
      (∀ U ε, |deriv (treeLiftPotential L a β hNf Xf V B Yf U) ε| ≤ C₁) ∧
      (∀ U ε, |deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) ε| ≤ C₂) := by
  obtain ⟨G₁, G₂, C₁, C₂, h1, h2, hc1, hc2, hb1, hb2⟩ := treeLift_data L a β hNf Xf V B Yf
  have hD1 : ∀ (U : Link4D Nf → carrierRange L) (ε : ℝ),
      HasDerivAt (treeLiftPotential L a β hNf Xf V B Yf U) (G₁ 0 U ε) ε := by
    intro U ε
    have h := h1 0 U ε
    rw [potential_zero_start L a β hNf Xf V B Yf U] at h
    exact h
  have hderiv : ∀ U : Link4D Nf → carrierRange L,
      deriv (treeLiftPotential L a β hNf Xf V B Yf U) = G₁ 0 U :=
    fun U ↦ funext fun ε ↦ (hD1 U ε).deriv
  have hderiv2 : ∀ U : Link4D Nf → carrierRange L,
      deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) = G₂ 0 U := by
    intro U
    rw [hderiv U]
    exact funext fun ε ↦ (h2 0 U ε).deriv
  refine ⟨C₁, C₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U ε
    rw [hderiv U]
    exact hD1 U ε
  · intro U ε
    rw [hderiv2 U, hderiv U]
    exact h2 0 U ε
  · have hf : (fun U ↦ deriv (treeLiftPotential L a β hNf Xf V B Yf U) 0) =
        fun U ↦ G₁ 0 U 0 := funext fun U ↦ by rw [hderiv U]
    rw [hf]
    exact hc1 0 0
  · have hf : (fun U ↦ deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) 0) =
        fun U ↦ G₂ 0 U 0 := funext fun U ↦ by rw [hderiv2 U]
    rw [hf]
    exact hc2 0 0
  · intro U ε
    rw [hderiv U]
    exact hb1 0 U ε
  · intro U ε
    rw [hderiv2 U]
    exact hb2 0 U ε

/-- **`TRL4` (`hessFormAt_eq_of_treeRightLift`).** THE HESSIAN FORM OF THE INTEGRATED SLICE
    ALONG THE TREE RIGHT LIFT. For every field `Yf` of tangent vectors of the fine links that
    vanishes on the tree links: the form at the coarse field `V` is the fibre mean of the second
    derivative at `0` of the potential along the joint move minus the fibre variance of the
    first, mean and variance under the kernel at `V`. -/
theorem hessFormAt_eq_of_treeRightLift (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L)
    (hY : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Yf e = 0) :
    hessFormAt (carrierRange L) a β Nf (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B B =
      softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) 0) -
        softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ deriv (treeLiftPotential L a β hNf Xf V B Yf U) 0) := by
  obtain ⟨G₁, G₂, C₁, C₂, h1, h2, hc1, hc2, hb1, hb2⟩ := treeLift_data L a β hNf Xf V B Yf
  obtain ⟨hd, hdd⟩ := movedAlong_derivatives_of_flow
    (fibrePotentialAt (carrierRange L) (Nf := Nf) a β
      (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B)
    (treeLift L hNf Yf) (treeLift_add L hNf Yf hY) G₁ G₂ h1 h2
  have hmain := hessFormAt_eq_of_lift (carrierRange L) (continuous_matrixPlaq L) a β
    (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B
    (T := treeLift L hNf Yf) (continuous_treeLift L hNf Yf)
    (measurePreserving_treeLift L hNf Yf hY) (treeLift_zero L hNf Yf)
    (J := fun s W ↦ G₁ s W 0) (J₂ := fun s W ↦ G₂ s W 0)
    (fun t ↦ hc1 t 0) (fun t ↦ hc2 t 0) (C1 := C₁) (C2 := C₂)
    (fun t U ↦ hb1 t U 0) (fun t U ↦ hb2 t U 0) hd hdd
  have hD1 : ∀ (U : Link4D Nf → carrierRange L) (ε : ℝ),
      HasDerivAt (treeLiftPotential L a β hNf Xf V B Yf U) (G₁ 0 U ε) ε := by
    intro U ε
    have h := h1 0 U ε
    rw [potential_zero_start L a β hNf Xf V B Yf U] at h
    exact h
  have hderiv : ∀ U : Link4D Nf → carrierRange L,
      deriv (treeLiftPotential L a β hNf Xf V B Yf U) = G₁ 0 U :=
    fun U ↦ funext fun ε ↦ (hD1 U ε).deriv
  have hJ : (fun U ↦ deriv (treeLiftPotential L a β hNf Xf V B Yf U) 0) =
      fun U ↦ G₁ 0 U 0 := funext fun U ↦ by rw [hderiv U]
  have hJ₂ : (fun U ↦ deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) 0) =
      fun U ↦ G₂ 0 U 0 := funext fun U ↦ by
    rw [hderiv U]
    exact (h2 0 U 0).deriv
  rw [hJ, hJ₂]
  exact hmain

/-- **`TRL4` (`hessFormAt_le_of_treeRightLift`).** THE UPPER SIDE FOR EVERY LIFT: the form is at
    most the fibre mean of the second derivative at `0` of the potential along the joint
    move. -/
theorem hessFormAt_le_of_treeRightLift (a β : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L)
    (hY : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Yf e = 0) :
    hessFormAt (carrierRange L) a β Nf (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) V B B ≤
      softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
        (fun U ↦ deriv (deriv (treeLiftPotential L a β hNf Xf V B Yf U)) 0) := by
  obtain ⟨C₁, C₂, _, _, hcJ, _, _, _⟩ := treeLiftPotential_regular L a β hNf Xf V B Yf
  have hκc : Continuous (fun U : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) a V
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V :=
    fun U ↦ stapledBlockKer_pos (carrierRange L) (continuous_matrixPlaq L) a U V
  have hvar := softFibreVar_nonneg (continuous_matrixPlaq L) β hκc hκpos hcJ
  have h := hessFormAt_eq_of_treeRightLift L a β hNf Xf V B Yf hY
  linarith only [h, hvar]

end Range

end

end Aperanton.HessianOfTheIntegratedSliceAlongTheTreeRightLift4D
