/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
/-!
# The second derivative of a gauge function of a simple group at the unit is one real kernel

Namespace
`Aperanton.SecondDerivativeOfAGaugeFunctionOfASimpleGroupAtTheUnitFieldIsOneRealKernel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `atLink` (root 2688): a smooth function of a matrix link field unchanged by the gauge
transformations near the unit, and the direction with one value at one link; `rightDers`, `brk`
(root 2684): the derivatives along right moves and the bracket; `PerfectWith` (root 2712),
`carrierSet`, `perfectWith_carrier` (root 2726): the Lie algebra of a compact simple group is
spanned by its brackets; `NearMat` (root 2794): the second derivative at a field near a multiple of
a kernel, entry by entry; `adInvariant_bilinear_schur_unique`: a symmetric invariant bilinear form
of a compact simple Lie algebra is a multiple of the inner product.

## What it proves

1. `invariant_brk_comm`, `invariant_comm`: AN INVARIANT BILINEAR FORM ON A PERFECT LIE ALGEBRA IS
   SYMMETRIC: against a bracket its antisymmetric part is symmetric in two arguments and changes its
   sign with two others.
2. `secondBil`, `linkBil`: the second derivative of a smooth function at a field as a bilinear
   map of the two directions, and of the two values at two links. `rightDers_constTurn`,
   `linkBil_invariant`: AT THE UNIT FIELD THE SECOND DERIVATIVE OF A GAUGE FUNCTION ALONG TWO
   LINKS IS AN INVARIANT BILINEAR FORM of the two values, from the constant gauge
   transformations.
3. `rightDers_links_one`: THE SCHUR STEP. For every compact simple group the second derivative
   at the unit field along `a` at the link `l` and `b` at the link `e` is one number of the
   two links times the inner product of `a` and `b`; the number is the second derivative along
   any one direction of the size one at both links. `rightDers_one_eq_matForm`: THE SECOND
   DERIVATIVE AT THE UNIT FIELD IS THE FORM OF ONE REAL KERNEL OF THE LINKS.
   `rightDers_links_one_symm`: the kernel is symmetric.
4. `nearMat_one_iff`: the second derivative at the unit field is near `κ q` in the sense of
   root 2794 exactly when its kernel is, entry by entry. `rightDers_one_sub_eq_matForm`: it is
   `κ` times the form of `q` plus the form of the difference of its kernel to `κ q`.

## The row

Root 2794 compares the second derivative of a level with a kernel through the values of the group,
root 2782 reads real kernels of the links, and root 2786 gives the tower as a real kernel. Here the
second derivative of a level at the unit field is itself one real kernel, for every compact simple
group at once, so the two are compared as kernels.

## The constants at the values the hypotheses force

The statements are identities: they carry no constant. The one normalisation is `frobInner T T = 1`
for the direction at which the kernel is read, and `exists_unit_direction` gives such a direction in
every group of the class.

## The controls

For a function that reads one plaquette of its field the kernel has its entries at the four links
of that plaquette alone. The bilinear form of a Lie algebra of the dimension one is symmetric with
no bracket at all, and there `PerfectWith` is the hypothesis that leaves it out: the statement is
one on simple groups.

## The field it works towards

The member `form` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.80 and 24.83): the kernel of the second derivative of a level at the unit field is
compared with a multiple of the kernel of the classical tower, and the difference is read by root
2782. With it the chart modulus of the weight of every level (the ingredient (iii-a) of root 845)
through `su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`invariant_brk_comm`; `invariant_comm`; `secondBil`; `linkBil`; `linkBil_apply`;
`brk_const_atLink`; `rightDers_constTurn`; `linkBil_invariant`; `exists_unit_direction`;
`rightDers_links_one`; `rightDers_one_eq_matForm`; `rightDers_links_one_symm`; `frobNorm_unit`;
`sum_atLink_atLink`; `nearMat_one_iff`; `rightDers_one_sub_eq_matForm`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every lattice of four dimensions with nonzero
sides; every smooth gauge function of its link fields; section 1 for every perfect Lie algebra of
matrices in a normed ring.
-/

set_option autoImplicit false

namespace Aperanton.SecondDerivativeOfAGaugeFunctionOfASimpleGroupAtTheUnitFieldIsOneRealKernel4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
open Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (brk rightDer rightDers rightDer_add_dir rightDer_smul_dir rightDer_zero_dir rightDer_comm
    linDer_add_fun linDer_const_mul_fun linDer_zero_fun contDiff_rightDer
    rightDers_append_latticeGrad4D brkDers_cons brkDers_singleton)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun atLink atLink_same atLink_ne atLink_mem rightDers_expand)
open Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D (PerfectWith)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (carrierSet perfectWith_carrier)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
  (NearMat)

/-! ## Section 1. An invariant bilinear form on a perfect Lie algebra is symmetric -/

section Invariant

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] {T₀ : Submodule ℝ M}

/-- **AN INVARIANT BILINEAR FORM AGAINST A BRACKET IS SYMMETRIC**: the difference
    `B [x, y] z - B z [x, y]` is symmetric in its last two arguments by the invariance and changes
    its sign with the first two, so it vanishes. -/
theorem invariant_brk_comm (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (had : ∀ c ∈ T₀, ∀ a ∈ T₀, ∀ b ∈ T₀, B (brk c a) b + B a (brk c b) = 0) {x y z : M}
    (hx : x ∈ T₀) (hy : y ∈ T₀) (hz : z ∈ T₀) : B (brk x y) z = B z (brk x y) := by
  have e : ∀ u v : M, brk v u = -brk u v := fun u v ↦ (neg_sub (u * v) (v * u)).symm
  have h1 := had y hy x hx z hz
  have h2 := had z hz x hx y hy
  have h3 := had x hx z hz y hy
  rw [e x y] at h1
  rw [e x z, e y z] at h2
  simp only [map_neg, LinearMap.neg_apply] at h1 h2
  linarith

/-- **AN INVARIANT BILINEAR FORM ON A PERFECT LIE ALGEBRA IS SYMMETRIC.** -/
theorem invariant_comm {γ : ℝ} (hP : PerfectWith T₀ γ) (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (had : ∀ c ∈ T₀, ∀ a ∈ T₀, ∀ b ∈ T₀, B (brk c a) b + B a (brk c b) = 0) {a b : M}
    (ha : a ∈ T₀) (hb : b ∈ T₀) : B a b = B b a := by
  obtain ⟨n, c, d, hcd, hsum, -⟩ := hP a ha
  have e1 : B (∑ j, brk (c j) (d j)) b = ∑ j, B (brk (c j) (d j)) b := by
    rw [map_sum, LinearMap.sum_apply]
  have e2 : B b (∑ j, brk (c j) (d j)) = ∑ j, B b (brk (c j) (d j)) := map_sum (B b) _ _
  rw [hsum, e1, e2]
  exact Finset.sum_congr rfl fun j _ ↦ invariant_brk_comm B had (hcd j).1 (hcd j).2 hb

end Invariant

/-! ## Section 2. The second derivative at a field as a bilinear map of the directions -/

section Form

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  {F : (Link4D N → M) → ℝ}

/-- **The second derivative of a smooth function at a field**, as a bilinear map of the two fields
    of directions. -/
def secondBil (hF : ContDiff ℝ ∞ F) (U : Link4D N → M) :
    (Link4D N → M) →ₗ[ℝ] (Link4D N → M) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Z ↦ rightDers [X, Z] F U)
    (fun X X' Z ↦ rightDer_add_dir X X' (rightDer Z F) U)
    (fun c X Z ↦ rightDer_smul_dir c X (rightDer Z F) U)
    (fun X Z Z' ↦ by
      have e : rightDer (Z + Z') F = fun V ↦ rightDer Z F V + rightDer Z' F V :=
        funext fun V ↦ rightDer_add_dir Z Z' F V
      change rightDer X (rightDer (Z + Z') F) U = _
      rw [e]
      exact linDer_add_fun (contDiff_rightDer hF Z) (contDiff_rightDer hF Z') _ U)
    fun c X Z ↦ by
      have e : rightDer (c • Z) F = fun V ↦ c * rightDer Z F V :=
        funext fun V ↦ rightDer_smul_dir c Z F V
      change rightDer X (rightDer (c • Z) F) U = _
      rw [e]
      exact linDer_const_mul_fun (contDiff_rightDer hF Z) c _ U

/-- The second derivative along two links, as a bilinear map of the two values. -/
def linkBil (hF : ContDiff ℝ ∞ F) (U : Link4D N → M) (l e : Link4D N) :
    M →ₗ[ℝ] M →ₗ[ℝ] ℝ :=
  (secondBil hF U).compl₁₂ (LinearMap.single ℝ (fun _ : Link4D N ↦ M) l)
    (LinearMap.single ℝ (fun _ : Link4D N ↦ M) e)

theorem linkBil_apply (hF : ContDiff ℝ ∞ F) (U : Link4D N → M) (l e : Link4D N) (a b : M) :
    linkBil hF U l e a b = rightDers [atLink l a, atLink e b] F U := rfl

omit [NormedAlgebra ℝ M] in
theorem brk_const_atLink (c a : M) (l : Link4D N) :
    brk (fun _ : Link4D N ↦ c) (atLink l a) = atLink l (brk c a) := by
  funext e
  change c * atLink l a e - atLink l a e * c = atLink l (brk c a) e
  by_cases he : e = l
  · rw [he, atLink_same, atLink_same]
    rfl
  · rw [atLink_ne he, atLink_ne he, mul_zero, zero_mul, sub_zero]

variable [CompleteSpace M] {S₀ : Set M} {T₀ : Submodule ℝ M}

/-- **THE SECOND DERIVATIVE OF A GAUGE FUNCTION AT THE UNIT FIELD UNDER THE CONSTANT CONJUGATIONS**,
    at the first order: for two fields of directions the brackets with one direction `c` at every
    link cancel. -/
theorem rightDers_constTurn (hF : GaugeFun F S₀ T₀) (h1 : (1 : M) ∈ S₀) {c : M} (hc : c ∈ T₀)
    {X Z : Link4D N → M} (hX : ∀ e, X e ∈ T₀) (hZ : ∀ e, Z e ∈ T₀) :
    rightDers [brk (fun _ : Link4D N ↦ c) X, Z] F 1 +
      rightDers [X, brk (fun _ : Link4D N ↦ c) Z] F 1 = 0 := by
  have h := rightDers_append_latticeGrad4D hF.smooth hF.move h1 hF.inv (φ := fun _ ↦ c)
    (fun _ ↦ hc) [X, Z] (fun Y hY e ↦ by
      rcases List.mem_cons.mp hY with h' | h'
      · rw [h']
        exact hX e
      · rw [List.mem_singleton.mp h']
        exact hZ e)
  have e0 : latticeGrad4D (fun _ : Site4D N ↦ c) = 0 := funext fun _ ↦ sub_self c
  have e1 : rightDers ([X, Z] ++ [0]) F 1 = 0 := by
    change rightDer X (rightDer Z (rightDer 0 F)) 1 = 0
    have k1 : rightDer (0 : Link4D N → M) F = fun _ ↦ (0 : ℝ) :=
      funext fun U ↦ rightDer_zero_dir F U
    have k2 : rightDer Z (fun _ : Link4D N → M ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) :=
      funext fun U ↦ linDer_zero_fun _ U
    rw [k1, k2]
    exact linDer_zero_fun _ 1
  rw [e0, e1, brkDers_cons, brkDers_singleton] at h
  exact h.symm

/-- The invariance of the second derivative along two links at the unit field. -/
theorem linkBil_invariant (hF : GaugeFun F S₀ T₀) (h1 : (1 : M) ∈ S₀) (l e : Link4D N) :
    ∀ c ∈ T₀, ∀ a ∈ T₀, ∀ b ∈ T₀, linkBil hF.smooth 1 l e (brk c a) b +
      linkBil hF.smooth 1 l e a (brk c b) = 0 := fun c hc a ha b hb ↦ by
  have h := rightDers_constTurn hF h1 hc (atLink_mem l ha) (atLink_mem e hb)
  rw [brk_const_atLink, brk_const_atLink] at h
  exact h

end Form

/-! ## Section 3. For a compact simple group the second derivative at the unit is one real kernel -/

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- The group has a direction of the size one. -/
theorem exists_unit_direction : ∃ T ∈ 𝔤, frobInner T T = 1 := by
  have h3 : 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
    lt_of_lt_of_le (by norm_num) (three_le_finrank_lieTangent L)
  refine ⟨_, (canonicalLieBasis L ⟨0, h3⟩).2, ?_⟩
  rw [frobInner_self_eq_frobNorm_sq, (isFrobOrthonormal_canonicalLieBasis L).1 ⟨0, h3⟩, one_pow]

variable {L} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
  {F : (Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {T : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}

/-- **THE SCHUR STEP.** For a gauge function of a compact simple group the second derivative at the
    unit field along the directions `a` at the link `l` and `b` at the link `e` is one number of the
    two links times the inner product of `a` and `b`; the number is the second derivative along any
    direction `T` of the size one at both links. -/
theorem rightDers_links_one (hF : GaugeFun F (carrierSet L) 𝔤) (hT : T ∈ 𝔤)
    (hT1 : frobInner T T = 1) (l e : Link4D N) {a b : 𝓜} (ha : a ∈ 𝔤) (hb : b ∈ 𝔤) :
    rightDers [atLink l a, atLink e b] F 1 =
      rightDers [atLink l T, atLink e T] F 1 * frobInner a b := by
  have had := linkBil_invariant hF ⟨1, rfl⟩ l e
  obtain ⟨κ, hκ⟩ := adInvariant_bilinear_schur_unique L
    (fun a b ↦ linkBil hF.smooth 1 l e a b)
    (fun X hX Y hY ↦ invariant_comm (perfectWith_carrier L) _ had hX hY)
    (fun X₁ _ X₂ _ Y _ ↦ by rw [map_add, LinearMap.add_apply])
    (fun c X _ Y _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun Z hZ X hX Y hY ↦ had Z hZ X hX Y hY)
  have k1 : rightDers [atLink l a, atLink e b] F 1 = κ * frobInner a b := hκ a ha b hb
  have k2 : rightDers [atLink l T, atLink e T] F 1 = κ * frobInner T T := hκ T hT T hT
  rw [k1, k2, hT1, mul_one]

/-- **THE SECOND DERIVATIVE OF A GAUGE FUNCTION AT THE UNIT FIELD IS THE FORM OF ONE REAL KERNEL OF
    THE LINKS**, through the inner product of the directions, for every compact simple group. -/
theorem rightDers_one_eq_matForm (hF : GaugeFun F (carrierSet L) 𝔤) (hT : T ∈ 𝔤)
    (hT1 : frobInner T T = 1) {x y : Link4D N → 𝓜} (hx : ∀ e, x e ∈ 𝔤) (hy : ∀ e, y e ∈ 𝔤) :
    rightDers [x, y] F 1 = matForm (frobBil L.repDim)
      (fun l e ↦ rightDers [atLink l T, atLink e T] F 1) x y := by
  have h1 : rightDers [x, y] F 1 = ∑ l, rightDers [atLink l (x l), y] F 1 :=
    congrFun (rightDers_expand hF.smooth [] [y] x) 1
  rw [h1]
  unfold matForm
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h2 : rightDers [atLink l (x l), y] F 1 =
      ∑ e, rightDers [atLink l (x l), atLink e (y e)] F 1 :=
    congrFun (rightDers_expand hF.smooth [atLink l (x l)] [] y) 1
  rw [h2]
  exact Finset.sum_congr rfl fun e _ ↦ rightDers_links_one hF hT hT1 l e (hx l) (hy e)

/-- The kernel is symmetric. -/
theorem rightDers_links_one_symm (hF : GaugeFun F (carrierSet L) 𝔤) (l e : Link4D N) :
    rightDers [atLink l T, atLink e T] F 1 = rightDers [atLink e T, atLink l T] F 1 := by
  have h0 : brk (atLink l T) (atLink e T) = 0 := by
    funext e'
    change atLink l T e' * atLink e T e' - atLink e T e' * atLink l T e' = 0
    by_cases h1 : e' = l
    · by_cases h2 : e' = e
      · rw [← h1, ← h2, sub_self]
      · rw [atLink_ne h2, mul_zero, zero_mul, sub_zero]
    · rw [atLink_ne h1, mul_zero, zero_mul, sub_zero]
  have h := rightDer_comm hF.smooth (atLink l T) (atLink e T) 1
  rw [h0, rightDer_zero_dir, add_zero] at h
  exact h

/-! ## Section 4. The distance of the second derivative from a real kernel, entry by entry -/

theorem frobNorm_unit (hT1 : frobInner T T = 1) : frobNorm T = 1 := by
  have h := frobInner_self_eq_frobNorm_sq T
  rw [hT1] at h
  have h0 := frobNorm_nonneg T
  nlinarith

/-- A double sum over the links read at two links. -/
theorem sum_atLink_atLink (f : Link4D N → Link4D N → ℝ) (i j : Link4D N)
    (h : ∀ i' j', i' ≠ i ∨ j' ≠ j → f i' j' = 0) : ∑ i', ∑ j', f i' j' = f i j := by
  rw [Finset.sum_eq_single i (fun i' _ hi ↦ Finset.sum_eq_zero fun j' _ ↦ h i' j' (Or.inl hi))
    fun hi ↦ absurd (Finset.mem_univ i) hi]
  exact Finset.sum_eq_single j (fun j' _ hj ↦ h i j' (Or.inr hj))
    fun hj ↦ absurd (Finset.mem_univ j) hj

/-- **THE SECOND DERIVATIVE AT THE UNIT FIELD IS NEAR `κ q` IN THE SENSE OF ROOT 2794 EXACTLY WHEN
    ITS KERNEL IS, ENTRY BY ENTRY.** -/
theorem nearMat_one_iff (hF : GaugeFun F (carrierSet L) 𝔤) (hT : T ∈ 𝔤) (hT1 : frobInner T T = 1)
    {κ : ℝ} {q e : Link4D N → Link4D N → ℝ} : NearMat L F 1 κ q e ↔
      ∀ i j, |rightDers [atLink i T, atLink j T] F 1 - κ * q i j| ≤ e i j := by
  have hn := frobNorm_unit hT1
  constructor
  · intro h i j
    have h1 := h (atLink i T) (atLink j T) (atLink_mem i hT) (atLink_mem j hT)
    have e1 : matForm (frobBil L.repDim) q (atLink i T) (atLink j T) = q i j := by
      have k1 := sum_atLink_atLink (fun i' j' ↦ q i' j' *
        frobBil L.repDim (atLink i T i') (atLink j T j')) i j fun i' j' hij ↦ by
          rcases hij with hi | hj
          · rw [atLink_ne hi, map_zero, LinearMap.zero_apply, mul_zero]
          · rw [atLink_ne hj, map_zero, mul_zero]
      refine k1.trans ?_
      rw [atLink_same, atLink_same, frobBil_apply, hT1, mul_one]
    have e2 : ∑ i', ∑ j', e i' j' * (frobNorm (atLink i T i') * frobNorm (atLink j T j')) =
        e i j := by
      have k1 := sum_atLink_atLink (fun i' j' ↦ e i' j' *
        (frobNorm (atLink i T i') * frobNorm (atLink j T j'))) i j fun i' j' hij ↦ by
          rcases hij with hi | hj
          · rw [atLink_ne hi, frobNorm_zero, zero_mul, mul_zero]
          · rw [atLink_ne hj, frobNorm_zero, mul_zero, mul_zero]
      refine k1.trans ?_
      rw [atLink_same, atLink_same, hn, mul_one, mul_one]
    rw [e1, e2] at h1
    exact h1
  · intro h x y hx hy
    have e1 : rightDers [x, y] F 1 - κ * matForm (frobBil L.repDim) q x y =
        matForm (frobBil L.repDim)
          (fun i j ↦ rightDers [atLink i T, atLink j T] F 1 - κ * q i j) x y := by
      rw [rightDers_one_eq_matForm hF hT hT1 hx hy]
      unfold matForm
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e1]
    exact (abs_matForm_frob_le _ x y).trans (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j)
        (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))

/-- **The second derivative at the unit field through the difference of its kernel to `κ q`.** -/
theorem rightDers_one_sub_eq_matForm (hF : GaugeFun F (carrierSet L) 𝔤) (hT : T ∈ 𝔤)
    (hT1 : frobInner T T = 1) (κ : ℝ) (q : Link4D N → Link4D N → ℝ) {x y : Link4D N → 𝓜}
    (hx : ∀ e, x e ∈ 𝔤) (hy : ∀ e, y e ∈ 𝔤) :
    rightDers [x, y] F 1 = κ * matForm (frobBil L.repDim) q x y + matForm (frobBil L.repDim)
      (fun i j ↦ rightDers [atLink i T, atLink j T] F 1 - κ * q i j) x y := by
  rw [rightDers_one_eq_matForm hF hT hT1 hx hy]
  unfold matForm
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Group

end

end Aperanton.SecondDerivativeOfAGaugeFunctionOfASimpleGroupAtTheUnitFieldIsOneRealKernel4D
