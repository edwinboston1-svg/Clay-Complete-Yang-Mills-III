/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
import Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
import Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D

/-!
# A kernel that repairs small clusters first has the laws of a block step

Namespace `Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D`.

## What it binds

`StepKernel`, `kerOf` (root 2840): a kernel with one factor for each coarse link; `cubeRepair`,
`cubeRepair_gauge`, `continuous_cubeRepair`, `ConjLength` (the module
`RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D`): the repair of a fine field in one
cube; `dblSite4D`, `dblSite4D_injective`, `scaleBox4D`, `linkHaar4D`, `gaugeTransform4D`.

## What it holds

1. THE LAWS OF A KERNEL WITHOUT THE PRODUCT OVER THE COARSE LINKS: `FieldKernel`: positive,
   continuous in both fields together, a density in the coarse field, and with the same value when
   both fields are turned by one gauge change. They are kept by a cost (`costKernel`,
   `FieldKernel.cost_mass_pos`, `FieldKernel.withCost`) and by two steps one after the other
   (`compKernel`, `FieldKernel.comp`); a kernel with link factors has them
   (`fieldKernel_of_stepKernel`). They give for the weight of a step (`fieldStepWeight`):
   continuous, positive, gauge invariant, with the mass of the fine weight, the transpose, and two
   steps as one (`FieldKernel.continuous_right`, `FieldKernel.continuous_left`,
   `FieldKernel.continuous_weight`, `FieldKernel.weight_pos`, `FieldKernel.weight_gauge`,
   `FieldKernel.integral_weight`, `FieldKernel.transpose`, `fieldStepWeight_comp`; under them
   `integral_pos_of_pos`, `integral_gauge_change`).
2. A MIXTURE OF A KERNEL READ AT REPAIRED FIELDS HAS THE LAWS OF A KERNEL (`RepairFamily`,
   `mixKernel`, `FieldKernel.mix`): finitely many repairs `R i`, drawn with chances `w i U` that are
   continuous and do not see the gauge,

       k' (U, V) = Σ_i w_i (U) k (R_i U, V) .

   The mean of a function of the coarse field is the mean over the draws of its mean at the repaired
   field (`mixKernel_mean`), so a bound that holds at the repaired field of every draw holds for the
   mixture (`mixKernel_mean_le`); where one draw is sure and keeps the field, nothing is changed
   (`mixKernel_of_sure`; `RepairFamily.exists_pos`).
3. REPAIRS OF SEVERAL CUBES (`repairList`, `repairList_gauge`, `continuous_repairList`).
4. THE MARKS, OF FINITELY MANY KINDS, one threshold function `χ k` for each kind: every plaquette
   gets the mark `k` with the chance `χ k (f (U_p))`, one independently of the other (`markWeight`,
   `markWeight_nonneg`, `sum_markWeight`, `markWeight_turn`, `continuous_markWeight`,
   `markWeight_empty`); a set of marks that can occur holds every plaquette with `χ = 1` and none
   with `χ = 0` (`markWeight_ne_zero`). FOR EVERY RULE that reads a list of cubes from the marks
   this is a family of repairs (`repairFamily_marks`).
5. THE KERNEL THAT REPAIRS FIRST (`repairedKernel`) has the laws of a kernel
   (`fieldKernel_repairedKernel`), and at a clean field it is the kernel itself
   (`repairedKernel_of_clean`). THE LEVELS OF A LADDER of kernels with these laws
   (`fieldLadWeight`, `fieldLadWeight_top`, `fieldLadWeight_step`): the weight of every level is
   continuous, positive and gauge invariant (`fieldLadWeight_props`), the partition function is the
   same at every level (`integral_fieldLadWeight`), and two steps are one step with the composed
   kernel (`fieldLadWeight_two_steps`).

## From which hypotheses

A compact group with a second countable Hausdorff topology, a length `f` that conjugations keep,
continuous, and continuous functions `χ k` between zero and one. Nothing is asked of the rule
`cubes`.

## The names that this module holds

`FieldKernel`; `fieldStepWeight`; `costKernel`; `compKernel`; `integral_pos_of_pos`;
`integral_gauge_change`; `FieldKernel.continuous_right`; `FieldKernel.continuous_left`;
`fieldKernel_of_stepKernel`; `FieldKernel.cost_mass_pos`; `FieldKernel.withCost`;
`FieldKernel.comp`; `FieldKernel.continuous_weight`; `FieldKernel.weight_pos`;
`FieldKernel.transpose`; `FieldKernel.integral_weight`; `FieldKernel.weight_gauge`;
`fieldStepWeight_comp`; `RepairFamily`; `mixKernel`; `RepairFamily.exists_pos`;
`mixKernel_of_sure`; `mixKernel_mean`; `mixKernel_mean_le`; `FieldKernel.mix`; `repairList`;
`repairList_gauge`; `continuous_repairList`; `markWeight`; `markWeight_nonneg`; `sum_markWeight`;
`markWeight_turn`; `continuous_markWeight`; `markWeight_ne_zero`; `markWeight_empty`;
`repairFamily_marks`; `repairedKernel`; `fieldLadWeight`; `fieldLadWeight_top`;
`fieldLadWeight_step`; `fieldKernel_repairedKernel`; `repairedKernel_of_clean`;
`fieldLadWeight_props`; `integral_fieldLadWeight`; `fieldLadWeight_two_steps`.

## The domain of the statement

Every kernel with the laws of Section 1, so every kernel of a ladder of root 2840, every torus of
four dimensions and every rule that reads cubes from marks.

## The proof

The positivity, the mass and the gauge law pass through a finite mean whose chances do not see the
gauge, because every repair turns with the gauge changes. The chances add up to one since
`∏ (χ_p + (1 - χ_p)) = 1`. The weight of a step reads a kernel through its integrals alone, so its
laws need no product over the coarse links.

## The constants at the values the hypotheses force

No number enters.

## The controls

`χ = 0`: no mark, the kernel itself. A rule without cubes: the kernel itself. The forged claim says
that a field with every plaquette marked is left alone: it is false for a rule that repairs a cube
in which the field is not flat.

## The row

The ladders of root 2840 ask a kernel that is a product over the coarse links. A step that looks at
a cluster before it averages is not of this form in the fine field, but it is a finite mean of such
kernels at repaired fields, and the laws of the levels need nothing more.

## The field it works towards

The block step that leaves no trace of a small isolated rough cluster (`ANSWERS_AND_ROUTE.md`,
"Repair, then average"), for the chance of a rough place of a level at every outside, which the
one-step theorem (root 2900) reads as `hσ`, for the second premise of the end theorem of SU(2)
(root 2769).
-/

set_option autoImplicit false

namespace Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D (dblSite4D_injective)
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
  (StepKernel)
open Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D

noncomputable section

/-! ## Section 1. The laws of a kernel as a function of the two fields -/

/-- **(1) `FieldKernel`.** THE LAWS OF THE KERNEL OF A BLOCK STEP, as a function of the fine and the
    coarse field: positive, continuous in both together, a density in the coarse field, and with
    the same value when the fine field is turned by a gauge change and the coarse field by the same
    change read at the sites `σ x`. No product over the coarse links is asked. -/
structure FieldKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (σ : Site4D Nc → Site4D Nf)
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) : Prop where
  pos : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G), 0 < K U V
  cont : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦ K p.1 p.2
  mass : ∀ U : Link4D Nf → G, ∫ V : Link4D Nc → G, K U V ∂(linkHaar4D G Nc) = 1
  turn : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G) (V : Link4D Nc → G),
    K (gaugeTransform4D g U) (gaugeTransform4D (g ∘ σ) V) = K U V

/-- **(1) `fieldStepWeight`.** The weight of a step with the kernel `K` at the fine weight `W`. -/
def fieldStepWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ)
    (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G, K U V * W U ∂(linkHaar4D G Nf)

/-- **(1) `costKernel`.** A kernel with a factor `c` of the coarse field, over the mass of the
    factor. -/
def costKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ)
    (c : (Link4D Nc → G) → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  c V * K U V / ∫ X : Link4D Nc → G, c X * K U X ∂(linkHaar4D G Nc)

/-- **(1) `compKernel`.** TWO STEPS ONE AFTER THE OTHER: `K'` from the fine field to the middle one
    and `K` from there to the coarse one. -/
def compKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nm Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nm μ)] (K' : (Link4D Nf → G) → (Link4D Nm → G) → ℝ)
    (K : (Link4D Nm → G) → (Link4D Nc → G) → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∫ X : Link4D Nm → G, K' U X * K X V ∂(linkHaar4D G Nm)

section Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The integral of a positive continuous function of the fields is positive. -/
theorem integral_pos_of_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hp : ∀ X, 0 < F X) : 0 < ∫ X : Link4D N → G, F X ∂(linkHaar4D G N) := by
  have hs : Function.support F = Set.univ := Set.eq_univ_of_forall fun X ↦ (hp X).ne'
  rw [integral_pos_iff_support_of_nonneg (fun X ↦ (hp X).le)
    (integrable_continuous_linkHaar4D G hF), hs, linkHaar4D_univ]
  exact zero_lt_one

omit [T2Space G] in
/-- The integral over the fields does not see a gauge change of the variable. -/
theorem integral_gauge_change {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (g : Site4D N → G)
    (F : (Link4D N → G) → ℝ) :
    ∫ U : Link4D N → G, F (gaugeTransform4D g U) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  have hmp : MeasurePreserving (gaugeHomeomorph4D G (N := N) g).toMeasurableEquiv
      (linkHaar4D G N) (linkHaar4D G N) := measurePreserving_gaugeTransform4D G (N := N) g
  exact hmp.integral_comp (gaugeHomeomorph4D G (N := N) g).toMeasurableEquiv.measurableEmbedding F

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {σ : Site4D Nc → Site4D Nf}
  {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}

omit [T2Space G] [SecondCountableTopology G] in
theorem FieldKernel.continuous_right (h : FieldKernel G σ K) (U : Link4D Nf → G) :
    Continuous fun V : Link4D Nc → G ↦ K U V :=
  h.cont.comp (continuous_const.prodMk continuous_id)

omit [T2Space G] [SecondCountableTopology G] in
theorem FieldKernel.continuous_left (h : FieldKernel G σ K) (V : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ K U V :=
  h.cont.comp (continuous_id.prodMk continuous_const)

omit [T2Space G] [SecondCountableTopology G] in
/-- A kernel with one factor for each coarse link (root 2840) has these laws, with the doubled
    sites for the sites `σ x`. -/
theorem fieldKernel_of_stepKernel [∀ μ, NeZero (Nf μ)] {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ}
    {k : Link4D Nc → (Link4D Nf → G) → G → ℝ} {Rd : Link4D Nc → Finset (Site4D Nc)}
    (h : StepKernel G hNf k Rd) :
    FieldKernel G (dblSite4D (Nc := Nc) (Nf := Nf)) (kerOf k) where
  pos := h.link.kerOf_pos
  cont := h.cont
  mass := h.mass
  turn := h.turn

/-- The mass of a positive factor is positive. -/
theorem FieldKernel.cost_mass_pos (h : FieldKernel G σ K) {c : (Link4D Nc → G) → ℝ}
    (hc : Continuous c) (hp : ∀ V, 0 < c V) (U : Link4D Nf → G) :
    0 < ∫ X : Link4D Nc → G, c X * K U X ∂(linkHaar4D G Nc) :=
  integral_pos_of_pos (hc.mul (h.continuous_right U)) fun X ↦ mul_pos (hp X) (h.pos U X)

/-- **(1) `FieldKernel.withCost`.** A KERNEL WITH A COST HAS THE LAWS OF A KERNEL. -/
theorem FieldKernel.withCost [∀ μ, NeZero (Nf μ)] (h : FieldKernel G σ K)
    {c : (Link4D Nc → G) → ℝ}
    (hc : Continuous c) (hp : ∀ V, 0 < c V)
    (hg : ∀ (γ : Site4D Nc → G) (V : Link4D Nc → G), c (gaugeTransform4D γ V) = c V) :
    FieldKernel G σ (costKernel G K c) where
  pos U V := div_pos (mul_pos (hp V) (h.pos U V)) (h.cost_mass_pos hc hp U)
  cont := by
    have hF : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦ c p.2 * K p.1 p.2 :=
      (hc.comp continuous_snd).mul h.cont
    have hm : Continuous fun U : Link4D Nf → G ↦
        ∫ X : Link4D Nc → G, c X * K U X ∂(linkHaar4D G Nc) :=
      continuous_integral_compact (linkHaar4D G Nc) (fun U X ↦ c X * K U X) hF
    exact hF.div (hm.comp continuous_fst) fun p ↦ (h.cost_mass_pos hc hp p.1).ne'
  mass U := by
    unfold costKernel
    rw [integral_div]
    exact div_self (h.cost_mass_pos hc hp U).ne'
  turn g U V := by
    have e : ∫ X : Link4D Nc → G, c X * K (gaugeTransform4D g U) X ∂(linkHaar4D G Nc) =
        ∫ X : Link4D Nc → G, c X * K U X ∂(linkHaar4D G Nc) := by
      refine (integral_gauge_change (g ∘ σ)
        (fun X ↦ c X * K (gaugeTransform4D g U) X)).symm.trans
          (integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_))
      change c (gaugeTransform4D (g ∘ σ) X) *
        K (gaugeTransform4D g U) (gaugeTransform4D (g ∘ σ) X) = c X * K U X
      rw [hg, h.turn]
    unfold costKernel
    rw [e, hg, h.turn]

/-- **(1) `FieldKernel.comp`.** TWO STEPS ONE AFTER THE OTHER HAVE THE LAWS OF A KERNEL, the gauge
    change being read at the sites `σ' (σ x)`. -/
theorem FieldKernel.comp [∀ μ, NeZero (Nf μ)] {Nm : Fin 4 → ℕ} [∀ μ, NeZero (Nm μ)]
    {σ' : Site4D Nm → Site4D Nf} {σ₁ : Site4D Nc → Site4D Nm}
    {K' : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {K₁ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (h' : FieldKernel G σ' K')
    (h : FieldKernel G σ₁ K₁) : FieldKernel G (σ' ∘ σ₁) (compKernel G K' K₁) where
  pos U V := integral_pos_of_pos ((h'.continuous_right U).mul (h.continuous_left V)) fun X ↦
    mul_pos (h'.pos U X) (h.pos X V)
  cont := continuous_integral_compact (linkHaar4D G Nm)
    (fun (p : (Link4D Nf → G) × (Link4D Nc → G)) (X : Link4D Nm → G) ↦ K' p.1 X * K₁ X p.2)
    ((h'.cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (h.cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  mass U := by
    have hF : Continuous fun p : (Link4D Nc → G) × (Link4D Nm → G) ↦ K' U p.2 * K₁ p.2 p.1 :=
      ((h'.continuous_right U).comp continuous_snd).mul
        (h.cont.comp (continuous_snd.prodMk continuous_fst))
    have hi : Integrable (fun p : (Link4D Nc → G) × (Link4D Nm → G) ↦ K' U p.2 * K₁ p.2 p.1)
        ((linkHaar4D G Nc).prod (linkHaar4D G Nm)) :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold compKernel
    rw [integral_integral_swap hi, ← h'.mass U]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    change ∫ V : Link4D Nc → G, K' U X * K₁ X V ∂(linkHaar4D G Nc) = K' U X
    rw [integral_const_mul, h.mass, mul_one]
  turn g U V := by
    unfold compKernel
    refine (integral_gauge_change (g ∘ σ') (fun X ↦ K' (gaugeTransform4D g U) X *
      K₁ X (gaugeTransform4D (g ∘ (σ' ∘ σ₁)) V))).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_))
    change K' (gaugeTransform4D g U) (gaugeTransform4D (g ∘ σ') X) *
      K₁ (gaugeTransform4D (g ∘ σ') X) (gaugeTransform4D ((g ∘ σ') ∘ σ₁) V) = K' U X * K₁ X V
    rw [h'.turn, h.turn]

variable [∀ μ, NeZero (Nf μ)]

/-- **(1) `FieldKernel.continuous_weight`.** The weight of a step is continuous. -/
theorem FieldKernel.continuous_weight (h : FieldKernel G σ K) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) : Continuous (fieldStepWeight G K W) :=
  continuous_integral_compact (linkHaar4D G Nf)
    (fun (V : Link4D Nc → G) (U : Link4D Nf → G) ↦ K U V * W U)
    ((h.cont.comp (continuous_snd.prodMk continuous_fst)).mul (hW.comp continuous_snd))

/-- **(1) `FieldKernel.weight_pos`.** The weight of a step is positive. -/
theorem FieldKernel.weight_pos (h : FieldKernel G σ K) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hp : ∀ U, 0 < W U) (V : Link4D Nc → G) :
    0 < fieldStepWeight G K W V :=
  integral_pos_of_pos ((h.continuous_left V).mul hW) fun U ↦ mul_pos (h.pos U V) (hp U)

omit [T2Space G] in
/-- **(1) `FieldKernel.transpose`.** A function of the coarse field under the weight of the step is
    its mean over the coarse fields under the fine weight. -/
theorem FieldKernel.transpose (h : FieldKernel G σ K) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) {H : (Link4D Nc → G) → ℝ} (hH : Continuous H) :
    (∫ V : Link4D Nc → G, fieldStepWeight G K W V * H V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U * (∫ V : Link4D Nc → G, K U V * H V ∂(linkHaar4D G Nc))
        ∂(linkHaar4D G Nf) := by
  have hc : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ K p.2 p.1 * W p.2 * H p.1 :=
    ((h.cont.comp (continuous_snd.prodMk continuous_fst)).mul (hW.comp continuous_snd)).mul
      (hH.comp continuous_fst)
  have hi : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ K p.2 p.1 * W p.2 * H p.1)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold fieldStepWeight
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  ring

omit [T2Space G] in
/-- **(1) `FieldKernel.integral_weight`.** A step keeps the mass of the fine weight. -/
theorem FieldKernel.integral_weight (h : FieldKernel G σ K) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) :
    (∫ V : Link4D Nc → G, fieldStepWeight G K W V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf) := by
  have k := h.transpose hW (H := fun _ ↦ 1) continuous_const
  simp only [mul_one] at k
  rw [k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [h.mass U, mul_one]

omit [T2Space G] in
/-- **(1) `FieldKernel.weight_gauge`.** The weight of a step is gauge invariant when the fine weight
    is, for an injective map `σ`. -/
theorem FieldKernel.weight_gauge (h : FieldKernel G σ K) (hσ : Function.Injective σ)
    {W : (Link4D Nf → G) → ℝ}
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (γ : Site4D Nc → G) (V : Link4D Nc → G) :
    fieldStepWeight G K W (gaugeTransform4D γ V) = fieldStepWeight G K W V := by
  obtain ⟨g, hgc⟩ : ∃ g : Site4D Nf → G, g ∘ σ = γ :=
    ⟨Function.extend σ γ 1, funext fun x ↦ hσ.extend_apply γ 1 x⟩
  unfold fieldStepWeight
  refine (integral_gauge_change g (fun U ↦ K U (gaugeTransform4D γ V) * W U)).symm.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_))
  change K (gaugeTransform4D g U) (gaugeTransform4D γ V) * W (gaugeTransform4D g U) = K U V * W U
  rw [← hgc, h.turn g U V, hWi g U]

omit [T2Space G] in
/-- **(1) `fieldStepWeight_comp`.** The weight after two steps is the one of the composed kernel. -/
theorem fieldStepWeight_comp {Nm : Fin 4 → ℕ} [∀ μ, NeZero (Nm μ)] {σ' : Site4D Nm → Site4D Nf}
    {σ₁ : Site4D Nc → Site4D Nm} {K' : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {K₁ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (h' : FieldKernel G σ' K')
    (h : FieldKernel G σ₁ K₁) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (V : Link4D Nc → G) :
    fieldStepWeight G (compKernel G K' K₁) W V =
      fieldStepWeight G K₁ (fieldStepWeight G K' W) V := by
  have hF : Continuous fun p : (Link4D Nf → G) × (Link4D Nm → G) ↦
      K' p.1 p.2 * K₁ p.2 V * W p.1 :=
    (h'.cont.mul ((h.continuous_left V).comp continuous_snd)).mul (hW.comp continuous_fst)
  have hi : Integrable (fun p : (Link4D Nf → G) × (Link4D Nm → G) ↦
      K' p.1 p.2 * K₁ p.2 V * W p.1) ((linkHaar4D G Nf).prod (linkHaar4D G Nm)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ U : Link4D Nf → G, (∫ X : Link4D Nm → G, K' U X * K₁ X V ∂(linkHaar4D G Nm)) * W U =
      ∫ X : Link4D Nm → G, K' U X * K₁ X V * W U ∂(linkHaar4D G Nm) := fun U ↦
    (integral_mul_const _ _).symm
  unfold fieldStepWeight compKernel
  simp only [e]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  ring

end Kernel

/-! ## Section 2. A mixture of kernels read at repaired fields -/

/-- **(2) `RepairFamily`.** Finitely many repairs `R i` of the fine field, drawn with the chances
    `w i U`: the chances are continuous, not negative, add up to one and do not see the gauge; every
    repair is continuous and turns with the gauge changes. -/
structure RepairFamily {G : Type*} [Group G] [TopologicalSpace G] {Nf : Fin 4 → ℕ} {ι : Type*}
    [Fintype ι] (w : ι → (Link4D Nf → G) → ℝ)
    (R : ι → (Link4D Nf → G) → Link4D Nf → G) : Prop where
  w_cont : ∀ i, Continuous (w i)
  w_nonneg : ∀ i U, 0 ≤ w i U
  w_sum : ∀ U, ∑ i, w i U = 1
  w_turn : ∀ i (g : Site4D Nf → G) (U : Link4D Nf → G), w i (gaugeTransform4D g U) = w i U
  R_cont : ∀ i, Continuous (R i)
  R_turn : ∀ i (g : Site4D Nf → G) (U : Link4D Nf → G),
    R i (gaugeTransform4D g U) = gaugeTransform4D g (R i U)

/-- **(2) `mixKernel`.** The kernel `K` read at the repaired field, averaged over the draw of the
    repair. -/
def mixKernel {G : Type*} {Nc Nf : Fin 4 → ℕ} {ι : Type*} [Fintype ι]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (w : ι → (Link4D Nf → G) → ℝ)
    (R : ι → (Link4D Nf → G) → Link4D Nf → G) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∑ i, w i U * K (R i U) V

section Mix

variable {G : Type*} [Group G] [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ} {ι : Type*} [Fintype ι]
  {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} {w : ι → (Link4D Nf → G) → ℝ}
  {R : ι → (Link4D Nf → G) → Link4D Nf → G}

/-- Some repair has a positive chance. -/
theorem RepairFamily.exists_pos (hR : RepairFamily w R) (U : Link4D Nf → G) :
    ∃ i, 0 < w i U := by
  by_contra h
  have h0 : ∑ i, w i U = 0 := Finset.sum_eq_zero fun i _ ↦
    le_antisymm (not_lt.1 fun hi ↦ h ⟨i, hi⟩) (hR.w_nonneg i U)
  rw [hR.w_sum U] at h0
  exact one_ne_zero h0

/-- **(2) `mixKernel_of_sure`.** AT A FIELD WITH NOTHING TO REPAIR THE MIXTURE IS THE KERNEL: if one
    repair has the chance one and keeps the field, nothing is changed. -/
theorem mixKernel_of_sure (hR : RepairFamily w R) {i₀ : ι} {U : Link4D Nf → G}
    (h1 : w i₀ U = 1) (h2 : R i₀ U = U) (V : Link4D Nc → G) : mixKernel K w R U V = K U V := by
  classical
  have h3 : ∀ i, i ≠ i₀ → w i U = 0 := by
    intro i hi
    have k := hR.w_sum U
    rw [← Finset.add_sum_erase _ (fun i ↦ w i U) (Finset.mem_univ i₀)] at k
    have k0 : ∑ i ∈ Finset.univ.erase i₀, w i U = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hR.w_nonneg i U).1 k0 i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  unfold mixKernel
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [h3 i hi, zero_mul])
    fun h ↦ absurd (Finset.mem_univ i₀) h, h1, h2, one_mul]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (Nc μ)] {σ : Site4D Nc → Site4D Nf}

/-- **(2) `mixKernel_mean`.** DRAW, REPAIR, AVERAGE: the mean of a function of the coarse field
    under the mixture is the mean over the draws of its mean under the kernel at the repaired
    field. -/
theorem mixKernel_mean (hK : FieldKernel G σ K) {H : (Link4D Nc → G) → ℝ} (hH : Continuous H)
    (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, mixKernel K w R U V * H V ∂(linkHaar4D G Nc) =
      ∑ i, w i U * ∫ V : Link4D Nc → G, K (R i U) V * H V ∂(linkHaar4D G Nc) := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun V : Link4D Nc → G ↦ w i U * (K (R i U) V * H V)) (linkHaar4D G Nc) :=
    fun i _ ↦ (integrable_continuous_linkHaar4D G
      ((hK.continuous_right (R i U)).mul hH)).const_mul (w i U)
  have e : ∀ V : Link4D Nc → G,
      mixKernel K w R U V * H V = ∑ i, w i U * (K (R i U) V * H V) := fun V ↦ by
    unfold mixKernel
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  simp only [e]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- **(2) `mixKernel_mean_le`.** A bound of the mean at the repaired field of every draw that can
    occur is a bound of the mean under the mixture. -/
theorem mixKernel_mean_le (hK : FieldKernel G σ K) (hR : RepairFamily w R)
    {H : (Link4D Nc → G) → ℝ} (hH : Continuous H) {U : Link4D Nf → G} {a : ℝ}
    (h : ∀ i, w i U ≠ 0 → ∫ V : Link4D Nc → G, K (R i U) V * H V ∂(linkHaar4D G Nc) ≤ a) :
    ∫ V : Link4D Nc → G, mixKernel K w R U V * H V ∂(linkHaar4D G Nc) ≤ a := by
  rw [mixKernel_mean hK hH U]
  calc ∑ i, w i U * ∫ V : Link4D Nc → G, K (R i U) V * H V ∂(linkHaar4D G Nc)
      ≤ ∑ i, w i U * a := Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : w i U = 0
        · rw [hi, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h i hi) (hR.w_nonneg i U)
    _ = a := by rw [← Finset.sum_mul, hR.w_sum U, one_mul]

/-- **(2) `FieldKernel.mix`.** A MIXTURE OF A KERNEL READ AT REPAIRED FIELDS HAS THE LAWS OF A
    KERNEL. -/
theorem FieldKernel.mix (hK : FieldKernel G σ K) (hR : RepairFamily w R) :
    FieldKernel G σ (mixKernel K w R) where
  pos U V := by
    obtain ⟨i, hi⟩ := hR.exists_pos U
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hR.w_nonneg j U) (hK.pos _ V).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (hK.pos _ V)⟩
  cont := by
    unfold mixKernel
    exact continuous_finsetSum _ fun i _ ↦ ((hR.w_cont i).comp continuous_fst).mul
      (hK.cont.comp (((hR.R_cont i).comp continuous_fst).prodMk continuous_snd))
  mass U := by
    have k := mixKernel_mean (w := w) (R := R) hK (H := fun _ ↦ 1) continuous_const U
    simp only [mul_one, hK.mass] at k
    rw [k, hR.w_sum U]
  turn g U V := by
    unfold mixKernel
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hR.w_turn i g U, hR.R_turn i g U, hK.turn g]

end Mix

/-! ## Section 3. Repairs of several cubes, one after the other -/

section Cubes

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- **(3) `repairList`.** The repairs of the cubes of a list, one after the other. -/
def repairList : List (Site4D N × ℕ) → (Link4D N → G) → Link4D N → G
  | [], U => U
  | c :: l, U => cubeRepair c.1 c.2 (repairList l U)

theorem repairList_gauge [∀ μ, NeZero (N μ)] (g : Site4D N → G) (U : Link4D N → G) :
    ∀ l : List (Site4D N × ℕ),
      repairList l (gaugeTransform4D g U) = gaugeTransform4D g (repairList l U)
  | [] => rfl
  | c :: l => by
      change cubeRepair c.1 c.2 (repairList l (gaugeTransform4D g U)) =
        gaugeTransform4D g (cubeRepair c.1 c.2 (repairList l U))
      rw [repairList_gauge g U l, cubeRepair_gauge]

theorem continuous_repairList [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ l : List (Site4D N × ℕ),
      Continuous (repairList l : (Link4D N → G) → Link4D N → G)
  | [] => continuous_id
  | c :: l => (continuous_cubeRepair c.1 c.2).comp (continuous_repairList l)

/-! ## Section 4. The marks -/

variable [∀ μ, NeZero (N μ)] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **(4) `markWeight`.** THE CHANCE OF A SET OF MARKS: for every kind `k` every plaquette is marked
    with the chance `χ k (f (U_p))`, one independently of the other. -/
def markWeight (χ : κ → ℝ → ℝ) (f : G → ℝ) (m : Finset (κ × Plaquette4D N)) (U : Link4D N → G) :
    ℝ :=
  (∏ q ∈ m, χ q.1 (f (plaquetteHolonomy4D U q.2))) *
    ∏ q ∈ Finset.univ \ m, (1 - χ q.1 (f (plaquetteHolonomy4D U q.2)))

theorem markWeight_nonneg {χ : κ → ℝ → ℝ} (h0 : ∀ k r, 0 ≤ χ k r) (h1 : ∀ k r, χ k r ≤ 1)
    (f : G → ℝ) (m : Finset (κ × Plaquette4D N)) (U : Link4D N → G) : 0 ≤ markWeight χ f m U :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ h0 _ _)
    (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.2 (h1 _ _))

theorem sum_markWeight (χ : κ → ℝ → ℝ) (f : G → ℝ) (U : Link4D N → G) :
    ∑ m : Finset (κ × Plaquette4D N), markWeight χ f m U = 1 := by
  have h := Finset.prod_add
    (fun q : κ × Plaquette4D N ↦ χ q.1 (f (plaquetteHolonomy4D U q.2)))
    (fun q ↦ 1 - χ q.1 (f (plaquetteHolonomy4D U q.2))) Finset.univ
  rw [Finset.powerset_univ] at h
  unfold markWeight
  rw [← h]
  exact Finset.prod_eq_one fun q _ ↦ by ring

theorem markWeight_turn (χ : κ → ℝ → ℝ) {f : G → ℝ} (hf : ConjLength f)
    (m : Finset (κ × Plaquette4D N)) (g : Site4D N → G) (U : Link4D N → G) :
    markWeight χ f m (gaugeTransform4D g U) = markWeight χ f m U := by
  have e : ∀ p, f (plaquetteHolonomy4D (gaugeTransform4D g U) p) =
      f (plaquetteHolonomy4D U p) := fun p ↦ by
    rw [plaquetteHolonomy4D_gaugeTransform, hf.conj]
  unfold markWeight
  simp only [e]

theorem continuous_markWeight [TopologicalSpace G] [IsTopologicalGroup G] {χ : κ → ℝ → ℝ}
    (hχ : ∀ k, Continuous (χ k)) {f : G → ℝ} (hf : Continuous f)
    (m : Finset (κ × Plaquette4D N)) :
    Continuous (markWeight χ f m : (Link4D N → G) → ℝ) := by
  have h : ∀ q : κ × Plaquette4D N,
      Continuous fun U : Link4D N → G ↦ χ q.1 (f (plaquetteHolonomy4D U q.2)) := fun q ↦
    (hχ q.1).comp (hf.comp (continuous_plaquetteHolonomy4D G q.2))
  unfold markWeight
  exact (continuous_finsetProd _ fun q _ ↦ h q).mul
    (continuous_finsetProd _ fun q _ ↦ continuous_const.sub (h q))

/-- **(4) `markWeight_ne_zero`.** A set of marks that can occur holds for each kind every plaquette
    with `χ = 1` and none with `χ = 0`. -/
theorem markWeight_ne_zero {χ : κ → ℝ → ℝ} {f : G → ℝ} {m : Finset (κ × Plaquette4D N)}
    {U : Link4D N → G} (h : markWeight χ f m U ≠ 0) (q : κ × Plaquette4D N) :
    (q ∈ m → χ q.1 (f (plaquetteHolonomy4D U q.2)) ≠ 0) ∧
      (q ∉ m → χ q.1 (f (plaquetteHolonomy4D U q.2)) ≠ 1) := by
  constructor
  · intro hq h0
    refine h ?_
    unfold markWeight
    rw [Finset.prod_eq_zero hq h0, zero_mul]
  · intro hq h1
    refine h ?_
    unfold markWeight
    rw [Finset.prod_eq_zero (i := q) (s := Finset.univ \ m)
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hq⟩) (by rw [h1, sub_self]), mul_zero]

/-- No plaquette with `χ > 0`: no mark, surely. -/
theorem markWeight_empty {χ : κ → ℝ → ℝ} {f : G → ℝ} {U : Link4D N → G}
    (h : ∀ k p, χ k (f (plaquetteHolonomy4D U p)) = 0) : markWeight χ f ∅ U = 1 := by
  unfold markWeight
  rw [Finset.prod_empty, one_mul]
  exact Finset.prod_eq_one fun q _ ↦ by rw [h q.1 q.2, sub_zero]

/-- **(4) `repairFamily_marks`.** FOR EVERY RULE that reads a list of cubes from the marks, the draw
    of the marks and the repairs of these cubes are a family of repairs. -/
theorem repairFamily_marks [TopologicalSpace G] [IsTopologicalGroup G] {χ : κ → ℝ → ℝ}
    (hχ : ∀ k, Continuous (χ k)) (h0 : ∀ k r, 0 ≤ χ k r) (h1 : ∀ k r, χ k r ≤ 1) {f : G → ℝ}
    (hf : ConjLength f) (hfc : Continuous f)
    (cubes : Finset (κ × Plaquette4D N) → List (Site4D N × ℕ)) :
    RepairFamily (G := G) (fun m ↦ markWeight χ f m) fun m ↦ repairList (cubes m) where
  w_cont m := continuous_markWeight hχ hfc m
  w_nonneg m U := markWeight_nonneg h0 h1 f m U
  w_sum U := sum_markWeight χ f U
  w_turn m g U := markWeight_turn χ hf m g U
  R_cont m := continuous_repairList (cubes m)
  R_turn m g U := repairList_gauge g U (cubes m)

end Cubes

/-! ## Section 5. Repair first, then average: the kernel and the levels of a ladder -/

/-- **(5) `repairedKernel`.** THE KERNEL THAT REPAIRS FIRST: draw the marks of the fine field,
    repair the cubes that the rule `cubes` reads from them, and take the kernel `K` at the repaired
    field. -/
def repairedKernel {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (χ : κ → ℝ → ℝ) (f : G → ℝ)
    (cubes : Finset (κ × Plaquette4D Nf) → List (Site4D Nf × ℕ))
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) : (Link4D Nf → G) → (Link4D Nc → G) → ℝ :=
  mixKernel K (fun m ↦ markWeight χ f m) fun m ↦ repairList (cubes m)

/-- **(5) `fieldLadWeight`.** THE WEIGHT OF THE LEVEL `k` of a ladder of the depth `r` with the
    kernels `K j` from the level `j + 1` to the level `j`: `W r` at the level `r`, and the weight of
    one step at a level below it. -/
def fieldLadWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (K : (j : ℕ) → (Link4D (scaleBox4D (j + 1) Nc) → G) → (Link4D (scaleBox4D j Nc) → G) → ℝ)
    (W : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ) (r k : ℕ) :
    (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then fieldStepWeight G (K k) (fieldLadWeight G Nc K W r (k + 1)) else W k
termination_by r - k

section Ladder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem fieldLadWeight_top (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (K : (j : ℕ) → (Link4D (scaleBox4D (j + 1) Nc) → G) → (Link4D (scaleBox4D j Nc) → G) → ℝ)
    (W : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ) (r : ℕ) :
    fieldLadWeight G Nc K W r r = W r := by
  rw [fieldLadWeight]
  simp

theorem fieldLadWeight_step (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (K : (j : ℕ) → (Link4D (scaleBox4D (j + 1) Nc) → G) → (Link4D (scaleBox4D j Nc) → G) → ℝ)
    (W : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ) {r k : ℕ} (hk : k < r) :
    fieldLadWeight G Nc K W r k =
      fieldStepWeight G (K k) (fieldLadWeight G Nc K W r (k + 1)) := by
  conv_lhs => rw [fieldLadWeight]
  simp [hk]

variable [T2Space G] [SecondCountableTopology G]

/-- **(5) `fieldKernel_repairedKernel`.** THE KERNEL THAT REPAIRS FIRST HAS THE LAWS OF A KERNEL,
    for every rule that reads the cubes from the marks. -/
theorem fieldKernel_repairedKernel {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {σ : Site4D Nc → Site4D Nf} {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK : FieldKernel G σ K) {κ : Type*} [Fintype κ] [DecidableEq κ] {χ : κ → ℝ → ℝ}
    (hχ : ∀ k, Continuous (χ k)) (h0 : ∀ k r, 0 ≤ χ k r) (h1 : ∀ k r, χ k r ≤ 1) {f : G → ℝ}
    (hf : ConjLength f) (hfc : Continuous f)
    (cubes : Finset (κ × Plaquette4D Nf) → List (Site4D Nf × ℕ)) :
    FieldKernel G σ (repairedKernel χ f cubes K) :=
  hK.mix (repairFamily_marks hχ h0 h1 hf hfc cubes)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G] in
/-- **(5) `repairedKernel_of_clean`.** AT A CLEAN FIELD IT IS THE KERNEL ITSELF. -/
theorem repairedKernel_of_clean {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {χ : κ → ℝ → ℝ} (hχ : ∀ k, Continuous (χ k)) (h0 : ∀ k r, 0 ≤ χ k r)
    (h1 : ∀ k r, χ k r ≤ 1) {f : G → ℝ} (hf : ConjLength f) (hfc : Continuous f)
    {cubes : Finset (κ × Plaquette4D Nf) → List (Site4D Nf × ℕ)} (hc : cubes ∅ = [])
    {U : Link4D Nf → G} (hU : ∀ k p, χ k (f (plaquetteHolonomy4D U p)) = 0)
    (V : Link4D Nc → G) :
    repairedKernel χ f cubes K U V = K U V := by
  refine mixKernel_of_sure (i₀ := ∅) (repairFamily_marks hχ h0 h1 hf hfc cubes)
    (markWeight_empty hU) ?_ V
  rw [hc]
  rfl

/-- **(5) `fieldLadWeight_props`.** THE WEIGHT OF EVERY LEVEL IS CONTINUOUS, POSITIVE AND GAUGE
    INVARIANT, for kernels with the laws of Section 1. -/
theorem fieldLadWeight_props (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {K : (j : ℕ) → (Link4D (scaleBox4D (j + 1) Nc) → G) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hK : ∀ j, FieldKernel G
      (dblSite4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)) (K j))
    {W : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ} (hW : ∀ j, Continuous (W j))
    (hp : ∀ j V, 0 < W j V) (hg : ∀ j (γ : Site4D (scaleBox4D j Nc) → G)
      (V : Link4D (scaleBox4D j Nc) → G), W j (gaugeTransform4D γ V) = W j V) (r k : ℕ) :
    Continuous (fieldLadWeight G Nc K W r k) ∧ (∀ V, 0 < fieldLadWeight G Nc K W r k V) ∧
      ∀ (γ : Site4D (scaleBox4D k Nc) → G) (V : Link4D (scaleBox4D k Nc) → G),
        fieldLadWeight G Nc K W r k (gaugeTransform4D γ V) = fieldLadWeight G Nc K W r k V := by
  by_cases hk : k < r
  · obtain ⟨c1, p1, g1⟩ := fieldLadWeight_props Nc hK hW hp hg r (k + 1)
    rw [fieldLadWeight_step Nc K W hk]
    exact ⟨(hK k).continuous_weight c1, (hK k).weight_pos c1 p1,
      (hK k).weight_gauge (dblSite4D_injective fun _ ↦ rfl) g1⟩
  · have e : fieldLadWeight G Nc K W r k = W k := by
      rw [fieldLadWeight]
      simp [hk]
    rw [e]
    exact ⟨hW k, hp k, hg k⟩
termination_by r - k

/-- **(5) `integral_fieldLadWeight`.** THE PARTITION FUNCTION IS THE SAME AT EVERY LEVEL. -/
theorem integral_fieldLadWeight (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {K : (j : ℕ) → (Link4D (scaleBox4D (j + 1) Nc) → G) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hK : ∀ j, FieldKernel G
      (dblSite4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)) (K j))
    {W : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ} (hW : ∀ j, Continuous (W j))
    (hp : ∀ j V, 0 < W j V) (hg : ∀ j (γ : Site4D (scaleBox4D j Nc) → G)
      (V : Link4D (scaleBox4D j Nc) → G), W j (gaugeTransform4D γ V) = W j V) (r : ℕ) :
    ∀ n k : ℕ, k + n = r →
      (∫ V : Link4D (scaleBox4D k Nc) → G, fieldLadWeight G Nc K W r k V
          ∂(linkHaar4D G (scaleBox4D k Nc))) =
        ∫ U : Link4D (scaleBox4D r Nc) → G, W r U ∂(linkHaar4D G (scaleBox4D r Nc)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = r := by omega
    rw [fieldLadWeight_top]
  | succ n ih =>
    intro k hk
    rw [fieldLadWeight_step Nc K W (by omega : k < r),
      (hK k).integral_weight (fieldLadWeight_props Nc hK hW hp hg r (k + 1)).1]
    exact ih (k + 1) (by omega)

/-- **(5) `fieldLadWeight_two_steps`.** Two steps of the ladder are one step with the composed
    kernel. -/
theorem fieldLadWeight_two_steps (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {K : (j : ℕ) → (Link4D (scaleBox4D (j + 1) Nc) → G) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hK : ∀ j, FieldKernel G
      (dblSite4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)) (K j))
    {W : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ} (hW : ∀ j, Continuous (W j))
    (hp : ∀ j V, 0 < W j V) (hg : ∀ j (γ : Site4D (scaleBox4D j Nc) → G)
      (V : Link4D (scaleBox4D j Nc) → G), W j (gaugeTransform4D γ V) = W j V) {r k : ℕ}
    (hk : k + 1 < r) :
    fieldLadWeight G Nc K W r k =
      fieldStepWeight G (compKernel G (K (k + 1)) (K k)) (fieldLadWeight G Nc K W r (k + 2)) := by
  funext V
  rw [fieldLadWeight_step Nc K W (by omega : k < r), fieldLadWeight_step Nc K W hk]
  exact (fieldStepWeight_comp (hK (k + 1)) (hK k)
    (fieldLadWeight_props Nc hK hW hp hg r (k + 2)).1 V).symm

end Ladder

end

end Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
