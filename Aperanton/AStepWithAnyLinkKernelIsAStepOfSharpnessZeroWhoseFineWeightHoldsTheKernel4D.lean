/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ScreensOfTheWeightOfAStepFromTheScreensOfItsFineWeightAlongAChainOfRegions4D
import Aperanton.HealingAtEveryOutsideFromACleaningOnABallWhoseRadiusTheFieldChooses4D

/-!
# A step with any link kernel is a step of sharpness zero whose fine weight holds the kernel

Namespace `Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D`.

## What it binds

`stapledBlockKer`, `stepStapledWeight` (roots 469, 491): the kernel and the weight of the stapled
block step, for every positive continuous fine weight; `stepSetCondExpectW` (root 2591): the mean
over a set of fine links at a fixed outside; `RelativeW`, `RelativeW.abs_cov_step_le` (root 2624):
the relative mixing of such a mean and the covariance it gives;
`stepSetCondExpectW_weighted_enclosure`, `stepSetCondExpectW_larger_enclosure` (root 2616): the
enclosures of a mean against a weight of the outside; `RegionChain`, `FineScreens`,
`relativeW_of_chain` (root 2738): the relative mixing across a chain of regions;
`stepSetCondExpectW_forall_rough_le` (root 2761): the healing at every outside.

## What it proves

1. THE HELD WEIGHT (`kerOf`, `heldWeight`). A kernel with one factor for each coarse link,
   `K(U, V) = ∏ ℓ, k ℓ U (V ℓ)`, `U` the fine field and `V` the coarse field. At a fixed coarse
   field the kernel times the fine weight is one function of the fine field: a fine weight.
2. THE LAWS OF A KERNEL (`LinkKernel`). Every factor is positive and continuous in `U`, keeps its
   value under the gauge changes that are the unit at the corners of the blocks, and the factor of
   the coarse link `ℓ` reads the fine links based in a finite set `R ℓ` of blocks. The held weight
   is then positive, continuous and gauge invariant; the quotient of the kernels at two coarse
   fields reads the tree gauge on the blocks of the changed links (`LinkKernel.kerQuot_reads`); the
   kernel splits with no error across a neighbourhood of a region
   (`LinkKernel.kerOf_exchange_of_regions`), so that the held weight has the screens of the fine
   weight, with the same two numbers (`LinkKernel.fineScreens_held`).
3. THE STEP (`stepStapledWeight_held`, `weightCondFluctExpect_held`). At the sharpness zero the
   stapled kernel is the constant one. The step with the kernel `k` at the coarse field `V` is the
   stapled step of sharpness zero at the held weight, its weight and its means. Every statement on
   a step at any fine weight and one coarse field is a statement on the step with any link kernel.
4. FOUR COARSE FIELDS (`LinkKernel.abs_log_kerStepWeight_fourPoint_le`). From the relative mixing
   `δ` of the held weight at ONE coarse field `V00`: for a change of coarse links that read `Λ_F`
   and a change of coarse links that read a region disjoint from `Λ_T`,

       |log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 δ.

   Along a chain of regions the bound is `M lam ^ c`, with the constant `M` of the screens of the
   fine weight (`LinkKernel.abs_log_kerStepWeight_fourPoint_le_of_chain`): the screens go from a
   weight to the weight of the next level with no loss, for every kernel. The covariance of two
   functions under the step: `LinkKernel.abs_cov_kerStep_le`.
5. HEALING AT EVERY OUTSIDE (`LinkKernel.setMean_forall_rough_le`), from a cleaning inequality for
   the kernel times the fine weight.
6. THE KERNEL OF AN ACTION (`LinkAction`, `actFactor`, `LinkAction.linkKernel`). An action
   `A ℓ U v`, continuous, invariant and local, gives the kernel `exp (A ℓ U v) / ∫ exp (A ℓ U ·)`,
   a density in the coarse field. Sums, means and combinations `(1 - t) A + t B` of actions are
   actions (`LinkAction.mix`, `LinkAction.mean`).
7. THE STAPLED STEP IS AN INSTANCE (`linkAction_stapled`, `kerOf_stapled`).

## The proof

In a mean over fine links with the coarse field held the kernel enters through the product
`K(U, V) W(U)` alone. A statement that moves `V` is read at one field: the weight at `V` over the
weight at `V00` is the mean at `V00` of the quotient of the two kernels, which reads the blocks of
the changed links; the relative mixing at `V00` encloses the mean of the first quotient and the mean
of the product of the two quotients.

## The row

Roots 2616, 2624, 2738 and 2761 are stated for the kernel of the stapled average. This module gives
them for every kernel with one factor for each coarse link: other averages of the fine field, among
them averages with all the symmetries of the cube and the averages between two given ones.

## The constants at the values the hypotheses force

The four-point bound is `2 δ`, twice the number of the relative mixing: the quotient of a mean to a
mean at another outside lies between `exp (- 2 δ)` and `exp (2 δ)`. Along a chain the numbers are
those of root 2738: `lam ≤ 1 / 512`, `M ≤ lam / 128`, `θ + q ≤ 2 lam ^ 2`, `D ≤ lam ^ 2 / 4`,
`D ≤ 4 M`; `M` is the same before and after the step.

## The controls

The stapled kernel: `kerOf_stapled` holds by unfolding, and the statements are those of roots 2616,
2624, 2738 and 2761. A kernel with the constant factor one: the held weight is the fine weight, the
weight of the step is a constant and the mixed difference is zero. `δ = 0`: the mean of a function
of `Λ_F` reads no outside, and the logarithm of the weight is a sum of two functions.

## The field it works towards

The mixed member (`cross`) of `LevelBounds` (root 2727) for a ladder whose average has all the
symmetries of the cube, or lies between that one and the stapled one; for the second invariant of
the quadratic form of a level (`margAniso`, root 2782), through `su2_chartModulusOfLevelWeights`
(root 2727) for the chart modulus of the weight of every level (the ingredient (iii-a) of root 845),
for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
complete statement for SU(2) (root 2769).

## The names it supplies

`kerOf`; `heldWeight`; `kerOf_mul_eq_of_exchange`; `LinkKernel`; `LinkKernel.kerOf_pos`;
`LinkKernel.continuous_kerOf`; `LinkKernel.kerOf_gauge`; `LinkKernel.continuous_held`;
`LinkKernel.held_pos`; `LinkKernel.held_inv`; `LinkKernel.kerQuot_reads`;
`LinkKernel.kerOf_exchange_of_regions`; `LinkKernel.fineScreens_held`; `kerStepWeight`;
`kerStepMean`; `stepStapledWeight_held`; `weightCondFluctExpect_held`; `stepSetCondExpectW_zero`;
`relativeW_zero_congr`; `LinkKernel.kerStepWeight_pos`; `kerStepMean_eq_div`;
`LinkKernel.abs_log_kerStepWeight_fourPoint_le`;
`LinkKernel.abs_log_kerStepWeight_fourPoint_le_of_chain`; `LinkKernel.abs_cov_kerStep_le`;
`LinkKernel.setMean_forall_rough_le`; `LinkAction`; `actNorm`; `actFactor`;
`LinkAction.continuous_exp`; `LinkAction.actNorm_pos`; `LinkAction.linkKernel`;
`LinkAction.integral_kerOf`; `LinkAction.mono`; `LinkAction.mix`; `LinkAction.mean`;
`linkAction_stapled`; `kerOf_stapled`.

## The domain of the statements

Every compact group with a countable basis, the boxes with doubled sides, every kernel with the laws
of `LinkKernel`, every positive continuous fine weight, invariant where a chain of regions is used.
-/

set_option autoImplicit false

namespace Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D (stapledLinkAct_congr_of_twoBlocks)
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
  (treeGaugeConfig treeGaugeConfig_eq_one_of_mem_treeLinkFinset
    stapledLinkAct_gaugeTransform4D_of_coarseGauge_one)
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_true_eq)
open Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
  (stepSetCondExpectW_weighted_enclosure stepSetCondExpectW_larger_enclosure
    readsTreeGaugeOn_patchLinks_regNonTree)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight stepStapledWeight_pos)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (weightCondFluctExpect)
open Aperanton.ScreensAlongAChainOfRegions4D (RegionChain goodCount FineScreens relativeW_of_chain)
open Aperanton.CleaningOnABallTheFieldChooses4D
  (stepSetIntegral_zero_eq stepSetCondExpectW_forall_rough_le)

noncomputable section

/-! ## Section 1. A kernel with one factor for each coarse link, and the weight that holds it -/

/-- **(1) `kerOf`.** THE KERNEL WITH THE LINK FACTORS `k`: the product over the coarse links `ℓ` of
    `k ℓ U (V ℓ)`, `U` the fine field and `V` the coarse field. -/
def kerOf {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∏ ℓ : Link4D Nc, k ℓ U (V ℓ)

/-- **(1) `heldWeight`.** THE FINE WEIGHT THAT HOLDS THE KERNEL at the coarse field `V`: the kernel
    at `V` times the fine weight, one function of the fine field. -/
def heldWeight {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (W : (Link4D Nf → G) → ℝ)
    (V : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  kerOf k U V * W U

/-- Four coarse fields that exchange their values link by link exchange the kernel with no
    error. -/
theorem kerOf_mul_eq_of_exchange {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (U : Link4D Nf → G)
    {V00 V10 V01 V11 : Link4D Nc → G}
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    kerOf k U V11 * kerOf k U V00 = kerOf k U V10 * kerOf k U V01 := by
  unfold kerOf
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rcases hex ℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact mul_comm _ _

/-- **(2) `LinkKernel`.** THE LAWS OF A KERNEL WITH LINK FACTORS: every factor is positive and
    continuous in the fine field, it keeps its value under every gauge change that is the unit at
    the corners of the blocks, and the factor of the coarse link `ℓ` reads the fine links based in
    the blocks `R ℓ`. -/
structure LinkKernel {G : Type*} [Group G] [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (R : Link4D Nc → Finset (Site4D Nc)) : Prop where
  pos : ∀ (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G), 0 < k ℓ U v
  cont : ∀ (ℓ : Link4D Nc) (v : G), Continuous fun U : Link4D Nf → G ↦ k ℓ U v
  gauge : ∀ (ℓ : Link4D Nc) (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
    ∀ (U : Link4D Nf → G) (v : G), k ℓ (gaugeTransform4D g U) v = k ℓ U v
  congr : ∀ (ℓ : Link4D Nc) (U U' : Link4D Nf → G),
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ R ℓ → U e = U' e) → ∀ v : G, k ℓ U v = k ℓ U' v

section Laws

variable {G : Type*} [Group G] [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  [∀ μ, NeZero (Nf μ)] {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ}
  {k : Link4D Nc → (Link4D Nf → G) → G → ℝ} {R : Link4D Nc → Finset (Site4D Nc)}

theorem LinkKernel.kerOf_pos (h : LinkKernel hNf k R) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    0 < kerOf k U V :=
  Finset.prod_pos fun ℓ _ ↦ h.pos ℓ U (V ℓ)

theorem LinkKernel.continuous_kerOf (h : LinkKernel hNf k R) (V : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ kerOf k U V :=
  continuous_finsetProd Finset.univ
    (f := fun (ℓ : Link4D Nc) (U : Link4D Nf → G) ↦ k ℓ U (V ℓ)) fun ℓ _ ↦ h.cont ℓ (V ℓ)

/-- The kernel keeps its value under a gauge change that is the unit at the corners of the
    blocks. -/
theorem LinkKernel.kerOf_gauge (h : LinkKernel hNf k R) {g : Site4D Nf → G}
    (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    kerOf k (gaugeTransform4D g U) V = kerOf k U V :=
  Finset.prod_congr rfl fun ℓ _ ↦ h.gauge ℓ g hg U (V ℓ)

/-- The weight that holds the kernel is continuous. -/
theorem LinkKernel.continuous_held (h : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (V : Link4D Nc → G) : Continuous (heldWeight k W V) :=
  (h.continuous_kerOf V).mul hW

/-- The weight that holds the kernel is positive. -/
theorem LinkKernel.held_pos (h : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G) (U : Link4D Nf → G) : 0 < heldWeight k W V U :=
  mul_pos (h.kerOf_pos U V) (hWpos U)

/-- The weight that holds the kernel keeps the invariance of the fine weight under the gauge
    changes inside the blocks. -/
theorem LinkKernel.held_inv (h : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U) (V : Link4D Nc → G)
    (g : Site4D Nf → G) (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) :
    heldWeight k W V (gaugeTransform4D g U) = heldWeight k W V U := by
  unfold heldWeight
  rw [h.kerOf_gauge hg, hW_inv g hg]

/-- **(2) `LinkKernel.kerQuot_reads`.** THE QUOTIENT OF THE KERNEL AT TWO COARSE FIELDS READS THE
    TREE GAUGE ON EVERY REGION THAT HOLDS THE BLOCKS `R ℓ` of each coarse link where the fields
    differ. -/
theorem LinkKernel.kerQuot_reads (h : LinkKernel hNf k R) {V V' : Link4D Nc → G}
    (Λ : Finset (Site4D Nc)) (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → R ℓ ⊆ Λ) :
    ReadsTreeGaugeOn hNf Λ fun U : Link4D Nf → G ↦ kerOf k U V' / kerOf k U V := by
  intro U₁ U₂ hu
  change kerOf k U₁ V' / kerOf k U₁ V = kerOf k U₂ V' / kerOf k U₂ V
  unfold kerOf
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : V' ℓ = V ℓ
  · rw [hℓ, div_self (h.pos _ _ _).ne', div_self (h.pos _ _ _).ne']
  have hag : ∀ f : Link4D Nf, fineBlock4D hNf f.1 ∈ R ℓ →
      treeGaugeConfig hNf U₁ f = treeGaugeConfig hNf U₂ f := fun f hf ↦ by
    by_cases ht : f ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [treeGaugeConfig_eq_one_of_mem_treeLinkFinset hNf U₁ f ht,
        treeGaugeConfig_eq_one_of_mem_treeLinkFinset hNf U₂ f ht]
    · exact hu ⟨f, ht⟩ (hV ℓ hℓ hf)
  have hi : ∀ v : G, k ℓ U₁ v = k ℓ U₂ v := fun v ↦
    calc k ℓ U₁ v = k ℓ (treeGaugeConfig hNf U₁) v :=
          (h.gauge ℓ _ (coarseGaugeOf_intraBlockTreeGauge hNf U₁) U₁ v).symm
      _ = k ℓ (treeGaugeConfig hNf U₂) v := h.congr ℓ _ _ hag v
      _ = k ℓ U₂ v := h.gauge ℓ _ (coarseGaugeOf_intraBlockTreeGauge hNf U₂) U₂ v
  rw [hi, hi]

/-- **(2) `LinkKernel.kerOf_exchange_of_regions`.** THE KERNEL SPLITS EXACTLY ACROSS A
    NEIGHBOURHOOD OF A REGION: a change of the fine links based in `Λ_a` and a change of the fine
    links based off `Λ_b`, where `Λ_b` holds `R ℓ` for every coarse link whose factor reads
    `Λ_a`, are exchanged with no error. -/
theorem LinkKernel.kerOf_exchange_of_regions (h : LinkKernel hNf k R) (V : Link4D Nc → G)
    {Λ_a Λ_b : Finset (Site4D Nc)}
    (hnb : ∀ ℓ : Link4D Nc, (∃ x ∈ R ℓ, x ∈ Λ_a) → R ℓ ⊆ Λ_b)
    {U00 U10 U01 U11 : Link4D Nf → G}
    (h10 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ_a → U10 e = U00 e)
    (h01 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ_b → U01 e = U00 e)
    (h11 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ_b → U11 e = U10 e)
    (h11' : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ_a → U11 e = U01 e) :
    kerOf k U11 V * kerOf k U00 V = kerOf k U10 V * kerOf k U01 V := by
  unfold kerOf
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ∃ x ∈ R ℓ, x ∈ Λ_a
  · have hin := hnb ℓ hℓ
    rw [h.congr ℓ U11 U10 (fun e he ↦ h11 e (hin he)) (V ℓ),
      h.congr ℓ U01 U00 (fun e he ↦ h01 e (hin he)) (V ℓ)]
  · have hout : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ R ℓ → fineBlock4D hNf e.1 ∉ Λ_a :=
      fun e he hmem ↦ hℓ ⟨_, he, hmem⟩
    rw [h.congr ℓ U11 U01 (fun e he ↦ h11' e (hout e he)) (V ℓ),
      h.congr ℓ U10 U00 (fun e he ↦ h10 e (hout e he)) (V ℓ), mul_comm]

/-- **(2) `LinkKernel.fineScreens_held`.** THE WEIGHT THAT HOLDS THE KERNEL HAS THE SCREENS OF THE
    FINE WEIGHT, with the same two numbers: along a chain of regions in which every step holds the
    blocks read by a factor, the kernel gives nothing to a mixed difference of the logarithm. -/
theorem LinkKernel.fineScreens_held (h : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G) {Λ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} {c : ℕ} {M θ : ℝ} (hmono : Monotone Λ)
    (hR : ∀ (j : ℕ) (ℓ : Link4D Nc), (∃ x ∈ R ℓ, x ∈ Λ j) → R ℓ ⊆ Λ (j + 1))
    (hscr : FineScreens hNf W Λ Good c M θ) :
    FineScreens hNf (heldWeight k W V) Λ Good c M θ := by
  intro i l hi hil hlc U00 U10 U01 U11 h10 h01 h11 h11' hgood
  have hsub : Λ (i + 1) ⊆ Λ l := hmono (Nat.succ_le_of_lt hil)
  have hker := h.kerOf_exchange_of_regions V (hR i) h10 (fun e he ↦ h01 e (hsub he))
    (fun e he ↦ h11 e (hsub he)) h11'
  have hlog : ∀ U : Link4D Nf → G,
      Real.log (heldWeight k W V U) = Real.log (kerOf k U V) + Real.log (W U) := fun U ↦
    Real.log_mul (h.kerOf_pos U V).ne' (hWpos U).ne'
  have hk := congrArg Real.log hker
  rw [Real.log_mul (h.kerOf_pos _ V).ne' (h.kerOf_pos _ V).ne',
    Real.log_mul (h.kerOf_pos _ V).ne' (h.kerOf_pos _ V).ne'] at hk
  have h1 := hscr i l hi hil hlc U00 U10 U01 U11 h10 h01 h11 h11' hgood
  have e : Real.log (kerOf k U11 V) + Real.log (W U11) -
        (Real.log (kerOf k U10 V) + Real.log (W U10)) -
        (Real.log (kerOf k U01 V) + Real.log (W U01)) +
        (Real.log (kerOf k U00 V) + Real.log (W U00)) =
      Real.log (W U11) - Real.log (W U10) - Real.log (W U01) + Real.log (W U00) := by linarith
  rw [hlog U11, hlog U10, hlog U01, hlog U00, e]
  exact h1

end Laws

/-! ## Section 2. The step with the kernel is the step of sharpness zero at the held weight -/

/-- **(3) `kerStepWeight`.** THE WEIGHT OF A STEP WITH THE KERNEL `k` at the coarse field `V`: the
    integral over the fine fields of the kernel times the fine weight. -/
def kerStepWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G, kerOf k U V * W U ∂(linkHaar4D G Nf)

/-- **(3) `kerStepMean`.** THE MEAN OF A FUNCTION OF THE FINE FIELD UNDER A STEP WITH THE KERNEL
    `k`, given the coarse field `V`. -/
def kerStepMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (W F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  (∫ U : Link4D Nf → G, kerOf k U V * W U * F U ∂(linkHaar4D G Nf)) / kerStepWeight G k W V

section Step

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {k : Link4D Nc → (Link4D Nf → G) → G → ℝ}
  {R : Link4D Nc → Finset (Site4D Nc)}

/-- **(3) `stepStapledWeight_held`.** The weight of the stapled step of sharpness zero at the held
    weight is the weight of the step with the kernel, at whatever coarse field it is read. -/
theorem stepStapledWeight_held (s : G → ℝ) (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (W : (Link4D Nf → G) → ℝ) (V V' : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s 0 (heldWeight k W V) V' =
      kerStepWeight G k W V := by
  unfold stepStapledWeight kerStepWeight heldWeight
  simp only [stapledBlockKer_zero, one_mul]

/-- **(3) `weightCondFluctExpect_held`.** The mean of the stapled step of sharpness zero at the
    held weight is the mean of the step with the kernel. -/
theorem weightCondFluctExpect_held (s : G → ℝ) (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (W F : (Link4D Nf → G) → ℝ) (V V' : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s 0 (heldWeight k W V) F V' =
      kerStepMean G k W F V := by
  unfold weightCondFluctExpect kerStepMean
  rw [stepStapledWeight_held]
  unfold stepStapledWeight heldWeight
  simp only [stapledBlockKer_zero, one_mul]

/-- **(3) `stepSetCondExpectW_zero`.** The mean over a set of links of a step of sharpness zero is
    the quotient of two integrals over the links of the set, of the weight times the function and of
    the weight: it reads neither the function under the action nor the coarse field. -/
theorem stepSetCondExpectW_zero {s : G → ℝ} (hs : Continuous s) (W F : (Link4D Nf → G) → ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (V : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s 0 W S F V U =
      (∫ u : Subtype S → G, W (patchLinks S u U) * F (patchLinks S u U)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) /
        ∫ u : Subtype S → G, W (patchLinks S u U)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
  rw [stepSetCondExpectW_eq_div G hs, stepSetIntegral_zero_eq, stepSetIntegral_zero_eq]
  simp only [stapledBlockKer_zero, one_mul]

/-- **(3) `relativeW_zero_congr`.** The relative mixing of a step of sharpness zero is a statement
    on its fine weight alone. -/
theorem relativeW_zero_congr {s s' : G → ℝ} (hs : Continuous s) (hs' : Continuous s')
    {W : (Link4D Nf → G) → ℝ} {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T]
    {δ : ℝ} {V V' : Link4D Nc → G} (hr : RelativeW G hNf s 0 W Λ_F T δ V) :
    RelativeW G hNf s' 0 W Λ_F T δ V' := by
  intro F hF_m hF_b hF0 hF_r
  obtain ⟨μ₀, h0, h1⟩ := hr F hF_m hF_b hF0 hF_r
  refine ⟨μ₀, h0, fun U ↦ ?_⟩
  have h2 := h1 U
  rw [stepSetCondExpectW_zero G hs] at h2
  rw [stepSetCondExpectW_zero G hs']
  exact h2

/-- The weight of a step with a kernel is positive. -/
theorem LinkKernel.kerStepWeight_pos (h : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G) :
    0 < kerStepWeight G k W V := by
  rw [← stepStapledWeight_held G (fun _ ↦ 0) k W V V]
  exact stepStapledWeight_pos G continuous_const 0 (h.continuous_held hW V) (h.held_pos hWpos V) V

/-! ## Section 3. The logarithm of the weight at four coarse fields, and the covariance -/

private lemma fourPoint_log_arith {z00 z10 z01 z11 m δ : ℝ} (h00 : 0 < z00) (h10 : 0 < z10)
    (h01 : 0 < z01) (h11 : 0 < z11) (ha : Real.exp (-δ) * m ≤ z10 / z00)
    (hb : z10 / z00 ≤ Real.exp δ * m) (hc : Real.exp (-δ) * m * (z01 / z00) ≤ z11 / z00)
    (hd : z11 / z00 ≤ Real.exp δ * m * (z01 / z00)) :
    |Real.log z11 - Real.log z10 - Real.log z01 + Real.log z00| ≤ 2 * δ := by
  have hm : 0 < m := by
    by_contra hcon
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos δ).le (not_lt.mp hcon)
    exact absurd ((div_pos h10 h00).trans_le (hb.trans h1)) (lt_irrefl _)
  have hq : 0 < z01 / z00 := div_pos h01 h00
  have l1 := Real.log_le_log (mul_pos (Real.exp_pos _) hm) ha
  have l2 := Real.log_le_log (div_pos h10 h00) hb
  have l3 := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos _) hm) hq) hc
  have l4 := Real.log_le_log (div_pos h11 h00) hd
  rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp,
    Real.log_div h10.ne' h00.ne'] at l1 l2
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hm).ne' hq.ne',
    Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp, Real.log_div h01.ne' h00.ne',
    Real.log_div h11.ne' h00.ne'] at l3 l4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [IsTopologicalGroup G] [T2Space G] in
/-- The quotient of the kernels at two coarse fields is a measurable, bounded, nonnegative
    function of the fine field. -/
private lemma LinkKernel.kerQuot_props (h : LinkKernel hNf k R) (V V0 : Link4D Nc → G) :
    ∃ B : ℝ, Measurable (fun U : Link4D Nf → G ↦ kerOf k U V / kerOf k U V0) ∧
      (∀ U : Link4D Nf → G, |kerOf k U V / kerOf k U V0| ≤ B) ∧
        ∀ U : Link4D Nf → G, 0 ≤ kerOf k U V / kerOf k U V0 := by
  have hc : Continuous fun U : Link4D Nf → G ↦ kerOf k U V / kerOf k U V0 :=
    (h.continuous_kerOf V).div (h.continuous_kerOf V0) fun U ↦ (h.kerOf_pos U V0).ne'
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, hc.measurable, fun U ↦ ?_,
    fun U ↦ (div_pos (h.kerOf_pos U V) (h.kerOf_pos U V0)).le⟩
  have h1 := hB U (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at h1

omit [T2Space G] [SecondCountableTopology G] in
/-- **(4) `kerStepMean_eq_div`.** The mean at the coarse field `V0` of a function that carries the
    kernel from `V0` to `V` is the quotient of the two weights of the step. -/
theorem kerStepMean_eq_div {W F : (Link4D Nf → G) → ℝ} {V0 V : Link4D Nc → G}
    (hF : ∀ U : Link4D Nf → G, kerOf k U V0 * F U = kerOf k U V) :
    kerStepMean G k W F V0 = kerStepWeight G k W V / kerStepWeight G k W V0 := by
  unfold kerStepMean
  congr 1
  unfold kerStepWeight
  refine congrArg (fun f : (Link4D Nf → G) → ℝ ↦ ∫ U, f U ∂(linkHaar4D G Nf)) (funext fun U ↦ ?_)
  rw [← hF U]
  ring

/-- **(4) `LinkKernel.abs_log_kerStepWeight_fourPoint_le`.** THE MIXED DIFFERENCE OF THE LOGARITHM
    OF THE WEIGHT OF A STEP WITH ANY KERNEL. From the relative mixing of the held weight at ONE
    coarse field `V00`, over the links of `Λ_T` for the functions that read `Λ_F`: for a change
    `V10` of the coarse links whose blocks `R ℓ` lie in `Λ_F`, a change `V01` of the coarse links
    whose blocks lie in a region disjoint from `Λ_T`, and the field `V11` with both changes,
    `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 δ`. -/
theorem LinkKernel.abs_log_kerStepWeight_fourPoint_le (h : LinkKernel hNf k R) {s : G → ℝ}
    (hs : Continuous s) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {V00 V10 V01 V11 V' : Link4D Nc → G} {Λ_F Λ_T Λ_o : Finset (Site4D Nc)}
    (hdisj : Disjoint Λ_o Λ_T) {δ : ℝ}
    (hrel : RelativeW G hNf s 0 (heldWeight k W V00) Λ_F (regNonTreeLinkSet hNf Λ_T) δ V')
    (hV10 : ∀ ℓ : Link4D Nc, V10 ℓ ≠ V00 ℓ → R ℓ ⊆ Λ_F)
    (hV01 : ∀ ℓ : Link4D Nc, V01 ℓ ≠ V00 ℓ → R ℓ ⊆ Λ_o)
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    |Real.log (kerStepWeight G k W V11) - Real.log (kerStepWeight G k W V10) -
        Real.log (kerStepWeight G k W V01) + Real.log (kerStepWeight G k W V00)| ≤ 2 * δ := by
  have hWc := h.continuous_held hW V00
  have hWp := h.held_pos hWpos V00
  obtain ⟨B10, m10, b10, p10⟩ := h.kerQuot_props G V10 V00
  obtain ⟨B01, m01, b01, p01⟩ := h.kerQuot_props G V01 V00
  obtain ⟨μ₀, _, hμ⟩ := hrel (fun U : Link4D Nf → G ↦ kerOf k U V10 / kerOf k U V00) m10
    ⟨B10, b10⟩ p10 (h.kerQuot_reads Λ_F hV10)
  have hoff : ∀ (U : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf Λ_T) → G),
      kerOf k (patchLinks (regNonTreeLinkSet hNf Λ_T) u U) V01 /
          kerOf k (patchLinks (regNonTreeLinkSet hNf Λ_T) u U) V00 =
        kerOf k U V01 / kerOf k U V00 := fun U u ↦
    readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj (h.kerQuot_reads Λ_o hV01) U u
  have e1 := stepSetCondExpectW_weighted_enclosure G hs 0 hWc hWp (regNonTreeLinkSet hNf Λ_T)
    (fun _ ↦ True) (fun _ _ ↦ trivial) m10 b10 m01 b01 p01 hoff V' hμ (fun _ ↦ 1)
  have e2 := stepSetCondExpectW_larger_enclosure G hs 0 hWc hWp (regNonTreeLinkSet hNf Λ_T)
    (fun _ ↦ True) (fun _ _ ↦ trivial) m10 b10 V' hμ (fun _ ↦ 1)
  have hE : ∀ F : (Link4D Nf → G) → ℝ,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s 0 (heldWeight k W V00) (fun _ ↦ True) F V'
        (fun _ ↦ 1) = kerStepMean G k W F V00 := fun F ↦ by
    rw [stepSetCondExpectW_true_eq G hs, weightCondFluctExpect_held]
  have h0 : ∀ U : Link4D Nf → G, kerOf k U V00 ≠ 0 := fun U ↦ (h.kerOf_pos U V00).ne'
  have r10 : kerStepMean G k W (fun U ↦ kerOf k U V10 / kerOf k U V00) V00 =
      kerStepWeight G k W V10 / kerStepWeight G k W V00 :=
    kerStepMean_eq_div G fun U ↦ by
      have h1 := h0 U
      field_simp
  have r01 : kerStepMean G k W (fun U ↦ kerOf k U V01 / kerOf k U V00) V00 =
      kerStepWeight G k W V01 / kerStepWeight G k W V00 :=
    kerStepMean_eq_div G fun U ↦ by
      have h1 := h0 U
      field_simp
  have r11 : kerStepMean G k W
        (fun U ↦ kerOf k U V10 / kerOf k U V00 * (kerOf k U V01 / kerOf k U V00)) V00 =
      kerStepWeight G k W V11 / kerStepWeight G k W V00 :=
    kerStepMean_eq_div G fun U ↦ by
      have h1 := h0 U
      rw [div_mul_div_comm, ← kerOf_mul_eq_of_exchange k U hex]
      field_simp
  have a1 : Real.exp (-δ) * μ₀ * (kerStepWeight G k W V01 / kerStepWeight G k W V00) ≤
      kerStepWeight G k W V11 / kerStepWeight G k W V00 := by
    rw [← r01, ← r11, ← hE, ← hE]
    exact e1.1
  have a2 : kerStepWeight G k W V11 / kerStepWeight G k W V00 ≤
      Real.exp δ * μ₀ * (kerStepWeight G k W V01 / kerStepWeight G k W V00) := by
    rw [← r01, ← r11, ← hE, ← hE]
    exact e1.2
  have a3 : Real.exp (-δ) * μ₀ ≤ kerStepWeight G k W V10 / kerStepWeight G k W V00 := by
    rw [← r10, ← hE]
    exact e2.1
  have a4 : kerStepWeight G k W V10 / kerStepWeight G k W V00 ≤ Real.exp δ * μ₀ := by
    rw [← r10, ← hE]
    exact e2.2
  exact fourPoint_log_arith (h.kerStepWeight_pos G hW hWpos V00)
    (h.kerStepWeight_pos G hW hWpos V10) (h.kerStepWeight_pos G hW hWpos V01)
    (h.kerStepWeight_pos G hW hWpos V11) a3 a4 a1 a2

/-- **(4) `LinkKernel.abs_log_kerStepWeight_fourPoint_le_of_chain`.** THE SCREENS OF THE WEIGHT OF
    A STEP WITH ANY KERNEL FROM THE SCREENS OF ITS FINE WEIGHT, WITH THE SAME CONSTANT `M`: along a
    chain of regions in which every step holds the blocks read by a factor, from the mixing of one
    to four steps and the cost of the event of a step, read for the held weight at `V00`, and the
    screens `M θ^n` of the fine weight itself. -/
theorem LinkKernel.abs_log_kerStepWeight_fourPoint_le_of_chain (h : LinkKernel hNf k R)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    {V00 V10 V01 V11 : Link4D Nc → G} {c : ℕ} (hc : 1 ≤ c)
    {Λ Γ Δ : ℕ → Finset (Site4D Nc)} {Good : ℕ → Set (Link4D Nf → G)}
    (C : RegionChain hNf c Λ Γ Δ Good)
    (hR : ∀ (j : ℕ) (ℓ : Link4D Nc), (∃ x ∈ R ℓ, x ∈ Λ j) → R ℓ ⊆ Λ (j + 1))
    {lam M θ q D δ : ℝ} (hl0 : 0 < lam) (hl : lam ≤ 1 / 512) (hM0 : 0 ≤ M) (hM : M ≤ lam / 128)
    (hθ0 : 0 ≤ θ) (hqq : 0 ≤ q) (hθq : θ + q ≤ 2 * lam ^ 2)
    (hD : D ≤ lam ^ 2 / 4) (hDM : D ≤ 4 * M) (hδ : Real.exp (2 * δ) ≤ 1 + D)
    (hstep : ∀ j, j < c → RelativeW G hNf s 0 (heldWeight k W V00) (Λ j)
      (regNonTreeLinkSet hNf (Λ (j + 1))) δ V00)
    {δs : ℕ → ℝ} (hδs : ∀ n, 1 ≤ n → n ≤ 4 → Real.exp (2 * δs n) ≤ 1 + M * lam ^ n)
    (hbase : ∀ n, 1 ≤ n → n ≤ 4 → n ≤ c → RelativeW G hNf s 0 (heldWeight k W V00) (Λ (c - n))
      (regNonTreeLinkSet hNf (Λ c)) (δs n) V00)
    (hscr : FineScreens hNf W Λ Good c M θ)
    (hcost : ∀ j, 1 ≤ j → j < c → ∀ U : Link4D Nf → G,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s 0 (heldWeight k W V00)
        (regNonTreeLinkSet hNf (Δ j)) ((Good j)ᶜ.indicator fun _ ↦ (1 : ℝ)) V00 U ≤ q)
    {Λ_o : Finset (Site4D Nc)} (hdisj : Disjoint Λ_o (Λ c))
    (hV10 : ∀ ℓ : Link4D Nc, V10 ℓ ≠ V00 ℓ → R ℓ ⊆ Λ 0)
    (hV01 : ∀ ℓ : Link4D Nc, V01 ℓ ≠ V00 ℓ → R ℓ ⊆ Λ_o)
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    |Real.log (kerStepWeight G k W V11) - Real.log (kerStepWeight G k W V10) -
        Real.log (kerStepWeight G k W V01) + Real.log (kerStepWeight G k W V00)| ≤
      M * lam ^ c := by
  have hrel := relativeW_of_chain G hNf hs hs_conj 0 (h.continuous_held hW V00)
    (h.held_pos hWpos V00) (h.held_inv hW_inv V00) V00 C hl0 hl hM0 hM hθ0 hqq hθq hD hDM hδ
    hstep hδs hbase (h.fineScreens_held hWpos V00 (fun _ _ hij ↦ C.mono_le hij) hR hscr) hcost
    (i := 0) (by omega)
  have h1 := h.abs_log_kerStepWeight_fourPoint_le G hs hW hWpos hdisj hrel hV10 hV01 hex
  have e : 2 * (M * lam ^ (c - 0) / 2) = M * lam ^ c := by
    rw [Nat.sub_zero]
    ring
  rwa [e] at h1

/-- **(4) `LinkKernel.abs_cov_kerStep_le`.** THE COVARIANCE UNDER A STEP WITH ANY KERNEL of a
    function that reads `Λ_F` and a function constant along the links of `T`, from the relative
    mixing of the held weight. -/
theorem LinkKernel.abs_cov_kerStep_le (h : LinkKernel hNf k R) {s : G → ℝ} (hs : Continuous s)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {V V' : Link4D Nc → G} {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T]
    {δ : ℝ} (hr : RelativeW G hNf s 0 (heldWeight k W V) Λ_F T δ V') (hδ : 0 ≤ δ)
    {f H : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {X : ℝ} (hf_b : ∀ U, |f U| ≤ X)
    (hf_reads : ReadsTreeGaugeOn hNf Λ_F f) (hH_m : Measurable H) {Y : ℝ}
    (hH_b : ∀ U, |H U| ≤ Y)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), H (patchLinks T u U) = H U) :
    |kerStepMean G k W (fun U ↦ f U * H U) V - kerStepMean G k W f V * kerStepMean G k W H V| ≤
      (Real.exp (2 * δ) - 1) *
        (kerStepMean G k W (fun U ↦ |f U|) V * kerStepMean G k W (fun U ↦ |H U|) V) := by
  have h1 := hr.abs_cov_step_le hs (h.continuous_held hW V) (h.held_pos hWpos V) hδ hf_m hf_b
    hf_reads hH_m hH_b hH_off
  rw [weightCondFluctExpect_held, weightCondFluctExpect_held, weightCondFluctExpect_held,
    weightCondFluctExpect_held, weightCondFluctExpect_held] at h1
  exact h1

/-! ## Section 4. The cost of a rough set under a step with any kernel -/

/-- **(5) `LinkKernel.setMean_forall_rough_le`.** HEALING AT EVERY OUTSIDE UNDER A STEP WITH ANY
    KERNEL. The cleaning inequality is asked of the kernel times the fine weight at the coarse
    field `V`; the mean over the links of `S`, at every outside, of the event that every cell of the
    core has the energy `e₀` is at most
    `∑ j < j₀, exp (b j - κ (c₁ / 2) e₀ #core) / m ^ #(Q j)`. -/
theorem LinkKernel.setMean_forall_rough_le (h : LinkKernel hNf k R) {s : G → ℝ}
    (hs : Continuous s) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] {α : Type*} [Fintype α] (d : α → ℕ)
    (e : α → (Link4D Nf → G) → ℝ) (hem : ∀ c, Measurable (e c)) (he0 : ∀ c U', 0 ≤ e c U')
    {e₀ κ c₁ K ρ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 < c₁) (hK : 0 < K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (b : ℕ → ℝ) (j₀ : ℕ) (Q : ℕ → Finset (Link4D Nf)) (hQS : ∀ j < j₀, ∀ ℓ ∈ Q j, S ℓ)
    {N : Link4D Nf → Set G} (hN : ∀ ℓ, MeasurableSet (N ℓ)) {m : ℝ} (hm : 0 < m)
    (hNm : ∀ ℓ, m ≤ (probHaar G).real (N ℓ)) (V V' : Link4D Nc → G) (U : Link4D Nf → G)
    (hvol : ∀ U' : Link4D Nf → G, (∀ ℓ, ¬ S ℓ → U' ℓ = U ℓ) →
      ∑ c, ρ ^ (d c - j₀) * e c U' <
        (1 + (1 / ρ - 1) * (c₁ / (2 * K) / (1 + c₁ / (2 * K)))) ^ j₀ *
          (e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ)))
    (hclean : ∀ U' : Link4D Nf → G, (∀ ℓ, ¬ S ℓ → U' ℓ = U ℓ) → (∀ c, d c = 0 → e₀ ≤ e c U') →
      ∀ j < j₀, ∀ Y : Link4D Nf → G, (∀ ℓ, ℓ ∉ Q j → Y ℓ = U' ℓ) → (∀ ℓ ∈ Q j, Y ℓ ∈ N ℓ) →
        kerOf k U' V * W U' ≤
          Real.exp (b j - κ * (c₁ * ∑ c with d c ≤ j, e c U' -
              K * ∑ c with j < d c, ρ ^ (d c - j) * e c U')) * (kerOf k Y V * W Y)) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s 0 (heldWeight k W V) S
        ({U' : Link4D Nf → G | ∀ c, d c = 0 → e₀ ≤ e c U'}.indicator fun _ ↦ (1 : ℝ)) V' U ≤
      ∑ j ∈ Finset.range j₀, Real.exp (b j - κ * (c₁ / 2 *
        (e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ)))) / m ^ (Q j).card := by
  refine stepSetCondExpectW_forall_rough_le hs 0 (h.continuous_held hW V) (h.held_pos hWpos V) S d
    e hem he0 hκ hc₁ hK hρ0 hρ1 b j₀ Q hQS hN hm hNm V' U hvol ?_
  intro U' h1 h2 j hj Y h3 h4
  rw [stapledBlockKer_zero, stapledBlockKer_zero, one_mul, one_mul]
  exact hclean U' h1 h2 j hj Y h3 h4

end Step

/-! ## Section 5. The kernel of a link action -/

/-- **(6) `LinkAction`.** THE LAWS OF A LINK ACTION: `A ℓ U v` is continuous in the fine field and
    the value together, it keeps its value under the gauge changes that are the unit at the corners
    of the blocks, and at the coarse link `ℓ` it reads the fine links based in the blocks `R ℓ`. -/
structure LinkAction {G : Type*} [Group G] [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nc → (Link4D Nf → G) → G → ℝ) (R : Link4D Nc → Finset (Site4D Nc)) : Prop where
  cont : ∀ ℓ : Link4D Nc, Continuous fun p : (Link4D Nf → G) × G ↦ A ℓ p.1 p.2
  gauge : ∀ (ℓ : Link4D Nc) (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
    ∀ (U : Link4D Nf → G) (v : G), A ℓ (gaugeTransform4D g U) v = A ℓ U v
  congr : ∀ (ℓ : Link4D Nc) (U U' : Link4D Nf → G),
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ R ℓ → U e = U' e) → ∀ v : G, A ℓ U v = A ℓ U' v

/-- **(6) `actNorm`.** The mass of the weight `exp (A ℓ U v)` over the values `v`. -/
def actNorm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nc → (Link4D Nf → G) → G → ℝ) (ℓ : Link4D Nc) (U : Link4D Nf → G) : ℝ :=
  ∫ v : G, Real.exp (A ℓ U v) ∂(probHaar G)

/-- **(6) `actFactor`.** THE LINK FACTOR OF AN ACTION: the density of the value of the coarse
    link. -/
def actFactor (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nc → (Link4D Nf → G) → G → ℝ) (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G) : ℝ :=
  Real.exp (A ℓ U v) / actNorm G A ℓ U

section Action

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {A B : Link4D Nc → (Link4D Nf → G) → G → ℝ}
  {R : Link4D Nc → Finset (Site4D Nc)}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The density of the value at a fixed fine field is continuous. -/
theorem LinkAction.continuous_exp (h : LinkAction hNf A R) (ℓ : Link4D Nc) (U : Link4D Nf → G) :
    Continuous fun v : G ↦ Real.exp (A ℓ U v) :=
  Real.continuous_exp.comp ((h.cont ℓ).comp (continuous_const.prodMk continuous_id))

omit [SecondCountableTopology G] in
/-- The mass is positive. -/
theorem LinkAction.actNorm_pos (h : LinkAction hNf A R) (ℓ : Link4D Nc) (U : Link4D Nf → G) :
    0 < actNorm G A ℓ U :=
  integral_exp_pos ((h.continuous_exp G ℓ U).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- **(6) `LinkAction.linkKernel`.** THE KERNEL OF A LINK ACTION HAS THE LAWS OF A KERNEL, with
    the same blocks. -/
theorem LinkAction.linkKernel (h : LinkAction hNf A R) : LinkKernel hNf (actFactor G A) R where
  pos ℓ U v := div_pos (Real.exp_pos _) (h.actNorm_pos G ℓ U)
  cont ℓ v := by
    have h1 : Continuous fun U : Link4D Nf → G ↦ actNorm G A ℓ U :=
      continuous_integral_compact (probHaar G)
        (fun (U : Link4D Nf → G) (v : G) ↦ Real.exp (A ℓ U v))
        (Real.continuous_exp.comp (h.cont ℓ))
    exact (Real.continuous_exp.comp ((h.cont ℓ).comp
      (continuous_id.prodMk continuous_const))).div h1 fun U ↦ (h.actNorm_pos G ℓ U).ne'
  gauge ℓ g hg U v := by
    unfold actFactor actNorm
    simp only [h.gauge ℓ g hg U]
  congr ℓ U U' hU v := by
    unfold actFactor actNorm
    simp only [h.congr ℓ U U' hU]

/-- **(6) `LinkAction.integral_kerOf`.** The kernel of a link action is a density in the coarse
    field at every fine field. -/
theorem LinkAction.integral_kerOf (h : LinkAction hNf A R) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, kerOf (actFactor G A) U V ∂(linkHaar4D G Nc) = 1 := by
  unfold kerOf linkHaar4D
  rw [integral_fintype_pi_prod (probHaar G) (fun (ℓ : Link4D Nc) (v : G) ↦ actFactor G A ℓ U v)
    fun ℓ ↦ (h.continuous_exp G ℓ U).div_const _]
  refine Finset.prod_eq_one fun ℓ _ ↦ ?_
  unfold actFactor
  rw [integral_div]
  exact div_self (h.actNorm_pos G ℓ U).ne'

end Action

section Combine

variable {G : Type*} [Group G] [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  [∀ μ, NeZero (Nf μ)] {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ}
  {A B : Link4D Nc → (Link4D Nf → G) → G → ℝ} {R R' : Link4D Nc → Finset (Site4D Nc)}

/-- An action that reads the blocks `R ℓ` reads every larger set of blocks. -/
theorem LinkAction.mono (h : LinkAction hNf A R) (hR : ∀ ℓ, R ℓ ⊆ R' ℓ) : LinkAction hNf A R' where
  cont := h.cont
  gauge := h.gauge
  congr ℓ U U' hU := h.congr ℓ U U' fun e he ↦ hU e (hR ℓ he)

/-- **(6) `LinkAction.mix`.** A combination of two link actions is a link action: the actions with
    the numbers `1 - t` and `t` for every `t`. -/
theorem LinkAction.mix (h : LinkAction hNf A R) (h' : LinkAction hNf B R) (t : ℝ) :
    LinkAction hNf (fun ℓ U v ↦ (1 - t) * A ℓ U v + t * B ℓ U v) R where
  cont ℓ := (continuous_const.mul (h.cont ℓ)).add (continuous_const.mul (h'.cont ℓ))
  gauge ℓ g hg U v := by simp only [h.gauge ℓ g hg U v, h'.gauge ℓ g hg U v]
  congr ℓ U U' hU v := by simp only [h.congr ℓ U U' hU v, h'.congr ℓ U U' hU v]

/-- **(6) `LinkAction.mean`.** The mean of finitely many link actions is a link action. -/
theorem LinkAction.mean {ι : Type*} (I : Finset ι) (c : ℝ)
    {F : ι → Link4D Nc → (Link4D Nf → G) → G → ℝ} (h : ∀ i, LinkAction hNf (F i) R) :
    LinkAction hNf (fun ℓ U v ↦ c * ∑ i ∈ I, F i ℓ U v) R where
  cont ℓ := continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (h i).cont ℓ)
  gauge ℓ g hg U v :=
    congrArg (c * ·) (Finset.sum_congr rfl fun i _ ↦ (h i).gauge ℓ g hg U v)
  congr ℓ U U' hU v :=
    congrArg (c * ·) (Finset.sum_congr rfl fun i _ ↦ (h i).congr ℓ U U' hU v)

end Combine

section Stapled

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **(7) `linkAction_stapled`.** THE STAPLED ACTION HAS THE LAWS, and the blocks it reads are the
    block of the coarse link and the next one. -/
theorem linkAction_stapled (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) : LinkAction hNf (fun (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G) ↦
      stapledLinkAct s a U ℓ v) fun ℓ ↦ {ℓ.1, shiftSite4D ℓ.1 ℓ.2} where
  cont ℓ := by
    have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := fun y ν b ↦ by
      cases b
      · exact continuous_const
      · exact continuous_apply (y, ν)
    have hpath : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := fun z η σ ↦ by
      unfold fwdTransPath
      exact (((hstep _ _ _).mul (hstep _ _ _)).mul (hstep _ _ _)).mul (hstep _ _ _)
    have hword : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ := fun η σ ↦ by
      unfold stapledPathHolonomy longTwoStep
      exact ((hpath _ η σ).mul ((continuous_apply _).mul (continuous_apply _))).mul
        (hpath _ η σ).inv
    simp only [stapledLinkAct_def]
    refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _
      fun σ _ ↦ hs.comp (((hword η σ).comp continuous_fst).inv.mul continuous_snd))
  gauge ℓ g hg U v := stapledLinkAct_gaugeTransform4D_of_coarseGauge_one hNf s a hg U ℓ v
  congr ℓ U U' hU v := stapledLinkAct_congr_of_twoBlocks hNf s a ℓ (fun e he ↦ hU e (by
    rcases he with he | he
    · rw [he]
      exact Finset.mem_insert_self _ _
    · rw [he]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) v

omit [∀ μ, NeZero (Nf μ)] in
/-- **(7) `kerOf_stapled`.** The kernel of the stapled action is the kernel of the block step. -/
theorem kerOf_stapled [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) :
    kerOf (actFactor G fun (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G) ↦ stapledLinkAct s a U ℓ v)
      U V = stapledBlockKer G s a U V :=
  rfl

end Stapled

end

end Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
