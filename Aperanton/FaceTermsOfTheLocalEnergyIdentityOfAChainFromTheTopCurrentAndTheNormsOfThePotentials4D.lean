/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalEnergyIdentityOfAChainOfPotentialsWithAWeightConstantOnTheBlocks4D
import Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D

/-!
# The face terms of the local energy identity of a chain, at every depth, from the current of
the coarsest level and the link norms of the potentials

Namespace `Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D`.

Root 2644 writes the energy of a chain of potentials over a set of blocks of the coarsest
lattice as the pairing at the coarsest level minus one term at the faces for every level,
`faceTerm (w i) (h i) (u (i + 1))`, and one term of the curls of the finest potential. This
module bounds the face terms of all the levels together, with constants free of the depth.

## The statements

1. `sq_sum_mul_mul_le`: for real families on a finite type,
   `(Σ d (p q))² ≤ (Σ |d| p²) (Σ |d| q²)`.
2. `blockLinkSq A x`, the sum of the squares of a fine field over the links based at the
   sixteen sites of the block of `x`; `transSum_sq_le_blockLinkSq`:
   `((1/192) transSum A μ x)² ≤ 16 blockLinkSq A x`.
3. `wAbsFlux ψ g = Σ_x Σ_μ |ψ (x + e_μ) - ψ x| g (x, μ)²`; for a current that annihilates the
   closed fields, its pull and a weight read at the blocks: `wAbsFlux ψ' h' = wAbsFlux ψ h / 8`
   (`wAbsFlux_pull_eq`), and through the levels
   `wAbsFlux (ψ i) (h i) = (1/8)^i wAbsFlux (ψ 0) (h 0)` (`wAbsFlux_level_law`).
4. `abs_step_le_of_block`, `level_weight_step_bounds`: a weight with no negative value whose
   steps satisfy `|ψ (x + e_μ) - ψ x| ≤ κ ψ (x + e_μ)` keeps both properties when it is read at
   the blocks, at every level.
5. `faceTerm_sq_le`: `faceTerm w h A² ≤ wAbsFlux w h * (64 κ wNormSq w' A)`.
6. `faceTerm_level_sq_le`: at every level `i < J` of a chain,
   `faceTerm (w i) (h i) (u (i+1))² ≤
   64 κ² (1/8)^i wNormSq (w 0) (h 0) wNormSq (w (i+1)) (u (i+1))`.
7. `faceTerm_level_sq_le_of_scaled`: where `wNormSq (w (i+1)) (u (i+1)) ≤ 4^(i+1) n`,
   `faceTerm (w i) (h i) (u (i+1))² ≤ 256 κ² (1/2)^i wNormSq (w 0) (h 0) n`.
8. `sum_abs_faceTerm_le`: for every `ε > 0`,
   `Σ_{i < J} |faceTerm (w i) (h i) (u (i+1))| ≤ ε wNormSq (w 0) (h 0) + 768 κ² ε⁻¹ n`.

## From which hypotheses

Real fields. Statements 3, 6, 7, 8: `ClosedNull (h 0)` and `IsPull (h i) (h (i + 1))` along the
levels, the weights of the levels read at the blocks (the hypotheses of root 2628). Statements 4
to 8: `0 ≤ κ`, a weight of the coarsest lattice with no negative value and with
`|w (x + e_μ) - w x| ≤ κ w (x + e_μ)` at every link; statements 6 to 8 also
`|w (x + e_μ) - w x| ≤ κ w x`. Statements 7 and 8: a number `n ≥ 0` with
`wNormSq (w (i+1)) (u (i+1)) ≤ 4^(i+1) n` at every level `i < J`. The fields `u i` are any real
fields: the relations of a chain enter the identity of root 2644, and the bounds here hold for
every family.

## The constants at the values the hypotheses force

For the weight `w x = exp (γ d x)` with a function `d` of the sites that changes by at most one
along a link, both hypotheses on the steps hold with `κ = exp γ - 1`. The constant of statement
8 at `ε = 1/8` is `6144 κ²`; with `κ ≤ 1/1000` it is at most `0.0062`. The number `n` is the
supremum over the levels of `4^(-j)` times the weighted squared norm of the potential of the
level `j`: for a lattice field of the level `j` that reads a fixed smooth field, `4^(-j)` times
its squared norm is free of `j`.

## The controls

At a constant weight `κ = 0` holds, and statements 5 to 8 read `faceTerm² ≤ 0` and
`Σ |faceTerm| ≤ ε wNormSq`, with `faceTerm = 0` by `faceTerm_const` of root 2644. At `J = 0`
statement 8 reads `0 ≤ ε wNormSq + 768 κ² ε⁻¹ n`.

## The row

Root 2628 holds that the current of a level on a link that leaves its block is an eighth of the
current of the level before (`pull_crossing`), and the law `wFlux' = wFlux / 8` for the signed
steps of the weight. Root 2644 holds the face terms. Root 2601 holds the bound of the squared
norm of an average over the eight offsets of a face and the twenty-four orders
(`norm_sq_avg192_le`). Here the law of the crossing links is written for the absolute steps of
the weight, the transport sum of a block is bounded by the links of the block, and the two are
joined: the face term of the level `i` is at most `(1/8)^i` times the current of the coarsest
level times the norm of the potential of the level `i + 1`.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): in the identity of root 2644 at a weight `exp (γ d)` the face terms of all the levels
are at most `ε` times the weighted current of the coarsest level plus `768 κ² ε⁻¹` times the
scale-free norm of the potentials, with `κ = exp γ - 1`. It is read by the step of the expansion
and of the stiffness of the class of a level, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sq_sum_mul_mul_le`; `sum_range_three_fourths`; `sum_range_two_thirds`; `blockLinkSq`;
`blockLinkSq_nonneg`; `linCondStep_sq_le_blockLinkSq`; `linFwdTrans_sq_le_blockLinkSq`;
`transSum_sq_le_blockLinkSq`; `wAbsFlux`; `wAbsFlux_nonneg`; `wAbsFlux_le_of_base`;
`wAbsFlux_pull_eq_dbl`; `wAbsFlux_pull_eq`; `wAbsFlux_level_law`; `abs_step_le_of_block`;
`level_weight_step_bounds`; `sum_weight_blockLinkSq_eq`; `faceTerm_sq_le`;
`faceTerm_level_sq_le`; `faceTerm_level_sq_le_of_scaled`; `sum_abs_faceTerm_le`.
-/

set_option autoImplicit false

namespace Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
open Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D
  (norm_sq_avg192_le)
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D
  (sum_fine_eq_sum_blocks)

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private condStepSite_blockSite4D_of_false blockSite4D_zero_eq_dbl
  from Aperanton.OneLoopBackgroundDetShift4D

local notation "cornerSite" => Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv

/-! ## Section 1. Two elementary bounds -/

/-- **A SUM OF PRODUCTS WITH A SIGNED COEFFICIENT:** the square of `Σ d (p q)` is at most
    `(Σ |d| p²) (Σ |d| q²)`. -/
theorem sq_sum_mul_mul_le {ι : Type*} [Fintype ι] (d p q : ι → ℝ) :
    (∑ i, d i * (p i * q i)) ^ 2 ≤ (∑ i, |d i| * p i ^ 2) * ∑ i, |d i| * q i ^ 2 := by
  have h1 : |∑ i, d i * (p i * q i)| ≤
      ∑ i, (Real.sqrt |d i| * |p i|) * (Real.sqrt |d i| * |q i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs := Real.mul_self_sqrt (abs_nonneg (d i))
    rw [abs_mul, abs_mul]
    linear_combination (-(|p i| * |q i|)) * hs
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt |d i| * |p i|) (fun i ↦ Real.sqrt |d i| * |q i|)
  have e1 : ∀ i, (Real.sqrt |d i| * |p i|) ^ 2 = |d i| * p i ^ 2 := fun i ↦ by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have e2 : ∀ i, (Real.sqrt |d i| * |q i|) ^ 2 = |d i| * q i ^ 2 := fun i ↦ by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  simp only [e1, e2] at h2
  have h3 : (∑ i, d i * (p i * q i)) ^ 2 ≤
      (∑ i, (Real.sqrt |d i| * |p i|) * (Real.sqrt |d i| * |q i|)) ^ 2 := by
    rw [← sq_abs (∑ i, d i * (p i * q i))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact h3.trans h2

/-- The sum of the powers of `3/4` below `J`. -/
theorem sum_range_three_fourths (J : ℕ) :
    ∑ i ∈ Finset.range J, (3 / 4 : ℝ) ^ i = 4 * (1 - (3 / 4 : ℝ) ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The sum of the powers of `2/3` below `J`. -/
theorem sum_range_two_thirds (J : ℕ) :
    ∑ i ∈ Finset.range J, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-! ## Section 2. The transport sum of a block and the links of the block -/

/-- The sum of the squares of a fine field over the links based at the sixteen sites of the
    block of `x`. -/
def blockLinkSq {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (x : Site4D Nc) : ℝ :=
  ∑ ξ : Fin 4 → Bool, ∑ ν : Fin 4, A (blockSite4D (Nf := Nf) x ξ, ν) ^ 2

theorem blockLinkSq_nonneg {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (x : Site4D Nc) :
    0 ≤ blockLinkSq A x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The square of a conditional step from a site of a block is at most the sum of the squares
    over the links of the block. -/
theorem linCondStep_sq_le_blockLinkSq {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (x : Site4D Nc)
    (ξ : Fin 4 → Bool) (ν : Fin 4) (b : Bool) :
    linCondStep A (blockSite4D (Nf := Nf) x ξ) ν b ^ 2 ≤ blockLinkSq A x := by
  cases b
  · change (0 : ℝ) ^ 2 ≤ blockLinkSq A x
    rw [zero_pow two_ne_zero]
    exact blockLinkSq_nonneg A x
  · change A (blockSite4D (Nf := Nf) x ξ, ν) ^ 2 ≤ blockLinkSq A x
    have h1 : A (blockSite4D (Nf := Nf) x ξ, ν) ^ 2 ≤
        ∑ ν' : Fin 4, A (blockSite4D (Nf := Nf) x ξ, ν') ^ 2 :=
      Finset.single_le_sum (f := fun ν' : Fin 4 ↦ A (blockSite4D (Nf := Nf) x ξ, ν') ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ν)
    have h2 : ∑ ν' : Fin 4, A (blockSite4D (Nf := Nf) x ξ, ν') ^ 2 ≤ blockLinkSq A x :=
      Finset.single_le_sum
        (f := fun ξ' : Fin 4 → Bool ↦ ∑ ν' : Fin 4, A (blockSite4D (Nf := Nf) x ξ', ν') ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ξ)
    exact h1.trans h2

/-- **THE SQUARE OF A TRANSVERSE PATH FROM THE CORNER OF A BLOCK** is at most sixteen times the
    sum of the squares over the links of the block: its four steps are based at sites of the
    block. -/
theorem linFwdTrans_sq_le_blockLinkSq {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (x : Site4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans A (dblSite4D (Nf := Nf) x) η σ ^ 2 ≤ 16 * blockLinkSq A x := by
  have h01 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have h02 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  obtain ⟨ξ1, e1, g1⟩ :=
    exists_blockSite_condStep (Nf := Nf) x (fun _ ↦ false) (σ 0) (η (σ 0)) rfl
  rw [blockSite4D_zero_eq_dbl] at e1
  have f1 : ξ1 (σ 1) = false := g1 (σ 1) h01
  obtain ⟨ξ2, e2, g2⟩ := exists_blockSite_condStep (Nf := Nf) x ξ1 (σ 1) (η (σ 1)) f1
  have f2 : ξ2 (σ 2) = false := (g2 (σ 2) h12).trans (g1 (σ 2) h02)
  obtain ⟨ξ3, e3, -⟩ := exists_blockSite_condStep (Nf := Nf) x ξ2 (σ 2) (η (σ 2)) f2
  have hdef : linFwdTrans A (dblSite4D (Nf := Nf) x) η σ =
      linCondStep A (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) +
        linCondStep A (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1)
          (η (σ 1)) +
        linCondStep A (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) +
        linCondStep A (condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x)
          (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) := rfl
  rw [hdef, e1, e2, e3]
  have q0 := linCondStep_sq_le_blockLinkSq A x (fun _ ↦ false) (σ 0) (η (σ 0))
  rw [blockSite4D_zero_eq_dbl] at q0
  have q1 := linCondStep_sq_le_blockLinkSq A x ξ1 (σ 1) (η (σ 1))
  have q2 := linCondStep_sq_le_blockLinkSq A x ξ2 (σ 2) (η (σ 2))
  have q3 := linCondStep_sq_le_blockLinkSq A x ξ3 (σ 3) (η (σ 3))
  have key : ∀ a b c d S : ℝ, a ^ 2 ≤ S → b ^ 2 ≤ S → c ^ 2 ≤ S → d ^ 2 ≤ S →
      (a + b + c + d) ^ 2 ≤ 16 * S := by
    intro a b c d S ha hb hc hd
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  exact key _ _ _ _ _ q0 q1 q2 q3

/-- **THE TRANSPORT SUM OF A BLOCK IS BOUNDED BY THE LINKS OF THE BLOCK:**
    `((1/192) transSum A μ x)² ≤ 16 blockLinkSq A x`. -/
theorem transSum_sq_le_blockLinkSq {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (μ : Fin 4)
    (x : Site4D Nc) :
    ((1 / 192 : ℝ) * transSum A μ x) ^ 2 ≤ 16 * blockLinkSq A x := by
  have h := norm_sq_avg192_le (E := ℝ) μ
    (fun η σ ↦ linFwdTrans A (dblSite4D (Nf := Nf) x) η σ)
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hb : ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      ‖linFwdTrans A (dblSite4D (Nf := Nf) x) η σ‖ ^ 2 ≤ 192 * (16 * blockLinkSq A x) := by
    calc ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ‖linFwdTrans A (dblSite4D (Nf := Nf) x) η σ‖ ^ 2
        ≤ ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), 16 * blockLinkSq A x :=
          Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            exact linFwdTrans_sq_le_blockLinkSq A x η σ
      _ = 192 * (16 * blockLinkSq A x) := by
          rw [Finset.sum_const, Finset.sum_const, card_faceOffsets4D, Finset.card_univ,
            hcard_perm, nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
  have e : ‖(1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      linFwdTrans A (dblSite4D (Nf := Nf) x) η σ‖ ^ 2 =
      ((1 / 192 : ℝ) * transSum A μ x) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    rfl
  rw [e] at h
  linarith

/-! ## Section 3. The absolute steps of a weight on the links, and their law under the pull -/

/-- THE ABSOLUTE FLUX FUNCTIONAL: the squares on the links, each with the absolute step of the
    weight along the link. -/
def wAbsFlux {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ) (g : Link4D M → ℝ) : ℝ :=
  ∑ x : Site4D M, ∑ μ : Fin 4, |ψ (stepEquiv μ x) - ψ x| * g (x, μ) ^ 2

theorem wAbsFlux_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (g : Link4D M → ℝ) : 0 ≤ wAbsFlux ψ g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- Where the absolute step of the weight along every link is at most `κ` times the weight at
    the base of the link, the absolute flux functional is at most `κ` times the weighted squared
    norm. -/
theorem wAbsFlux_le_of_base {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ) (κ : ℝ)
    (hbase : ∀ (x : Site4D M) (μ : Fin 4), |ψ (stepEquiv μ x) - ψ x| ≤ κ * ψ x)
    (g : Link4D M → ℝ) : wAbsFlux ψ g ≤ κ * wNormSq ψ g := by
  unfold wAbsFlux wNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right (hbase x μ) (sq_nonneg _)

/-- **THE ABSOLUTE FLUX FUNCTIONAL OF THE PULL,** on a lattice and the lattice with doubled
    sides: an eighth of the absolute flux functional of the current. A fine link inside a block
    carries the step zero of the weight; a fine link that leaves its block carries the step of
    the coarse link and an eighth of its current. -/
theorem wAbsFlux_pull_eq_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (ψ : Site4D N → ℝ) (ψ' : Site4D (fun μ ↦ 2 * N μ) → ℝ)
    (hψ : ∀ (y : Site4D N) (b : Cube 4), ψ' (cornerSite (y, b)) = ψ y) :
    wAbsFlux ψ' h' = wAbsFlux ψ h / 8 := by
  have e := Equiv.sum_comp (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N))
    (fun x : Torus4D (fun μ ↦ 2 * N μ) ↦
      ∑ ν : Fin 4, |ψ' (stepEquiv ν x) - ψ' x| * h' (x, ν) ^ 2)
  rw [Fintype.sum_prod_type] at e
  have h1 : wAbsFlux ψ' h' = ∑ y : Site4D N, ∑ ν : Fin 4, ∑ b : Cube 4,
      |ψ' (stepEquiv ν (cornerSite (y, b))) - ψ' (cornerSite (y, b))| *
        h' (cornerSite (y, b), ν) ^ 2 :=
    e.symm.trans (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm)
  have h2 : ∀ (y : Site4D N) (ν : Fin 4), ∑ b : Cube 4,
      |ψ' (stepEquiv ν (cornerSite (y, b))) - ψ' (cornerSite (y, b))| *
        h' (cornerSite (y, b), ν) ^ 2 =
      |ψ (stepEquiv ν y) - ψ y| * h (y, ν) ^ 2 / 8 := by
    intro y ν
    rw [sum_cube_split ν (fun b : Cube 4 ↦
      |ψ' (stepEquiv ν (cornerSite (y, b))) - ψ' (cornerSite (y, b))| *
        h' (cornerSite (y, b), ν) ^ 2)]
    have hterm : ∀ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false),
        (|ψ' (stepEquiv ν (cornerSite (y, η))) - ψ' (cornerSite (y, η))| *
            h' (cornerSite (y, η), ν) ^ 2 +
          |ψ' (stepEquiv ν (cornerSite (y, Function.update η ν true))) -
              ψ' (cornerSite (y, Function.update η ν true))| *
            h' (cornerSite (y, Function.update η ν true), ν) ^ 2) =
        |ψ (stepEquiv ν y) - ψ y| * h (y, ν) ^ 2 / 64 := by
      intro η hη
      have hf : η ν = false := (Finset.mem_filter.mp hη).2
      have ht : Function.update η ν true ν = true := Function.update_self ν true η
      rw [step_cornerSite_of_false y η ν hf, hψ, hψ, sub_self, abs_zero, zero_mul, zero_add,
        step_cornerSite_of_true y (Function.update η ν true) ν ht, hψ,
        pull_crossing hcl hpull y (Function.update η ν true) ν ht]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_wires, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun ν _ ↦ h2 y ν]
  unfold wAbsFlux
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_div]

/-- **THE ABSOLUTE FLUX FUNCTIONAL OF THE PULL:** an eighth of that of the current, for every
    pair of lattices, one the double of the other, and a weight of the fine sites that reads the
    weight of the coarse sites at the block of the site. -/
theorem wAbsFlux_pull_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hcl : ClosedNull h) (hpull : IsPull h h') (ψ : Site4D Nc → ℝ) (ψ' : Site4D Nf → ℝ)
    (hψ : ∀ x : Site4D Nf, ψ' x = ψ (fineBlock4D hNf x)) :
    wAbsFlux ψ' h' = wAbsFlux ψ h / 8 := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact wAbsFlux_pull_eq_dbl hcl hpull ψ ψ' fun y b ↦ by
    rw [hψ, fineBlock4D_cornerSite hNf]

/-- **THE ABSOLUTE FLUX FUNCTIONAL THROUGH THE LEVELS:** at every level `i ≤ J`,
    `wAbsFlux (ψ i) (h i) = (1/8)^i wAbsFlux (ψ 0) (h 0)`. -/
theorem wAbsFlux_level_law (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (ψ : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hψ : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), ψ (i + 1) x =
      ψ i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x)) :
    ∀ i, i ≤ J → wAbsFlux (ψ i) (h i) = (1 / 8 : ℝ) ^ i * wAbsFlux (ψ 0) (h 0) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [pow_zero, one_mul]
  | succ i ih =>
    intro hi
    have hNf : ∀ μ : Fin 4, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ := fun _ ↦ rfl
    obtain ⟨hcl, -, -, -⟩ :=
      weighted_pull_level_law Nc J h ψ h0 hpull hψ i (Nat.le_of_succ_le hi)
    rw [wAbsFlux_pull_eq hNf hcl (hpull i (Nat.lt_of_succ_le hi)) (ψ i) (ψ (i + 1))
      (hψ i (Nat.lt_of_succ_le hi)), ih (Nat.le_of_succ_le hi), pow_succ]
    ring

/-! ## Section 4. The steps of a weight read at the blocks -/

/-- **A WEIGHT READ AT THE BLOCKS KEEPS THE BOUND OF ITS STEPS.** For a weight `ψ` of the coarse
    sites with no negative value and `|ψ (y + e_ν) - ψ y| ≤ κ ψ (y + e_ν)` at every link, the
    weight of the fine sites that reads `ψ` at the block of the site satisfies the same bound: a
    fine step inside a block is zero, and a fine step that leaves a block is a coarse step. -/
theorem abs_step_le_of_block {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ψ : Site4D Nc → ℝ) (ψ' : Site4D Nf → ℝ)
    (hψ : ∀ x : Site4D Nf, ψ' x = ψ (fineBlock4D hNf x)) {κ : ℝ} (hκ : 0 ≤ κ)
    (h0 : ∀ y : Site4D Nc, 0 ≤ ψ y)
    (hend : ∀ (y : Site4D Nc) (ν : Fin 4), |ψ (stepEquiv ν y) - ψ y| ≤ κ * ψ (stepEquiv ν y)) :
    ∀ (x : Site4D Nf) (ν : Fin 4), |ψ' (stepEquiv ν x) - ψ' x| ≤ κ * ψ' (stepEquiv ν x) := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  have hc : ∀ (y : Site4D Nc) (b : Cube 4), ψ' (cornerSite (y, b)) = ψ y := fun y b ↦ by
    rw [hψ, fineBlock4D_cornerSite hNf]
  intro x ν
  obtain ⟨⟨y, b⟩, rfl⟩ :=
    (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := Nc)).surjective x
  cases hb : b ν
  · rw [step_cornerSite_of_false y b ν hb, hc, hc, sub_self, abs_zero]
    exact mul_nonneg hκ (h0 y)
  · rw [step_cornerSite_of_true y b ν hb, hc, hc]
    exact hend y ν

/-- **THE WEIGHTS OF THE LEVELS:** for weights `ψ i` that read the weight of the level before at
    the block of the site, a weight `ψ 0` with no negative value and steps at most `κ` times its
    value at the end of the link: at every level `i ≤ J` the weight has no negative value and
    its steps are at most `κ` times its value at the end of the link. -/
theorem level_weight_step_bounds (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (ψ : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (hψ : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), ψ (i + 1) x =
      ψ i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    {κ : ℝ} (hκ : 0 ≤ κ) (h0 : ∀ x : Site4D (scaleBox4D 0 Nc), 0 ≤ ψ 0 x)
    (hend : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |ψ 0 (stepEquiv μ x) - ψ 0 x| ≤ κ * ψ 0 (stepEquiv μ x)) :
    ∀ i, i ≤ J → (∀ x : Site4D (scaleBox4D i Nc), 0 ≤ ψ i x) ∧
      ∀ (x : Site4D (scaleBox4D i Nc)) (μ : Fin 4),
        |ψ i (stepEquiv μ x) - ψ i x| ≤ κ * ψ i (stepEquiv μ x) := by
  intro i
  induction i with
  | zero => exact fun _ ↦ ⟨h0, hend⟩
  | succ i ih =>
    intro hi
    obtain ⟨p0, pe⟩ := ih (Nat.le_of_succ_le hi)
    have hNf : ∀ μ : Fin 4, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ := fun _ ↦ rfl
    have hw := hψ i (Nat.lt_of_succ_le hi)
    refine ⟨fun x ↦ ?_, abs_step_le_of_block hNf (ψ i) (ψ (i + 1)) hw hκ p0 pe⟩
    rw [hw]
    exact p0 _

/-! ## Section 5. The face terms -/

/-- The weighted sum of the squares over the links of the blocks is the weighted squared norm of
    the fine field, with the weight read at the blocks. -/
theorem sum_weight_blockLinkSq_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc → ℝ) (w' : Site4D Nf → ℝ)
    (hw : ∀ y : Site4D Nf, w' y = w (fineBlock4D hNf y)) (A : Link4D Nf → ℝ) :
    wNormSq w' A = ∑ z : Site4D Nc, w z * blockLinkSq A z := by
  have s := sum_fine_eq_sum_blocks hNf (fun y : Site4D Nf ↦ w' y * ∑ μ : Fin 4, A (y, μ) ^ 2)
  refine s.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
  change ∑ η : Fin 4 → Bool, w' (blockSite4D (Nf := Nf) z η) *
      ∑ μ : Fin 4, A (blockSite4D (Nf := Nf) z η, μ) ^ 2 =
    w z * ∑ ξ : Fin 4 → Bool, ∑ ν : Fin 4, A (blockSite4D (Nf := Nf) z ξ, ν) ^ 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [hw, fineBlock4D_blockSite4D]

/-- **THE FACE TERM OF ONE LEVEL.** For a weight `w` of the coarse sites whose steps satisfy
    `|w (x + e_μ) - w x| ≤ κ w (x + e_μ)` and the weight `w'` of the fine sites that reads `w` at
    the blocks:

      `faceTerm w h A² ≤ wAbsFlux w h * (64 κ wNormSq w' A)`. -/
theorem faceTerm_sq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc → ℝ) (w' : Site4D Nf → ℝ)
    (hw : ∀ y : Site4D Nf, w' y = w (fineBlock4D hNf y)) (κ : ℝ)
    (hend : ∀ (x : Site4D Nc) (μ : Fin 4), |w (stepEquiv μ x) - w x| ≤ κ * w (stepEquiv μ x))
    (h : Link4D Nc → ℝ) (A : Link4D Nf → ℝ) :
    faceTerm w h A ^ 2 ≤ wAbsFlux w h * (64 * κ * wNormSq w' A) := by
  have hcs := sq_sum_mul_mul_le (fun ℓ : Link4D Nc ↦ w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1) h
    (fun ℓ : Link4D Nc ↦ (1 / 192 : ℝ) * transSum A ℓ.2 (shiftSite4D ℓ.1 ℓ.2))
  have e1 : ∑ ℓ : Link4D Nc, |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| * h ℓ ^ 2 = wAbsFlux w h :=
    Fintype.sum_prod_type
      (fun ℓ : Link4D Nc ↦ |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| * h ℓ ^ 2)
  have hterm : ∀ ℓ : Link4D Nc, |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| *
      ((1 / 192 : ℝ) * transSum A ℓ.2 (shiftSite4D ℓ.1 ℓ.2)) ^ 2 ≤
      16 * κ * (w (shiftSite4D ℓ.1 ℓ.2) * blockLinkSq A (shiftSite4D ℓ.1 ℓ.2)) := by
    intro ℓ
    have ha : |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| ≤ κ * w (shiftSite4D ℓ.1 ℓ.2) :=
      hend ℓ.1 ℓ.2
    have hb := transSum_sq_le_blockLinkSq A ℓ.2 (shiftSite4D ℓ.1 ℓ.2)
    have hS := blockLinkSq_nonneg A (shiftSite4D ℓ.1 ℓ.2)
    calc |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| *
          ((1 / 192 : ℝ) * transSum A ℓ.2 (shiftSite4D ℓ.1 ℓ.2)) ^ 2
        ≤ |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| *
            (16 * blockLinkSq A (shiftSite4D ℓ.1 ℓ.2)) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ κ * w (shiftSite4D ℓ.1 ℓ.2) * (16 * blockLinkSq A (shiftSite4D ℓ.1 ℓ.2)) :=
          mul_le_mul_of_nonneg_right ha (mul_nonneg (by norm_num) hS)
      _ = 16 * κ * (w (shiftSite4D ℓ.1 ℓ.2) * blockLinkSq A (shiftSite4D ℓ.1 ℓ.2)) := by
          ring
  have s1 : ∑ ℓ : Link4D Nc,
      16 * κ * (w (shiftSite4D ℓ.1 ℓ.2) * blockLinkSq A (shiftSite4D ℓ.1 ℓ.2)) =
      ∑ x : Site4D Nc, ∑ μ : Fin 4,
        16 * κ * (w (shiftSite4D x μ) * blockLinkSq A (shiftSite4D x μ)) :=
    Fintype.sum_prod_type (fun ℓ : Link4D Nc ↦
      16 * κ * (w (shiftSite4D ℓ.1 ℓ.2) * blockLinkSq A (shiftSite4D ℓ.1 ℓ.2)))
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc,
      16 * κ * (w (shiftSite4D x μ) * blockLinkSq A (shiftSite4D x μ)) =
      16 * κ * ∑ z : Site4D Nc, w z * blockLinkSq A z := fun μ ↦
    calc ∑ x : Site4D Nc, 16 * κ * (w (shiftSite4D x μ) * blockLinkSq A (shiftSite4D x μ))
        = 16 * κ * ∑ x : Site4D Nc, w (shiftSite4D x μ) * blockLinkSq A (shiftSite4D x μ) :=
          (Finset.mul_sum _ _ _).symm
      _ = 16 * κ * ∑ z : Site4D Nc, w z * blockLinkSq A z :=
          congrArg (fun t : ℝ ↦ 16 * κ * t)
            (Equiv.sum_comp (stepEquiv μ) (fun z : Site4D Nc ↦ w z * blockLinkSq A z))
  have s2 : ∑ x : Site4D Nc, ∑ μ : Fin 4,
      16 * κ * (w (shiftSite4D x μ) * blockLinkSq A (shiftSite4D x μ)) =
      64 * κ * ∑ z : Site4D Nc, w z * blockLinkSq A z := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun μ _ ↦ hμ μ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have e2 : ∑ ℓ : Link4D Nc, |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| *
      ((1 / 192 : ℝ) * transSum A ℓ.2 (shiftSite4D ℓ.1 ℓ.2)) ^ 2 ≤
      64 * κ * wNormSq w' A := by
    rw [sum_weight_blockLinkSq_eq hNf w w' hw A, ← s2, ← s1]
    exact Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
  have hcs' : faceTerm w h A ^ 2 ≤ (∑ ℓ : Link4D Nc, |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| *
      h ℓ ^ 2) * ∑ ℓ : Link4D Nc, |w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1| *
        ((1 / 192 : ℝ) * transSum A ℓ.2 (shiftSite4D ℓ.1 ℓ.2)) ^ 2 := hcs
  rw [e1] at hcs'
  exact hcs'.trans (mul_le_mul_of_nonneg_left e2 (wAbsFlux_nonneg w h))

/-- **THE FACE TERM OF THE LEVEL `i` OF A CHAIN.** For a current of the coarsest lattice that
    annihilates the closed fields, its pulls, weights read at the blocks, and a weight of the
    coarsest lattice with no negative value whose steps are at most `κ` times its value at both
    ends of the link: at every level `i < J`, for every fine field `u (i + 1)`,

      `faceTerm (w i) (h i) (u (i+1))² ≤
          64 κ² (1/8)^i wNormSq (w 0) (h 0) wNormSq (w (i+1)) (u (i+1))`. -/
theorem faceTerm_level_sq_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    {κ : ℝ} (hκ : 0 ≤ κ) (hw0 : ∀ x : Site4D (scaleBox4D 0 Nc), 0 ≤ w 0 x)
    (hbase : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |w 0 (stepEquiv μ x) - w 0 x| ≤ κ * w 0 x)
    (hend : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |w 0 (stepEquiv μ x) - w 0 x| ≤ κ * w 0 (stepEquiv μ x)) :
    ∀ i, i < J → faceTerm (w i) (h i) (u (i + 1)) ^ 2 ≤
      64 * κ ^ 2 * (1 / 8 : ℝ) ^ i * wNormSq (w 0) (h 0) * wNormSq (w (i + 1)) (u (i + 1)) := by
  intro i hi
  have hNf : ∀ μ : Fin 4, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ := fun _ ↦ rfl
  obtain ⟨-, pe⟩ := level_weight_step_bounds Nc J w hw hκ hw0 hend i hi.le
  obtain ⟨p1, -⟩ := level_weight_step_bounds Nc J w hw hκ hw0 hend (i + 1) hi
  have hF := faceTerm_sq_le hNf (w i) (w (i + 1)) (hw i hi) κ pe (h i) (u (i + 1))
  have hlaw := wAbsFlux_level_law Nc J h w h0 hpull hw i hi.le
  have hb0 := wAbsFlux_le_of_base (w 0) κ hbase (h 0)
  have hN := wNormSq_nonneg (w (i + 1)) p1 (u (i + 1))
  have hp : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ i := by positivity
  have h1 : wAbsFlux (w i) (h i) ≤ (1 / 8 : ℝ) ^ i * (κ * wNormSq (w 0) (h 0)) := by
    rw [hlaw]
    exact mul_le_mul_of_nonneg_left hb0 hp
  have h2 : (0 : ℝ) ≤ 64 * κ * wNormSq (w (i + 1)) (u (i + 1)) :=
    mul_nonneg (mul_nonneg (by norm_num) hκ) hN
  calc faceTerm (w i) (h i) (u (i + 1)) ^ 2
      ≤ wAbsFlux (w i) (h i) * (64 * κ * wNormSq (w (i + 1)) (u (i + 1))) := hF
    _ ≤ (1 / 8 : ℝ) ^ i * (κ * wNormSq (w 0) (h 0)) *
          (64 * κ * wNormSq (w (i + 1)) (u (i + 1))) := mul_le_mul_of_nonneg_right h1 h2
    _ = 64 * κ ^ 2 * (1 / 8 : ℝ) ^ i * wNormSq (w 0) (h 0) *
          wNormSq (w (i + 1)) (u (i + 1)) := by ring

/-- **THE FACE TERM OF THE LEVEL `i` AGAINST THE SCALE-FREE NORM OF THE POTENTIALS.** Under the
    hypotheses of `faceTerm_level_sq_le`, where
    `wNormSq (w (i+1)) (u (i+1)) ≤ 4^(i+1) n`:

      `faceTerm (w i) (h i) (u (i+1))² ≤ 256 κ² (1/2)^i wNormSq (w 0) (h 0) n`. -/
theorem faceTerm_level_sq_le_of_scaled (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    {κ : ℝ} (hκ : 0 ≤ κ) (hw0 : ∀ x : Site4D (scaleBox4D 0 Nc), 0 ≤ w 0 x)
    (hbase : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |w 0 (stepEquiv μ x) - w 0 x| ≤ κ * w 0 x)
    (hend : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |w 0 (stepEquiv μ x) - w 0 x| ≤ κ * w 0 (stepEquiv μ x))
    (n : ℝ) (hN : ∀ i, i < J → wNormSq (w (i + 1)) (u (i + 1)) ≤ (4 : ℝ) ^ (i + 1) * n) :
    ∀ i, i < J → faceTerm (w i) (h i) (u (i + 1)) ^ 2 ≤
      256 * κ ^ 2 * (1 / 2 : ℝ) ^ i * wNormSq (w 0) (h 0) * n := by
  intro i hi
  have hF := faceTerm_level_sq_le Nc J h u w h0 hpull hw hκ hw0 hbase hend i hi
  have hW := wNormSq_nonneg (w 0) hw0 (h 0)
  have hc : (0 : ℝ) ≤ 64 * κ ^ 2 * (1 / 8 : ℝ) ^ i * wNormSq (w 0) (h 0) :=
    mul_nonneg (by positivity) hW
  have h48 : (1 / 8 : ℝ) ^ i * (4 : ℝ) ^ i = (1 / 2 : ℝ) ^ i := by
    rw [← mul_pow]
    norm_num
  have hpow : (1 / 8 : ℝ) ^ i * (4 : ℝ) ^ (i + 1) = 4 * (1 / 2 : ℝ) ^ i := by
    rw [pow_succ]
    linear_combination 4 * h48
  calc faceTerm (w i) (h i) (u (i + 1)) ^ 2
      ≤ 64 * κ ^ 2 * (1 / 8 : ℝ) ^ i * wNormSq (w 0) (h 0) *
          wNormSq (w (i + 1)) (u (i + 1)) := hF
    _ ≤ 64 * κ ^ 2 * (1 / 8 : ℝ) ^ i * wNormSq (w 0) (h 0) * ((4 : ℝ) ^ (i + 1) * n) :=
        mul_le_mul_of_nonneg_left (hN i hi) hc
    _ = 256 * κ ^ 2 * (1 / 2 : ℝ) ^ i * wNormSq (w 0) (h 0) * n := by
        linear_combination (64 * κ ^ 2 * wNormSq (w 0) (h 0) * n) * hpow

/-- **THE FACE TERMS OF ALL THE LEVELS.** Under the hypotheses of
    `faceTerm_level_sq_le_of_scaled` with `0 ≤ n`: for every `ε > 0`,

      `Σ_{i < J} |faceTerm (w i) (h i) (u (i+1))| ≤ ε wNormSq (w 0) (h 0) + 768 κ² ε⁻¹ n`.

    The constants are free of the depth `J`. -/
theorem sum_abs_faceTerm_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    {κ : ℝ} (hκ : 0 ≤ κ) (hw0 : ∀ x : Site4D (scaleBox4D 0 Nc), 0 ≤ w 0 x)
    (hbase : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |w 0 (stepEquiv μ x) - w 0 x| ≤ κ * w 0 x)
    (hend : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |w 0 (stepEquiv μ x) - w 0 x| ≤ κ * w 0 (stepEquiv μ x))
    (n : ℝ) (hn : 0 ≤ n)
    (hN : ∀ i, i < J → wNormSq (w (i + 1)) (u (i + 1)) ≤ (4 : ℝ) ^ (i + 1) * n)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ i ∈ Finset.range J, |faceTerm (w i) (h i) (u (i + 1))| ≤
      ε * wNormSq (w 0) (h 0) + 768 * κ ^ 2 * ε⁻¹ * n := by
  have hW := wNormSq_nonneg (w 0) hw0 (h 0)
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hεε : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hterm : ∀ i ∈ Finset.range J, |faceTerm (w i) (h i) (u (i + 1))| ≤
      ε / 4 * wNormSq (w 0) (h 0) * (3 / 4 : ℝ) ^ i +
        256 * κ ^ 2 * ε⁻¹ * n * (2 / 3 : ℝ) ^ i := by
    intro i hi
    have hsq := faceTerm_level_sq_le_of_scaled Nc J h u w h0 hpull hw hκ hw0 hbase hend n hN i
      (Finset.mem_range.mp hi)
    have ha : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ i := by positivity
    have hb : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ i := by positivity
    have hpow : (3 / 4 : ℝ) ^ i * (2 / 3 : ℝ) ^ i = (1 / 2 : ℝ) ^ i := by
      rw [← mul_pow]
      norm_num
    have hP : (0 : ℝ) ≤ ε / 4 * wNormSq (w 0) (h 0) * (3 / 4 : ℝ) ^ i :=
      mul_nonneg (mul_nonneg (by positivity) hW) ha
    have hQ : (0 : ℝ) ≤ 256 * κ ^ 2 * ε⁻¹ * n * (2 / 3 : ℝ) ^ i :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hεi.le) hn) hb
    have hPQ : 4 * (ε / 4 * wNormSq (w 0) (h 0) * (3 / 4 : ℝ) ^ i) *
        (256 * κ ^ 2 * ε⁻¹ * n * (2 / 3 : ℝ) ^ i) =
        256 * κ ^ 2 * (1 / 2 : ℝ) ^ i * wNormSq (w 0) (h 0) * n := by
      linear_combination
        (256 * κ ^ 2 * n * wNormSq (w 0) (h 0) * ((3 / 4 : ℝ) ^ i * (2 / 3 : ℝ) ^ i)) * hεε +
          (256 * κ ^ 2 * n * wNormSq (w 0) (h 0)) * hpow
    have hle : faceTerm (w i) (h i) (u (i + 1)) ^ 2 ≤
        (ε / 4 * wNormSq (w 0) (h 0) * (3 / 4 : ℝ) ^ i +
          256 * κ ^ 2 * ε⁻¹ * n * (2 / 3 : ℝ) ^ i) ^ 2 := by
      nlinarith [sq_nonneg (ε / 4 * wNormSq (w 0) (h 0) * (3 / 4 : ℝ) ^ i -
        256 * κ ^ 2 * ε⁻¹ * n * (2 / 3 : ℝ) ^ i), hsq, hPQ]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hle (add_nonneg hP hQ))
  have h34 : ∑ i ∈ Finset.range J, (3 / 4 : ℝ) ^ i ≤ 4 := by
    rw [sum_range_three_fourths]
    have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ J := by positivity
    linarith
  have h23 : ∑ i ∈ Finset.range J, (2 / 3 : ℝ) ^ i ≤ 3 := by
    rw [sum_range_two_thirds]
    have : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ J := by positivity
    linarith
  have hA : (0 : ℝ) ≤ ε / 4 * wNormSq (w 0) (h 0) := mul_nonneg (by positivity) hW
  have hB : (0 : ℝ) ≤ 256 * κ ^ 2 * ε⁻¹ * n :=
    mul_nonneg (mul_nonneg (by positivity) hεi.le) hn
  calc ∑ i ∈ Finset.range J, |faceTerm (w i) (h i) (u (i + 1))|
      ≤ ∑ i ∈ Finset.range J, (ε / 4 * wNormSq (w 0) (h 0) * (3 / 4 : ℝ) ^ i +
          256 * κ ^ 2 * ε⁻¹ * n * (2 / 3 : ℝ) ^ i) := Finset.sum_le_sum hterm
    _ = ε / 4 * wNormSq (w 0) (h 0) * ∑ i ∈ Finset.range J, (3 / 4 : ℝ) ^ i +
          256 * κ ^ 2 * ε⁻¹ * n * ∑ i ∈ Finset.range J, (2 / 3 : ℝ) ^ i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ε / 4 * wNormSq (w 0) (h 0) * 4 + 256 * κ ^ 2 * ε⁻¹ * n * 3 :=
        add_le_add (mul_le_mul_of_nonneg_left h34 hA) (mul_le_mul_of_nonneg_left h23 hB)
    _ = ε * wNormSq (w 0) (h 0) + 768 * κ ^ 2 * ε⁻¹ * n := by ring

end

end Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D
