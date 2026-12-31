/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheTurnOfABlockAndTheRoughPlacesOfALevelUnderCostsOfAnyCoefficient4D

/-!
# The chance of leaving a box at every outside has a lower bound from the kernel alone

Namespace `Aperanton.ChanceOfLeavingABoxAtEveryOutside4D`.

## What it binds

`turned γ U`: the fine field after the gauge change that has the value `γ z` at all sites of the
block `z` (root 2893); `patchLinks S u U₀`: the field with the values `u` at the links of the set
`S` and those of `U₀` at all others; `heldWeight k W V`: the link kernels at the coarse field `V`
times the fine weight `W` (root 2803); `stepSetCondExpectW G s 0 w S F V U₀`: the mean of `F` over
the links of `S` under the weight `w`, all other links held at `U₀`; `ladFine`, `ladStep`,
`stapledFactors`: the fine weight and the mean of a step of a ladder, and the kernels of the stapled
average (root 2840).

## What it proves

1. AT EVERY OUTSIDE (`exp_half_le_of_box_held`). Let the links of a set `S` be free and all others
   held at any values `U₀`, let `S` hold every link with an end in the block `z`, let the turn of
   this block by `g` carry the set `A` of fine fields off itself, and let each coarse link at the
   block pay at most `exp (-p)` for the turn at the fields of `A`. Then the chance of not being in
   `A` is at least `exp (-(8 p)) / 2`, for every positive continuous gauge invariant fine weight.
   The turn acts on the free links alone (`turnedOn`, `patchLinks_turnedOn`) and keeps the product
   of their Haar measures (`measurePreserving_turnedOn`).
2. FOR A LADDER WITH STAPLED KERNELS AND ANY COSTS: the chance under the step `j` is at least
   `exp (-(16 |aSeq j| B)) / 2`, `B` a bound of the class function, at every coarse field
   (`exp_half_le_of_stapled_box`), and so is the chance with any links held that have no end in the
   block, at every value of them (`exp_half_le_of_stapled_box_held`).

## The proof

Substitute the turned links in the integral over the free links outside `A`. The kernel at the
turned field and `V` is the kernel at the field and `V` turned back, which differs from `V` at the
eight coarse links at the block; the weight stays. So the integral outside `A` is at least `exp (-(8
p))` times the integral over `A`, and the two add up to the whole.

## The row

Root 2893 has `exp (-(16 |aSeq j| B)) (1 - q) ≤ q` for the mean of a whole step. A bound of one
member of a step that is asked at every outside, the values of the other links held, meets the same
number: this is the form in which the healing of a step at every outside (root 2860) is asked.

## The constants at the values the hypotheses force

For SU(2) with the trace of the representation of dimension two, `B = 2`: the chance is at least
`exp (-(32 a)) / 2`. AGAINST THE QUANTITY IT STANDS BESIDE: a bound `exp (-P)` of the same chance
has `P ≤ 32 a + log 2`, at every outside.

## The controls

`a = 0`: the chance is at least one half, and the group of two elements with the box of the fields
that have the value one at one free link from the block to another block has it equal to one half.
The forged claim leaves out the factor one half, which this example refutes. `A` empty: the chance
is one.

## The field it works towards

The clause on the moments of the annulus mean, the first of `CoverAnnulusOrdersLayer2AHyp` (root
2371), the second premise of the end theorem of SU(2) (root 2769): it fixes the largest exponent
that a bound of a member of a step at every outside may carry there.

## The names it supplies

`turnedOn`; `patchLinks_turnedOn`; `measurePreserving_turnedOn`; `exp_half_le_of_box_held`;
`exp_half_le_of_stapled_box`; `exp_half_le_of_stapled_box_held`.

## The domain of the statements

Every compact group with a second countable Hausdorff topology, every continuous class function,
every ladder with the laws of root 2840, every coupling, every number of levels, every set of free
links that holds the links with an end in the block, every outside. Every statement is one about a
finite lattice.
-/

set_option autoImplicit false

namespace Aperanton.ChanceOfLeavingABoxAtEveryOutside4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
open Aperanton.TurnOfABlockAndRoughPlacesUnderCostsOfAnyCoefficient4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
  (patchLinks patchLinks_of_pos patchLinks_of_neg)
open Aperanton.OneRungFourPointRatioEnlargement4D (continuous_patchLinks_pair)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)

noncomputable section

/-! ### 1. The turn of a block, the links of a set free and all others held -/

section Held

/-- The turn by `γ` on the values of the links of a set alone. -/
def turnedOn {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (γ : Site4D Nc → G) (S : Link4D Nf → Prop)
    (u : Subtype S → G) : Subtype S → G :=
  fun e ↦ fineLiftGauge γ e.1.1 * u e * (fineLiftGauge γ (shiftSite4D e.1.1 e.1.2))⁻¹

/-- **(1) `patchLinks_turnedOn`.** The turn of a block moves only the links with an end in it: when
the set holds all of these, the turned field has the same values off the set. -/
theorem patchLinks_turnedOn {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} (g : G)
    {S : Link4D Nf → Prop} [DecidablePred S]
    (hS : ∀ e, fineBlock4D hNf e.1 = z ∨ fineBlock4D hNf (shiftSite4D e.1 e.2) = z → S e)
    (u : Subtype S → G) (U : Link4D Nf → G) :
    patchLinks S (turnedOn (Pi.mulSingle z g : Site4D Nc → G) S u) U =
      turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U) := by
  funext e
  have h1 : turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U) e =
      fineLiftGauge (Pi.mulSingle z g : Site4D Nc → G) e.1 * patchLinks S u U e *
        (fineLiftGauge (Pi.mulSingle z g : Site4D Nc → G) (shiftSite4D e.1 e.2))⁻¹ := rfl
  by_cases he : S e
  · rw [patchLinks_of_pos S _ U he, h1, patchLinks_of_pos S u U he]
    rfl
  · obtain ⟨h3, h4⟩ := not_or.mp fun h ↦ he (hS e h)
    have e1 : fineLiftGauge (Nf := Nf) (Pi.mulSingle z g : Site4D Nc → G) e.1 = 1 := by
      change (Pi.mulSingle z g : Site4D Nc → G) (fineBlock4D hNf e.1) = 1
      exact Pi.mulSingle_eq_of_ne h3 _
    have e2 : fineLiftGauge (Nf := Nf) (Pi.mulSingle z g : Site4D Nc → G)
        (shiftSite4D e.1 e.2) = 1 := by
      change (Pi.mulSingle z g : Site4D Nc → G) (fineBlock4D hNf (shiftSite4D e.1 e.2)) = 1
      exact Pi.mulSingle_eq_of_ne h4 _
    rw [patchLinks_of_neg S _ U he, h1, patchLinks_of_neg S u U he, e1, e2, one_mul, inv_one,
      mul_one]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {k : Link4D Nc → (Link4D Nf → G) → G → ℝ}
  {Rd : Link4D Nc → Finset (Site4D Nc)} {W : (Link4D Nf → G) → ℝ}

omit [T2Space G] [SecondCountableTopology G] [∀ μ, NeZero (Nc μ)] in
/-- The turn on the links of a set keeps the product of the Haar measures. -/
theorem measurePreserving_turnedOn (γ : Site4D Nc → G) (S : Link4D Nf → Prop) [DecidablePred S] :
    MeasurePreserving (turnedOn (Nf := Nf) γ S)
      (Measure.pi fun _ : Subtype S ↦ probHaar G) (Measure.pi fun _ : Subtype S ↦ probHaar G) :=
  measurePreserving_pi (fun _ : Subtype S ↦ probHaar G) (fun _ : Subtype S ↦ probHaar G)
    fun e ↦ measurePreserving_bilateral_mul G (fineLiftGauge γ e.1.1)
      (fineLiftGauge γ (shiftSite4D e.1.1 e.1.2))⁻¹

/-- **(1) `exp_half_le_of_box_held`.** THE CHANCE OF LEAVING A BOX IS AT LEAST A POWER OF THE
KERNEL, AT EVERY OUTSIDE. The links of the set `S` are free, all others have any values `U₀`. If
`S` holds the links with an end in the block `z`, if the turn of this block by `g` leaves the set
`A`, and if one coarse link at the block pays at most `p` for the turn at the fields of `A`, then
the chance of not being in `A` is at least `exp (-(8 p)) / 2`. The fine weight is any positive
continuous gauge invariant one, and the bound does not read it. -/
theorem exp_half_le_of_box_held (h : StepKernel G hNf k Rd) (hWc : Continuous W)
    (hWp : ∀ U, 0 < W U)
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    {s : G → ℝ} (hs : Continuous s) (z : Site4D Nc) (g : G) {A : Set (Link4D Nf → G)}
    (hA : MeasurableSet A) (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A)
    {S : Link4D Nf → Prop} [DecidablePred S]
    (hS : ∀ e, fineBlock4D hNf e.1 = z ∨ fineBlock4D hNf (shiftSite4D e.1 e.2) = z → S e)
    (V : Link4D Nc → G) (U₀ : Link4D Nf → G) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ U ∈ A, ∀ ℓ ∈ linksAt z, Real.exp (-p) * k ℓ U (V ℓ) ≤
      k ℓ U (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V ℓ)) :
    Real.exp (-(8 * p)) / 2 ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s 0 (heldWeight k W V) S
      (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V U₀ := by
  rw [stepSetCondExpectW_zero G hs]
  obtain ⟨w, hw⟩ : ∃ w : (Link4D Nf → G) → ℝ, w = heldWeight k W V := ⟨_, rfl⟩
  rw [← hw]
  have hpc : Continuous fun u : Subtype S → G ↦ patchLinks S u U₀ :=
    (continuous_patchLinks_pair G S).comp ((continuous_const (y := U₀)).prodMk continuous_id)
  have hwc : Continuous w := by
    rw [hw]
    exact (h.link.continuous_kerOf V).mul hWc
  have hwp : ∀ U, 0 < w U := fun U ↦ by
    rw [hw]
    exact mul_pos (h.link.kerOf_pos U V) (hWp U)
  have hm : ∀ {B : Set (Link4D Nf → G)}, MeasurableSet B →
      Measurable (B.indicator fun _ ↦ (1 : ℝ)) := fun hB ↦ measurable_const.indicator hB
  have hb : ∀ (B : Set (Link4D Nf → G)) (U : Link4D Nf → G),
      |B.indicator (fun _ ↦ (1 : ℝ)) U| ≤ 1 := fun B U ↦ by
    by_cases hU : U ∈ B
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hb0 : ∀ (B : Set (Link4D Nf → G)) (U : Link4D Nf → G),
      0 ≤ B.indicator (fun _ ↦ (1 : ℝ)) U := fun B U ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  have hi1 : ∀ {φ : (Subtype S → G) → Link4D Nf → G}, Continuous φ →
      Integrable (fun u ↦ w (φ u)) (Measure.pi fun _ : Subtype S ↦ probHaar G) := fun hφ ↦
    (hwc.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : ∀ {φ : (Subtype S → G) → Link4D Nf → G}, Continuous φ →
      ∀ {B : Set (Link4D Nf → G)}, MeasurableSet B →
        Integrable (fun u ↦ w (φ u) * B.indicator (fun _ ↦ (1 : ℝ)) (φ u))
          (Measure.pi fun _ : Subtype S ↦ probHaar G) := fun hφ B hB ↦
    (hi1 hφ).mul_bdd ((hm hB).comp hφ.measurable).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]
        exact hb _ _)
  have hT := measurePreserving_turnedOn (G := G) (Pi.mulSingle z g : Site4D Nc → G) S
  have htc : Continuous fun u : Subtype S → G ↦
      turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀) :=
    (gaugeHomeomorph4D G (N := Nf)
      (fineLiftGauge (Pi.mulSingle z g : Site4D Nc → G))).continuous.comp hpc
  -- the chance outside the set, read at the turned fields
  have e : (∫ u : Subtype S → G, w (patchLinks S u U₀) *
      Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) =
      ∫ u : Subtype S → G, w (turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀)) *
        Aᶜ.indicator (fun _ ↦ (1 : ℝ))
          (turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀))
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
    have hmeas : Measurable fun u : Subtype S → G ↦ w (patchLinks S u U₀) *
        Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀) :=
      (hwc.comp hpc).measurable.mul ((hm hA.compl).comp hpc.measurable)
    conv_lhs => rw [← hT.map_eq]
    rw [integral_map hT.measurable.aemeasurable hmeas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [patchLinks_turnedOn hNf g hS u U₀]
  have key : Real.exp (-(8 * p)) * (∫ u : Subtype S → G, w (patchLinks S u U₀) *
      A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) ≤
      ∫ u : Subtype S → G, w (patchLinks S u U₀) *
        Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
    rw [e, ← integral_const_mul]
    refine integral_mono ((hi hpc hA).const_mul _) (hi htc hA.compl) fun u ↦ ?_
    dsimp only
    by_cases hU : patchLinks S u U₀ ∈ A
    · have h1 := exp_mul_kerOf_le_of_linksAt (fun ℓ U v ↦ h.link.pos ℓ U v) z g
        (patchLinks S u U₀) V hp0 (hp _ hU)
      have h4 : W (turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀)) =
          W (patchLinks S u U₀) := hWi _ _
      have h2 : w (turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀)) =
          kerOf k (patchLinks S u U₀) (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V) *
            W (patchLinks S u U₀) := by
        rw [hw]
        change kerOf k (turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀)) V *
          W (turned (Pi.mulSingle z g : Site4D Nc → G) (patchLinks S u U₀)) = _
        rw [kerOf_turned h, h4]
      have h3 : w (patchLinks S u U₀) =
          kerOf k (patchLinks S u U₀) V * W (patchLinks S u U₀) := by
        rw [hw]
        rfl
      rw [Set.indicator_of_mem hU, Set.indicator_of_mem (Set.mem_compl (hleave _ hU)), mul_one,
        mul_one, h2, h3, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (hWp _).le
    · rw [Set.indicator_of_notMem hU, mul_zero, mul_zero]
      exact mul_nonneg (hwp _).le (hb0 _ _)
  -- the two chances add up to the whole
  have hsum : (∫ u : Subtype S → G, w (patchLinks S u U₀)
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) =
      (∫ u : Subtype S → G, w (patchLinks S u U₀) *
        A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) +
        ∫ u : Subtype S → G, w (patchLinks S u U₀) *
          Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
    rw [← integral_add (hi hpc hA) (hi hpc hA.compl)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hU : patchLinks S u U₀ ∈ A
    · rw [Set.indicator_of_mem hU, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hU)]
      ring
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_mem (Set.mem_compl hU)]
      ring
  have hZ0 : 0 < ∫ u : Subtype S → G, w (patchLinks S u U₀)
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
    have hsup : Function.support (fun u : Subtype S → G ↦ w (patchLinks S u U₀)) = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ (hwp _).ne'
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hwp _).le) (hi1 hpc), hsup, measure_univ]
    exact one_pos
  have hE1 : Real.exp (-(8 * p)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc0 : 0 ≤ ∫ u : Subtype S → G, w (patchLinks S u U₀) *
      Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) :=
    integral_nonneg fun u ↦ mul_nonneg (hwp _).le (hb0 _ _)
  have k1 := mul_le_mul_of_nonneg_right hE1 hc0
  rw [le_div_iff₀ hZ0, hsum]
  linarith

end Held

/-! ### 2. The same for the steps of a ladder with stapled kernels and any costs -/

section LadderHeld

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {s : G → ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Rd : LadderReads Nc}

/-- **(2) `exp_half_le_of_stapled_box`.** THE CHANCE UNDER A STEP, FROM BELOW: for a ladder with the
stapled kernels of the sharpnesses `aSeq`, any costs, any depth, any coupling and any coarse field,
if the turn of one block by some `g` leaves the set `A` of fine fields, the chance under the step
`j` of not being in `A` is at least `exp (-(16 |aSeq j| B)) / 2`. -/
theorem exp_half_le_of_stapled_box (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) {B : ℝ} (hB : ∀ g, |s g| ≤ B) (β₀ : ℝ)
    {aSeq : ℕ → ℝ} {cost : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hKr : LadderLaws G Nc ⟨stapledFactors G s aSeq Nc, cost⟩ Rd) (r j : ℕ)
    (z : Site4D (scaleBox4D j Nc)) (g : G) {A : Set (Link4D (scaleBox4D (j + 1) Nc) → G)}
    (hA : MeasurableSet A) (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A)
    (V : Link4D (scaleBox4D j Nc) → G) :
    Real.exp (-(16 * |aSeq j| * B)) / 2 ≤
      ladStep s β₀ Nc ⟨stapledFactors G s aSeq Nc, cost⟩ r j (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V := by
  obtain ⟨q, hq⟩ : ∃ q, ladStep s β₀ Nc ⟨stapledFactors G s aSeq Nc, cost⟩ r j
      (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V = q := ⟨_, rfl⟩
  have h := exp_mul_one_sub_le_of_stapled_box hs hs_conj hB β₀ hKr r j z g hA hleave V hq.le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have hE1 : Real.exp (-(16 * |aSeq j| * B)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hB0))
  have hE0 := Real.exp_pos (-(16 * |aSeq j| * B))
  rw [hq]
  by_cases hh : q ≤ 1 / 2
  · have k := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - q) hE0.le
    linarith
  · linarith [not_le.mp hh]

/-- **(2) `exp_half_le_of_stapled_box_held`.** THE SAME AT EVERY OUTSIDE: some links are held at any
values `U₀`, and the free ones hold all the links with an end in the block. The chance of leaving
the set is at least `exp (-(16 |aSeq j| B)) / 2`: no bound of a member of a step that holds at every
outside can stand below it, whatever the costs are. -/
theorem exp_half_le_of_stapled_box_held (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) {B : ℝ} (hB : ∀ g, |s g| ≤ B) (β₀ : ℝ)
    {aSeq : ℕ → ℝ} {cost : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hKr : LadderLaws G Nc ⟨stapledFactors G s aSeq Nc, cost⟩ Rd) (r j : ℕ)
    (z : Site4D (scaleBox4D j Nc)) (g : G) {A : Set (Link4D (scaleBox4D (j + 1) Nc) → G)}
    (hA : MeasurableSet A) (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A)
    {S : Link4D (scaleBox4D (j + 1) Nc) → Prop} [DecidablePred S]
    (hS : ∀ e : Link4D (scaleBox4D (j + 1) Nc),
      fineBlock4D (Nc := scaleBox4D j Nc) (fun _ ↦ rfl) e.1 = z ∨
        fineBlock4D (Nc := scaleBox4D j Nc) (fun _ ↦ rfl) (shiftSite4D e.1 e.2) = z → S e)
    (V : Link4D (scaleBox4D j Nc) → G) (U₀ : Link4D (scaleBox4D (j + 1) Nc) → G) :
    Real.exp (-(16 * |aSeq j| * B)) / 2 ≤
      stepSetCondExpectW G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s 0
        (heldWeight (stapledFactors G s aSeq Nc j)
          (ladFine G s β₀ Nc ⟨stapledFactors G s aSeq Nc, cost⟩ r j) V) S
            (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V U₀ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  obtain ⟨hFc, hFp⟩ := ladFine_props G hs β₀ Nc hKr r j
  have h := exp_half_le_of_box_held (hKr.step j) hFc hFp (ladFine_gauge hs_conj β₀ hKr r j) hs z g
    hA hleave hS V U₀ (p := 2 * (|aSeq j| * B)) (by positivity)
    fun U _ ℓ _ ↦ exp_mul_stapledFactors_le hB aSeq j ℓ U (V ℓ) _
  have e : 8 * (2 * (|aSeq j| * B)) = 16 * |aSeq j| * B := by ring
  rwa [e] at h

end LadderHeld

end

end Aperanton.ChanceOfLeavingABoxAtEveryOutside4D
