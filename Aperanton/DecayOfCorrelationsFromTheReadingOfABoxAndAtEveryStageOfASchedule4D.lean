/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
import Aperanton.WilsonSlabCluster4D

/-!
# The decay of correlations from the reading of a box, and at every stage of a schedule

Namespace `Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D`.

`wilson_two_slab_cluster` bounds the connected correlation of two slabs of gauge-invariant slice
functions by powers of `exp A - 1`, `A` the comparison of the circle of the length `N` over a
slice. Here the same bound is read from the comparison of a BOX, and then at every stage of the
walk along a schedule.

* `box_two_slab_cluster_of_le`: on the periodic lattice `cons4 L (slice4 M)` (spatial sides
  `4M`, any time circle `L`), where the box of the side `M` reads at most `r ≤ 1 / 86`: for two
  slabs of slice functions with `g` free slices between them and `g' ≥ M - 1` free slices on the
  other side,

  `|⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩| ≤ C₁ C₂ ((86 r) ^ ((g + 1) / M) + 6 (86 r) ^ ⌊(g' + 1) / M⌋)`.

* `carrier_two_slab_cluster_at_the_stage_sides`,
  `simple_two_slab_cluster_at_the_stage_sides`: with the step of the walk asked at one box at
  each stage, at every stage `k` and every side `M ≥ 32 · stageSide J M₀ k` the same bound holds
  at the coupling `b k` with the base `43 / 350`: the correlations decay in the time distance at
  the rate `log (350 / 43) / M`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonSlabCluster4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

noncomputable section

/-! ## Part 1. The bound from the reading of a box -/

section Box

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The decay of correlations from the reading of a box.** On the periodic lattice
    `cons4 L (slice4 M)`, at a coupling `β ≥ 0`, where the box of the side `M` reads at most
    `r ≤ 1 / 86`: let `F₁` be a product of gauge-invariant slice functions on `ℓ₁.length`
    consecutive slices from the slice `p`, `F₂` such a product on `ℓ₂.length` consecutive
    slices, with `g` free slices between the two slabs and `g'` free slices on the other side
    of the time circle, `M ≤ g' + 1`. Then

    `|⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩| ≤ C₁ C₂ ((86 r) ^ ((g + 1) / M) + 6 (86 r) ^ ⌊(g' + 1) / M⌋)`,

    `C₁`, `C₂` the products of the bounds of the slice functions. -/
theorem box_two_slab_cluster_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) [NeZero M] (L : ℕ) [NeZero L] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β M ≤ r) (hr86 : r ≤ 1 / 86)
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G (slice4 M))) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (g g' : ℕ) (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M))
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) -
      ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M)) (slabFn p ℓ₁) *
        ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M))
          (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂)| ≤
      slabC ℓ₁ * slabC ℓ₂ *
        ((86 * r) ^ (((g + 1 : ℕ) : ℝ) / (M : ℝ)) + 6 * (86 * r) ^ ((g' + 1) / M)) := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β M :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β M
  have hr0 : 0 ≤ r := hA0.trans hr
  obtain ⟨hq1, hq0⟩ := q0_4d_le_mul hA0 (hr.trans (hr86.trans (by norm_num)))
  have hlog : (11 : ℝ) * swapDefect4D G (charPlaq G R) β M ≤ Real.log 2 := by
    have := SwapDefectChain.two_fifths_lt_log_two
    linarith
  have hE : exactAxis0Defect G R β M (slice4 M) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β M) :=
    (kernel_box_facts G R hβ M).2.2 (hq1.trans hlog)
  have hE43 : exactAxis0Defect G R β M (slice4 M) ≤ 43 * r := by linarith
  have hlt : exactAxis0Defect G R β M (slice4 M) < Real.log 2 := by
    have h2 := Real.log_two_gt_d9
    have h3 : (43 : ℝ) * r ≤ 1 / 2 := by linarith
    norm_num at h2
    linarith
  have h := wilson_two_slab_cluster G R hβ (slice4 M) M L hlt p ℓ₁ ℓ₂ hne₁ hne₂ g g' hL hg'
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G R β M (slice4 M)) - 1 := by
    have := Real.add_one_le_exp (exactAxis0Defect G R β M (slice4 M))
    have h0 := (kernel_box_facts G R hβ M).2.1
    linarith
  have hη : Real.exp (exactAxis0Defect G R β M (slice4 M)) - 1 ≤ 86 * r := by
    have h1 : Real.exp (exactAxis0Defect G R β M (slice4 M)) ≤ Real.exp (43 * r) :=
      Real.exp_le_exp.mpr hE43
    have h2 := exp_fortythree_mul_sub_one_le hr0 hr86
    linarith
  have hp1 : (Real.exp (exactAxis0Defect G R β M (slice4 M)) - 1) ^
        (((g + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ (86 * r) ^ (((g + 1 : ℕ) : ℝ) / (M : ℝ)) :=
    Real.rpow_le_rpow hη0 hη (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hp2 : (Real.exp (exactAxis0Defect G R β M (slice4 M)) - 1) ^ ((g' + 1) / M) ≤
      (86 * r) ^ ((g' + 1) / M) := pow_le_pow_left₀ hη0 hη _
  have hC : 0 ≤ slabC ℓ₁ * slabC ℓ₂ := mul_nonneg (slabC_nonneg ℓ₁) (slabC_nonneg ℓ₂)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  linarith

end Box

/-! ## Part 2. Every stage of the walk along a schedule -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The decay of correlations at every stage of the walk along a schedule.** For a gauge
    carrier, couplings `b k ≥ 0`, a side `M₀ > 0` cold at `b 0` and depths `J k`, with the step
    asked at the one box of each stage as in `swapDefect4D_stageSide_le`: at every stage `k`
    and every side `M ≥ 32 · stageSide J M₀ k`, on the periodic lattice `cons4 L (slice4 M)` at
    the coupling `b k`, two slabs of gauge-invariant slice functions with `g` free slices
    between them and `g' ≥ M - 1` free slices on the other side satisfy

    `|⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩| ≤ C₁ C₂ ((43 / 350) ^ ((g + 1) / M) + 6 (43 / 350) ^ ⌊(g' + 1) / M⌋)`. -/
theorem carrier_two_slab_cluster_at_the_stage_sides {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45)
    (k : ℕ) (M : ℕ) [NeZero M] (hM : 32 * stageSide J M₀ k ≤ M) (L : ℕ) [NeZero L]
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G (slice4 M))) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (g g' : ℕ) (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G C.rep) (b k) (cons4 L (slice4 M))
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) -
      ymExpect4D G (charPlaq G C.rep) (b k) (cons4 L (slice4 M)) (slabFn p ℓ₁) *
        ymExpect4D G (charPlaq G C.rep) (b k) (cons4 L (slice4 M))
          (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂)| ≤
      slabC ℓ₁ * slabC ℓ₂ *
        ((43 / 350 : ℝ) ^ (((g + 1 : ℕ) : ℝ) / (M : ℝ)) + 6 * (43 / 350 : ℝ) ^ ((g' + 1) / M)) := by
  have hplaq : C.wilsonPlaq = charPlaq G C.rep := rfl
  have h700 := swapDefect4D_le_of_thirtytwo_stageSide_le C J b hM₀ hbase hstep k hM
  rw [hplaq] at h700
  have h := box_two_slab_cluster_of_le G C.rep (hbpos k) M L h700 (by norm_num) p ℓ₁ ℓ₂
    hne₁ hne₂ g g' hL hg'
  have e : (86 : ℝ) * (1 / 700) = 43 / 350 := by norm_num
  rw [e] at h
  exact h

end Carrier

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The decay of correlations at every stage, for every compact connected simple Lie
    group.** With the proved cold window at the side `13728`, couplings `b k ≥ 0` with `b 0` in
    that window, depths `J k`, and the step asked at the one box of each stage as in
    `simple_swapDefect4D_stageSide_le`: at every stage `k` and every side
    `M ≥ 32 · stageSide J 13728 k`, on the periodic lattice `cons4 L (slice4 M)` at the coupling
    `b k`, two slabs of gauge-invariant slice functions with `g` free slices between them and
    `g' ≥ M - 1` free slices on the other side satisfy

    `|⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩| ≤ C₁ C₂ ((43 / 350) ^ ((g + 1) / M) + 6 (43 / 350) ^ ⌊(g' + 1) / M⌋)`. -/
theorem simple_two_slab_cluster_at_the_stage_sides
    (L₀ : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) (b : ℕ → ℝ)
    (hbpos : ∀ k : ℕ, 0 ≤ b k) (hb0' : b 0 ≤ dobrushinColdCeiling L₀.repDim)
    (hstep : ∀ k : ℕ,
      swapDefect4D G L₀.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L₀.carrier.wilsonPlaq (b k)
        (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤ deepBar (J k + 1) →
      swapDefect4D G L₀.carrier.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) ≤ 1 / 45)
    (k : ℕ) (M : ℕ) [NeZero M] (hM : 32 * stageSide J 13728 k ≤ M) (L : ℕ) [NeZero L]
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G (slice4 M))) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (g g' : ℕ) (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G L₀.carrier.rep) (b k) (cons4 L (slice4 M))
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) -
      ymExpect4D G (charPlaq G L₀.carrier.rep) (b k) (cons4 L (slice4 M)) (slabFn p ℓ₁) *
        ymExpect4D G (charPlaq G L₀.carrier.rep) (b k) (cons4 L (slice4 M))
          (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂)| ≤
      slabC ℓ₁ * slabC ℓ₂ *
        ((43 / 350 : ℝ) ^ (((g + 1 : ℕ) : ℝ) / (M : ℝ)) + 6 * (43 / 350 : ℝ) ^ ((g' + 1) / M)) :=
  carrier_two_slab_cluster_at_the_stage_sides L₀.carrier J b hbpos (M₀ := 13728) (by norm_num)
    (((simple_dobrushin_cold_window G L₀).2.1 (hbpos 0) hb0').2 le_rfl) hstep k M hM L p ℓ₁ ℓ₂
    hne₁ hne₂ g g' hL hg'

end Simple

end

end Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D
