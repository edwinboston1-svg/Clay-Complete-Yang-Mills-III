/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
import Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D

/-!
# Healing at every outside from a cleaning on a ball whose radius the field chooses

Namespace `Aperanton.CleaningOnABallTheFieldChooses4D`.

## What it proves

1. `integral_le_of_cleaning`: `w` a bounded measurable weight on a product of probability spaces,
   `N i` a set of mass at least `m > 0` in each factor. If every `x` with `φ x > 0` has one of
   finitely many regions `R j` with `φ x ≤ q j · w y` for every `y` that agrees with `x` off
   `R j` and lies in the sets `N i` on `R j`, then `∫ φ ≤ (∑ j, q j / m ^ #(R j)) ∫ w`. The
   region is chosen by the configuration, with no condition of measurability on the choice.
2. `exists_collar`: THE COLLAR AT WHICH THE OUTSIDE COSTS LITTLE. For nonnegative energies `e c`
   at cells of distances `d c` from a core and weights `ρ ^ distance`: if the weighted sum at the
   radius `k₀` is below `(1 + (1/ρ - 1) δ/(1 + δ)) ^ k₀` times the energy of the core, then at
   some radius `k < k₀` the weighted energy outside is at most `δ` times the energy inside.
3. `exists_collar_depth`: ONE DEPTH FOR EVERY CORE. When the number of the cells within the
   distance `k` is at most `n (2k + 1)⁴` times the number of the cells of the core and the
   energies are bounded, the depth `k₀` at which 2 applies is one number for every core, every
   number of cells and every field.
4. `stepSetIntegral_le_of_cleaning`, `stepSetCondExpectW_le_of_cleaning`: 1 for the mean of a
   block step over a set `S` of links, at any continuous positive fine weight, at EVERY VALUE OF
   THE LINKS OFF `S`, for one coarse field or two.
5. `stepStapledWeight_le_of_cleaning`: 1 for the weight of the step at two coarse fields: the
   lower bound of the free energy of the next level at a field against its cleaned copy.
6. `stepSetCondExpectW_forall_rough_le`: HEALING AT EVERY OUTSIDE, FOR EVERY CORE. If cleaning a
   rough core on the cells within the distance `k` gains `κ c₁` times the energy inside and loses
   at most `κ K` times the energy outside with the weights `ρ ^ distance`, up to `b k`, then the
   mean over the links of `S`, at every outside, of the event that ALL the cells of the core have
   the energy `e₀` is at most `∑ k < k₀, exp (b k - κ (c₁/2) e₀ #core) / m ^ #(R k)`.

## The row

`oneRung_connectedBadPocket_le` (root 1006) bounds the weight of a connected pocket of bad cells
at every outside for Wilson's weight, by deleting the links of the pocket and by the mean cost of
the touching terms under the law of the rest: it uses that the energy is a sum of local
nonnegative terms. Root 2505 bounds the joint weight of any set of bad cells for any fine weight,
under the law of the whole weight. Statement 6 is at every outside, for every finite core,
connected or not, and for every fine weight: it reads a pointwise inequality between the density
at a field and at its cleaned copy, which the weight of a level can satisfy although its energy
is no sum of local nonnegative terms. A rough outside is met by the choice of the radius: if the
collar at the radius `k` is expensive, its energy is counted inside at the radius `k + 1`.

## The constants at the values the hypotheses force

`κ` the sharpness of the fine weight, `N` balls of the radius `κ^(-1/2)` about the reference:
`m` is a power of `κ`, `b k` is at most a constant times `log κ` times `#(R k)`, and `#(R k)` is
at most `64 (2 k + 1)⁴` times the number `p` of the cells of the core. The bound 6 is then
`k₀ exp (- p (κ c₁ e₀ / 2 - C k₀⁴ log κ))`, AGAINST the exponent `κ c₁ e₀ p` of a lone rough core
in a clean surrounding: one half of it is kept at large `κ`. The depth `k₀` reads `c₁ / K`, `ρ`,
the bound of the energies over `e₀` and the number of the cells of a ball, and neither `κ`, nor
the torus, nor the core. For Wilson's weight `c₁` and `K` are numbers of the dimension and `ρ` is
free, its terms having the range one.

## The controls

With no rough cell asked (`e₀ = 0`) the hypothesis on the depth fails, both sides being compared
with zero, and the statement is not used. With the regions empty the bound 1 reads
`∫ φ ≤ (∑ j, q j) ∫ w` from `φ ≤ (max q) w`. With a collar that is rough at every radius the
energies grow by a fixed factor from each radius to the next until the number of the cells within
the distance `k₀` cannot hold them: this is the contradiction in 2.

## The field it works towards

The class of the weight of a level (`LevelBounds`, root 2727; its return through a step): the
mean of the rough places of the fine field in an annulus, at every value of the field inside and
outside of it, and the cost of a rough coarse field against its cleaned copy. The class carries
the periodic arrangements of the cube field through the levels (`PeriodicArrangementBound`, root
2728), the first of the three statements of the second premise of the end theorem
`complete_of_cold_schedule_and_arrangements_base`.

## Domain of the theorems

1: any finite product of one probability space. 2, 3: any finite set of cells. 4 to 6: every
compact second countable group with its Haar law, every torus of the fine and of the coarse
lattice, every continuous kernel function and every sharpness.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D (stapledBlockKer stapledBlockKer_pos
  continuous_stapledBlockKer_left)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_pos
  patchLinks_of_neg)
open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral stepSetPartition_pos
  stepSetCondExpect_eq_div continuous_patchLinks_pair)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpect_zero_weight_pos)
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D (summable_shell_weight
  shellConst shellConst_nonneg)

namespace Aperanton.CleaningOnABallTheFieldChooses4D

noncomputable section

/-! ## Section 1. A product law: the weight of an event from a cleaning on a chosen region -/

section Product

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

omit [Fintype ι] in
/-- The field that takes the first configuration on `Q` and the second off `Q` is measurable in
    the pair. -/
theorem measurable_piecewise_prod (Q : Finset ι) :
    Measurable fun p : (ι → Ω) × (ι → Ω) ↦ Q.piecewise p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i ∈ Q
  · have e : (fun p : (ι → Ω) × (ι → Ω) ↦ Q.piecewise p.1 p.2 i) = fun p ↦ p.1 i :=
      funext fun p ↦ Finset.piecewise_eq_of_mem Q p.1 p.2 hi
    rw [e]
    exact (measurable_pi_apply i).comp measurable_fst
  · have e : (fun p : (ι → Ω) × (ι → Ω) ↦ Q.piecewise p.1 p.2 i) = fun p ↦ p.2 i :=
      funext fun p ↦ Finset.piecewise_eq_of_notMem Q p.1 p.2 hi
    rw [e]
    exact (measurable_pi_apply i).comp measurable_snd

/-- RESAMPLING A REGION KEEPS THE PRODUCT LAW. -/
theorem measurePreserving_piecewise (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] (Q : Finset ι) :
    MeasurePreserving (fun p : (ι → Ω) × (ι → Ω) ↦ Q.piecewise p.1 p.2)
      ((Measure.pi fun _ : ι ↦ ν₀).prod (Measure.pi fun _ : ι ↦ ν₀))
      (Measure.pi fun _ : ι ↦ ν₀) := by
  classical
  refine ⟨measurable_piecewise_prod Q, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_piecewise_prod Q) (MeasurableSet.univ_pi hs)]
  have e : (fun p : (ι → Ω) × (ι → Ω) ↦ Q.piecewise p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i ↦ if i ∈ Q then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i ↦ if i ∈ Q then Set.univ else s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi' := h i
        by_cases hi : i ∈ Q
        · rw [Finset.piecewise_eq_of_mem Q p.1 p.2 hi] at hi'
          rw [ite_eq_left hi]
          exact hi'
        · rw [ite_eq_right hi]
          exact Set.mem_univ _
      · have hi' := h i
        by_cases hi : i ∈ Q
        · rw [ite_eq_left hi]
          exact Set.mem_univ _
        · rw [Finset.piecewise_eq_of_notMem Q p.1 p.2 hi] at hi'
          rw [ite_eq_right hi]
          exact hi'
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ Q
      · have h := h1 i
        rw [ite_eq_left hi] at h
        rw [Finset.piecewise_eq_of_mem Q p.1 p.2 hi]
        exact h
      · have h := h2 i
        rw [ite_eq_right hi] at h
        rw [Finset.piecewise_eq_of_notMem Q p.1 p.2 hi]
        exact h
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ Q
  · rw [ite_eq_left hi, ite_eq_left hi, measure_univ, mul_one]
  · rw [ite_eq_right hi, ite_eq_right hi, measure_univ, one_mul]

/-- The mass of a box over a region is at least the product of the masses of its sides. -/
theorem pow_card_le_measureReal_box (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] {N : ι → Set Ω}
    {m : ℝ} (hm : 0 ≤ m) (hNm : ∀ i, m ≤ ν₀.real (N i)) (Q : Finset ι) :
    m ^ Q.card ≤ (Measure.pi fun _ : ι ↦ ν₀).real
      (Set.univ.pi fun i ↦ if i ∈ Q then N i else Set.univ) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have e : m ^ Q.card = ∏ i : ι, if i ∈ Q then m else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [e]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · by_cases hi : i ∈ Q
    · rw [ite_eq_left hi]
      exact hm
    · rw [ite_eq_right hi]
      exact zero_le_one
  · by_cases hi : i ∈ Q
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact hNm i
    · rw [ite_eq_right hi, ite_eq_right hi, measure_univ, ENNReal.toReal_one]

/-- **(1) `integral_le_of_cleaning`.** THE WEIGHT OF AN EVENT FROM A CLEANING ON A REGION THE
    FIELD CHOOSES. `w` is a bounded measurable weight on a product of probability spaces, `N i`
    a set of mass at least `m > 0` in each factor. Suppose that for every `x` with `φ x > 0`
    there is one of finitely many regions `R j` such that `φ x ≤ q j · w y` for every `y` that
    agrees with `x` off `R j` and lies in the sets `N i` on `R j`. Then
    `∫ φ ≤ (∑ j, q j / m ^ #(R j)) ∫ w`. The choice of the region carries no condition of
    measurability. -/
theorem integral_le_of_cleaning {J : Type*} (𝒬 : Finset J) (R : J → Finset ι) (q : J → ℝ)
    (hq : ∀ j ∈ 𝒬, 0 ≤ q j) (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] {N : ι → Set Ω}
    (hN : ∀ i, MeasurableSet (N i)) {m : ℝ} (hm : 0 < m) (hNm : ∀ i, m ≤ ν₀.real (N i))
    {φ w : (ι → Ω) → ℝ} (hφ : Integrable φ (Measure.pi fun _ : ι ↦ ν₀)) (hwm : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {B : ℝ} (hwB : ∀ x, w x ≤ B)
    (hclean : ∀ x, 0 < φ x → ∃ j ∈ 𝒬, ∀ y : ι → Ω, (∀ i ∈ R j, y i ∈ N i) →
      φ x ≤ q j * w ((R j).piecewise y x)) :
    ∫ x, φ x ∂(Measure.pi fun _ : ι ↦ ν₀) ≤
      (∑ j ∈ 𝒬, q j / m ^ (R j).card) * ∫ x, w x ∂(Measure.pi fun _ : ι ↦ ν₀) := by
  classical
  have hmp : ∀ Q : Finset ι, MeasurePreserving
      (fun p : (ι → Ω) × (ι → Ω) ↦ Q.piecewise p.1 p.2)
      ((Measure.pi fun _ : ι ↦ ν₀).prod (Measure.pi fun _ : ι ↦ ν₀))
      (Measure.pi fun _ : ι ↦ ν₀) := fun Q ↦ measurePreserving_piecewise ν₀ Q
  have hbox := fun j ↦ pow_card_le_measureReal_box ν₀ hm.le hNm (R j)
  have hNBm : ∀ j, MeasurableSet (Set.univ.pi fun i ↦ if i ∈ R j then N i else Set.univ) :=
    fun j ↦ MeasurableSet.univ_pi fun i ↦ by
      by_cases hi : i ∈ R j
      · rw [ite_eq_left hi]
        exact hN i
      · rw [ite_eq_right hi]
        exact MeasurableSet.univ
  have hNBmem : ∀ (j : J) (y : ι → Ω),
      y ∈ (Set.univ.pi fun i ↦ if i ∈ R j then N i else Set.univ) → ∀ i ∈ R j, y i ∈ N i := by
    intro j y hy i hi
    have h := hy i (Set.mem_univ i)
    simp only [hi, ite_true] at h
    exact h
  have hprob : IsProbabilityMeasure (Measure.pi fun _ : ι ↦ ν₀) := inferInstance
  revert hφ hmp hbox hprob
  generalize (Measure.pi fun _ : ι ↦ ν₀) = ν
  intro hφ hmp hbox hprob
  obtain ⟨NB, hNB⟩ : ∃ NB : J → Set (ι → Ω),
      NB = fun j ↦ Set.univ.pi fun i ↦ if i ∈ R j then N i else Set.univ := ⟨_, rfl⟩
  have hNBm' : ∀ j, MeasurableSet (NB j) := fun j ↦ by rw [hNB]; exact hNBm j
  have hbox' : ∀ j, m ^ (R j).card ≤ ν.real (NB j) := fun j ↦ by rw [hNB]; exact hbox j
  have hNBmem' : ∀ j, ∀ y ∈ NB j, ∀ i ∈ R j, y i ∈ N i := fun j y hy ↦ by
    rw [hNB] at hy
    exact hNBmem j y hy
  -- the weight of the field resampled on the region, on the box
  obtain ⟨F, hF⟩ : ∃ F : J → (ι → Ω) × (ι → Ω) → ℝ,
      F = fun j p ↦ (NB j).indicator (fun _ ↦ (1 : ℝ)) p.1 * w ((R j).piecewise p.1 p.2) :=
    ⟨_, rfl⟩
  have hind0 : ∀ (j : J) (y : ι → Ω), 0 ≤ (NB j).indicator (fun _ ↦ (1 : ℝ)) y := fun j y ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hind1 : ∀ (j : J) (y : ι → Ω), (NB j).indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := fun j y ↦
    Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y
  have hFm : ∀ j, Measurable (F j) := fun j ↦ by
    rw [hF]
    exact ((measurable_const.indicator (hNBm' j)).comp measurable_fst).mul
      (hwm.comp (measurable_piecewise_prod (R j)))
  have hF0 : ∀ j p, 0 ≤ F j p := fun j p ↦ by
    rw [hF]
    exact mul_nonneg (hind0 j p.1) (hw0 _)
  have hFw : ∀ j p, F j p ≤ w ((R j).piecewise p.1 p.2) := fun j p ↦ by
    rw [hF]
    exact mul_le_of_le_one_left (hw0 _) (hind1 j p.1)
  have hFb : ∀ j p, ‖F j p‖ ≤ B := fun j p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 j p)]
    exact (hFw j p).trans (hwB _)
  have hFi : ∀ j, Integrable (F j) (ν.prod ν) := fun j ↦
    Integrable.of_bound (hFm j).aestronglyMeasurable B (Filter.Eventually.of_forall (hFb j))
  have hIi : ∀ j, Integrable (fun x ↦ ∫ y, F j (y, x) ∂ν) ν := fun j ↦
    (hFi j).integral_prod_right
  have hIle : ∀ j, ∫ x, ∫ y, F j (y, x) ∂ν ∂ν ≤ ∫ x, w x ∂ν := by
    intro j
    rw [← integral_prod_symm (F j) (hFi j)]
    have hwi : Integrable (fun p : (ι → Ω) × (ι → Ω) ↦ w ((R j).piecewise p.1 p.2))
        (ν.prod ν) :=
      Integrable.of_bound (hwm.comp (measurable_piecewise_prod (R j))).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
          exact hwB _)
    refine (integral_mono (hFi j) hwi (hFw j)).trans (le_of_eq ?_)
    have h1 := integral_map (μ := ν.prod ν) (measurable_piecewise_prod (R j)).aemeasurable
      (f := w) hwm.aestronglyMeasurable
    rw [(hmp (R j)).map_eq] at h1
    exact h1.symm
  -- the pointwise bound
  have hI0 : ∀ j x, 0 ≤ ∫ y, F j (y, x) ∂ν := fun j x ↦ integral_nonneg fun y ↦ hF0 j (y, x)
  have hterm : ∀ j ∈ 𝒬, ∀ x, 0 ≤ q j / m ^ (R j).card * ∫ y, F j (y, x) ∂ν := fun j hj x ↦
    mul_nonneg (div_nonneg (hq j hj) (pow_nonneg hm.le _)) (hI0 j x)
  have hpt : ∀ x, φ x ≤ ∑ j ∈ 𝒬, q j / m ^ (R j).card * ∫ y, F j (y, x) ∂ν := by
    intro x
    by_cases hx : 0 < φ x
    · obtain ⟨j, hj, hle⟩ := hclean x hx
      refine le_trans ?_ (Finset.single_le_sum (fun i hi ↦ hterm i hi x) hj)
      have hmc : 0 < m ^ (R j).card := pow_pos hm _
      have h1 : m ^ (R j).card * φ x ≤ q j * ∫ y, F j (y, x) ∂ν := by
        calc m ^ (R j).card * φ x ≤ ν.real (NB j) * φ x :=
              mul_le_mul_of_nonneg_right (hbox' j) hx.le
          _ = ∫ y, (NB j).indicator (fun _ ↦ φ x) y ∂ν := by
              rw [integral_indicator_const _ (hNBm' j), smul_eq_mul]
          _ ≤ ∫ y, q j * F j (y, x) ∂ν := by
              have hs : Measurable fun y : ι → Ω ↦ F j (y, x) :=
                (hFm j).comp (measurable_id.prodMk measurable_const)
              refine integral_mono ((integrable_const (φ x)).indicator (hNBm' j))
                ((Integrable.of_bound hs.aestronglyMeasurable B
                  (Filter.Eventually.of_forall fun y ↦ hFb j (y, x))).const_mul (q j))
                fun y ↦ ?_
              by_cases hy : y ∈ NB j
              · have e : F j (y, x) = w ((R j).piecewise y x) := by
                  rw [hF]
                  exact (congrArg (· * _) (Set.indicator_of_mem hy _)).trans (one_mul _)
                rw [Set.indicator_of_mem hy, e]
                exact hle y (hNBmem' j y hy)
              · rw [Set.indicator_of_notMem hy]
                exact mul_nonneg (hq j hj) (hF0 j (y, x))
          _ = q j * ∫ y, F j (y, x) ∂ν := integral_const_mul _ _
      rw [div_mul_eq_mul_div, le_div_iff₀ hmc, mul_comm]
      exact h1
    · exact (not_lt.mp hx).trans (Finset.sum_nonneg fun j hj ↦ hterm j hj x)
  calc ∫ x, φ x ∂ν ≤ ∫ x, ∑ j ∈ 𝒬, q j / m ^ (R j).card * ∫ y, F j (y, x) ∂ν ∂ν :=
        integral_mono hφ (integrable_finsetSum 𝒬 fun j _ ↦ (hIi j).const_mul _) hpt
    _ = ∑ j ∈ 𝒬, q j / m ^ (R j).card * ∫ x, ∫ y, F j (y, x) ∂ν ∂ν := by
        rw [integral_finsetSum 𝒬 fun j _ ↦ (hIi j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ j ∈ 𝒬, q j / m ^ (R j).card * ∫ x, w x ∂ν :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hIle j)
          (div_nonneg (hq j hj) (pow_nonneg hm.le _))
    _ = (∑ j ∈ 𝒬, q j / m ^ (R j).card) * ∫ x, w x ∂ν := (Finset.sum_mul _ _ _).symm

end Product

/-! ## Section 2. The collar at which the outside costs little -/

section Collar

variable {α : Type*} [Fintype α]

/-- The sum of the energies with the weights `ρ ^ (d - k)₊` is the sum inside the radius `k` and
    the weighted sum outside it. -/
theorem sum_weighted_eq_inside_add_outside (d : α → ℕ) (e : α → ℝ) (ρ : ℝ) (k : ℕ) :
    ∑ c, ρ ^ (d c - k) * e c =
      ∑ c with d c ≤ k, e c + ∑ c with k < d c, ρ ^ (d c - k) * e c := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ d c ≤ k)]
  congr 1
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hc).2, pow_zero, one_mul]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]

/-- One step outwards adds `(1 / ρ - 1)` times the outside sum. -/
theorem sum_weighted_succ (d : α → ℕ) (e : α → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∑ c, ρ ^ (d c - (k + 1)) * e c =
      ∑ c, ρ ^ (d c - k) * e c + (1 / ρ - 1) * ∑ c with k < d c, ρ ^ (d c - k) * e c := by
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : k < d c
  · rw [ite_eq_left hc]
    obtain ⟨n, hn⟩ : ∃ n, d c - k = n + 1 := ⟨d c - (k + 1), by omega⟩
    have hn' : d c - (k + 1) = n := by omega
    rw [hn, hn', pow_succ]
    field_simp
    ring
  · have h1 : d c - k = 0 := by omega
    have h2 : d c - (k + 1) = 0 := by omega
    rw [ite_eq_right hc, h1, h2, add_zero]

/-- **(2) `exists_collar`.** THE COLLAR AT WHICH THE OUTSIDE COSTS LITTLE. Nonnegative energies
    `e c` at cells of distances `d c` from a core, weights that fall as `ρ ^ distance`. If the
    weighted sum at the radius `k₀` is below `(1 + (1 / ρ - 1) δ / (1 + δ)) ^ k₀` times the
    energy of the core, then at some radius `k < k₀` the weighted energy outside is at most `δ`
    times the energy inside. -/
theorem exists_collar (d : α → ℕ) {e : α → ℝ} (he : ∀ c, 0 ≤ e c) {ρ δ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hδ : 0 < δ) {k₀ : ℕ}
    (hbig : ∑ c, ρ ^ (d c - k₀) * e c <
      (1 + (1 / ρ - 1) * (δ / (1 + δ))) ^ k₀ * ∑ c with d c = 0, e c) :
    ∃ k < k₀, ∑ c with k < d c, ρ ^ (d c - k) * e c ≤ δ * ∑ c with d c ≤ k, e c := by
  by_contra hcon
  push Not at hcon
  have hg : 0 ≤ (1 / ρ - 1) * (δ / (1 + δ)) := by
    refine mul_nonneg ?_ (by positivity)
    rw [sub_nonneg, le_div_iff₀ hρ0, one_mul]
    exact hρ1.le
  have h0 : ∑ c with d c = 0, e c ≤ ∑ c, ρ ^ (d c - 0) * e c := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    by_cases hc : d c = 0
    · rw [ite_eq_left hc, hc, Nat.sub_zero, pow_zero, one_mul]
    · rw [ite_eq_right hc]
      exact mul_nonneg (pow_nonneg hρ0.le _) (he c)
  have hgrow : ∀ k, k ≤ k₀ → (1 + (1 / ρ - 1) * (δ / (1 + δ))) ^ k * ∑ c with d c = 0, e c ≤
      ∑ c, ρ ^ (d c - k) * e c := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      exact h0
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hcon k (by omega)
      have h3 := sum_weighted_eq_inside_add_outside d e ρ k
      rw [sum_weighted_succ d e hρ0 k]
      have h4 : δ / (1 + δ) * ∑ c, ρ ^ (d c - k) * e c ≤
          ∑ c with k < d c, ρ ^ (d c - k) * e c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + δ), h3]
        linarith
      have h5 : 0 ≤ 1 / ρ - 1 := by
        rw [sub_nonneg, le_div_iff₀ hρ0, one_mul]
        exact hρ1.le
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      calc (1 + (1 / ρ - 1) * (δ / (1 + δ))) ^ (k + 1) * ∑ c with d c = 0, e c
          = (1 + (1 / ρ - 1) * (δ / (1 + δ))) *
              ((1 + (1 / ρ - 1) * (δ / (1 + δ))) ^ k * ∑ c with d c = 0, e c) := by
            rw [pow_succ]
            ring
        _ ≤ (1 + (1 / ρ - 1) * (δ / (1 + δ))) * ∑ c, ρ ^ (d c - k) * e c :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = ∑ c, ρ ^ (d c - k) * e c +
              (1 / ρ - 1) * (δ / (1 + δ) * ∑ c, ρ ^ (d c - k) * e c) := by ring
        _ ≤ _ := by linarith
  exact absurd (hgrow k₀ le_rfl) (not_le.mpr hbig)

/-- **(3) `exists_collar_depth`.** ONE DEPTH FOR EVERY CORE. The number of the cells within the
    distance `k` of the core is at most `n (2 k + 1) ^ 4` times the number `p` of the cells of
    the core, and every energy is at most `M`. For every growth factor `1 + g > 1` and every
    `e₀ > 0` there is a depth `k₀`, free of the core, of the number of the cells and of the
    energies, with `∑ ρ ^ (d - k₀)₊ e < (1 + g) ^ k₀ (e₀ p)`. -/
theorem exists_collar_depth {ρ g M e₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hg : 0 < g)
    (hM : 0 ≤ M) (he₀ : 0 < e₀) (n : ℕ) :
    ∃ k₀ : ℕ, ∀ {α : Type*} [Fintype α] (d : α → ℕ) (e : α → ℝ) (p : ℕ), 0 < p →
      (∀ c, 0 ≤ e c) → (∀ c, e c ≤ M) →
      (∀ k : ℕ, (Finset.univ.filter fun c ↦ d c ≤ k).card ≤ n * (2 * k + 1) ^ 4 * p) →
      ∑ c, ρ ^ (d c - k₀) * e c < (1 + g) ^ k₀ * (e₀ * p) := by
  have hS := summable_shell_weight 4 hρ0.le hρ1
  have hS0 : 0 ≤ shellConst 4 ρ := shellConst_nonneg 4 hρ0.le
  -- an exponential beats a power
  have hT : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 4 / (1 + g) ^ (k + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by linarith : 1 < 1 + g)).comp
      (tendsto_add_atTop_nat 1)
    refine h1.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = M * (n * 16 * shellConst 4 ρ) * (1 + g) + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  obtain ⟨k₀, hk₀⟩ := (hT.eventually (gt_mem_nhds (div_pos he₀ hA0))).exists
  refine ⟨k₀, fun {α} _ d e p hp he heM hcard ↦ ?_⟩
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hg1 : 0 < 1 + g := by linarith
  -- the number of the cells with the weights
  have hnum : ∑ c : α, ρ ^ (d c - k₀) ≤
      n * 16 * shellConst 4 ρ * ((k₀ : ℝ) + 1) ^ 4 * p := by
    obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ c, d c - k₀ < L :=
      ⟨(Finset.univ.sup fun c ↦ d c - k₀) + 1, fun c ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := fun c ↦ d c - k₀) (Finset.mem_univ c))⟩
    have h1 : ∑ c : α, ρ ^ (d c - k₀) =
        ∑ l ∈ Finset.range L, ∑ c with d c - k₀ = l, ρ ^ (d c - k₀) :=
      (Finset.sum_fiberwise_of_maps_to (fun c _ ↦ Finset.mem_range.mpr (hL c)) _).symm
    rw [h1]
    have h2 : ∀ l ∈ Finset.range L, ∑ c with d c - k₀ = l, ρ ^ (d c - k₀) ≤
        n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * (((l : ℝ) + 1) ^ 4 * ρ ^ l) := by
      intro l _
      have h3 : ∑ c with d c - k₀ = l, ρ ^ (d c - k₀) =
          ((Finset.univ.filter fun c ↦ d c - k₀ = l).card : ℝ) * ρ ^ l := by
        rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [h3]
      have h4 : (Finset.univ.filter fun c ↦ d c - k₀ = l).card ≤
          n * (2 * (k₀ + l) + 1) ^ 4 * p := by
        refine (Finset.card_le_card fun c hc ↦ ?_).trans (hcard (k₀ + l))
        have h5 := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
      have h6 : ((Finset.univ.filter fun c ↦ d c - k₀ = l).card : ℝ) ≤
          n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * ((l : ℝ) + 1) ^ 4 := by
        refine (Nat.cast_le.mpr h4).trans ?_
        push_cast
        have h7 : (2 * ((k₀ : ℝ) + l) + 1) ^ 4 ≤ (2 * (((k₀ : ℝ) + 1) * ((l : ℝ) + 1))) ^ 4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          have hkl : (0 : ℝ) ≤ (k₀ : ℝ) * l := by positivity
          nlinarith
        calc (n : ℝ) * (2 * ((k₀ : ℝ) + l) + 1) ^ 4 * p
            ≤ n * (2 * (((k₀ : ℝ) + 1) * ((l : ℝ) + 1))) ^ 4 * p := by gcongr
          _ = n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * ((l : ℝ) + 1) ^ 4 := by ring
      calc ((Finset.univ.filter fun c ↦ d c - k₀ = l).card : ℝ) * ρ ^ l
          ≤ n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * ((l : ℝ) + 1) ^ 4 * ρ ^ l :=
            mul_le_mul_of_nonneg_right h6 (pow_nonneg hρ0.le _)
        _ = n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * (((l : ℝ) + 1) ^ 4 * ρ ^ l) := by ring
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have h8 : ∑ l ∈ Finset.range L, ((l : ℝ) + 1) ^ 4 * ρ ^ l ≤ shellConst 4 ρ :=
      hS.sum_le_tsum _ fun l _ ↦ mul_nonneg (by positivity) (pow_nonneg hρ0.le _)
    calc n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * ∑ l ∈ Finset.range L, ((l : ℝ) + 1) ^ 4 * ρ ^ l
        ≤ n * 16 * ((k₀ : ℝ) + 1) ^ 4 * p * shellConst 4 ρ :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = n * 16 * shellConst 4 ρ * ((k₀ : ℝ) + 1) ^ 4 * p := by ring
  have hsum : ∑ c, ρ ^ (d c - k₀) * e c ≤
      M * (n * 16 * shellConst 4 ρ) * ((k₀ : ℝ) + 1) ^ 4 * p := by
    calc ∑ c, ρ ^ (d c - k₀) * e c ≤ ∑ c, ρ ^ (d c - k₀) * M :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (heM c) (pow_nonneg hρ0.le _)
      _ = M * ∑ c, ρ ^ (d c - k₀) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ M * (n * 16 * shellConst 4 ρ * ((k₀ : ℝ) + 1) ^ 4 * p) :=
          mul_le_mul_of_nonneg_left hnum hM
      _ = _ := by ring
  refine hsum.trans_lt ?_
  -- the choice of the depth
  have h9 : ((k₀ : ℝ) + 1) ^ 4 * A < e₀ * (1 + g) ^ (k₀ + 1) := by
    have h10 := (div_lt_div_iff₀ (pow_pos hg1 (k₀ + 1)) hA0).mp hk₀
    exact h10
  have h11 : M * (n * 16 * shellConst 4 ρ) * (1 + g) * ((k₀ : ℝ) + 1) ^ 4 <
      e₀ * (1 + g) ^ (k₀ + 1) := by
    refine lt_of_le_of_lt ?_ h9
    rw [hA, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h12 : (1 + g) * (M * (n * 16 * shellConst 4 ρ) * ((k₀ : ℝ) + 1) ^ 4) <
      (1 + g) * ((1 + g) ^ k₀ * e₀) := by
    calc (1 + g) * (M * (n * 16 * shellConst 4 ρ) * ((k₀ : ℝ) + 1) ^ 4)
        = M * (n * 16 * shellConst 4 ρ) * (1 + g) * ((k₀ : ℝ) + 1) ^ 4 := by ring
      _ < e₀ * (1 + g) ^ (k₀ + 1) := h11
      _ = (1 + g) * ((1 + g) ^ k₀ * e₀) := by
          rw [pow_succ]
          ring
  have h13 := lt_of_mul_lt_mul_left h12 hg1.le
  calc M * (n * 16 * shellConst 4 ρ) * ((k₀ : ℝ) + 1) ^ 4 * p
      < (1 + g) ^ k₀ * e₀ * p := mul_lt_mul_of_pos_right h13 hp'
    _ = (1 + g) ^ k₀ * (e₀ * p) := by ring

end Collar

/-! ## Section 3. A block step: the mean over a set of links at every outside -/

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [T2Space G] [SecondCountableTopology G] in
/-- At the coupling zero the integral of a step over a set of links holds the kernel alone. -/
theorem stepSetIntegral_zero_eq (s : G → ℝ) (a : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S h Vc U =
      ∫ u : Subtype S → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        h (patchLinks S u U) ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
  have h0 : ∀ U' : Link4D Nf → G, wilsonBoltzmann4D s 0 U' = 1 := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [zero_mul, Real.exp_zero]
  unfold stepSetIntegral
  simp only [h0, mul_one]

/-- The integral of a continuous positive weight over the links of a set is positive. -/
private lemma stepSetIntegral_pos {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U := by
  have h := stepSetCondExpect_zero_weight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos S Vc U
  rw [stepSetCondExpect_eq_div] at h
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a 0 S Vc U
  have e1 : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U /
          stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U *
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U :=
    (div_mul_cancel₀ _ hZ.ne').symm
  rw [e1]
  exact mul_pos h hZ

omit [T2Space G] in
/-- **(4) `stepSetIntegral_le_of_cleaning`.** A STEP AT ANY FINE WEIGHT, AT EVERY OUTSIDE, FOR
    TWO COARSE FIELDS. The links off `S` carry the values of `U`, whatever they are. If every
    configuration on which `f` is positive has a region `R j ⊆ S` such that its density at the
    coarse field `V₁` is at most `q j` times the density at `V₂` of every configuration that
    agrees with it off `R j` and lies in the sets `N` on `R j`, then the integral of `f` at `V₁`
    is at most `∑ j, q j / m ^ #(R j)` times the integral of the weight at `V₂`. -/
theorem stepSetIntegral_le_of_cleaning {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] {f : (Link4D Nf → G) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ U', 0 ≤ f U') (hf1 : ∀ U', f U' ≤ 1)
    {J : Type*} (𝒬 : Finset J) (R : J → Finset (Link4D Nf)) (q : J → ℝ)
    (hq : ∀ j ∈ 𝒬, 0 ≤ q j) (hRS : ∀ j ∈ 𝒬, ∀ e ∈ R j, S e)
    {N : Link4D Nf → Set G} (hN : ∀ e, MeasurableSet (N e)) {m : ℝ} (hm : 0 < m)
    (hNm : ∀ e, m ≤ (probHaar G).real (N e)) (V₁ V₂ : Link4D Nc → G) (U : Link4D Nf → G)
    (hclean : ∀ U' : Link4D Nf → G, (∀ e, ¬ S e → U' e = U e) → 0 < f U' →
      ∃ j ∈ 𝒬, ∀ Y : Link4D Nf → G, (∀ e, e ∉ R j → Y e = U' e) → (∀ e ∈ R j, Y e ∈ N e) →
        stapledBlockKer G s a U' V₁ * W U' ≤ q j * (stapledBlockKer G s a Y V₂ * W Y)) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') V₁ U ≤
      (∑ j ∈ 𝒬, q j / m ^ (R j).card) *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V₂ U := by
  classical
  have hpc : Continuous fun u : Subtype S → G ↦ patchLinks S u U :=
    (continuous_patchLinks_pair G S).comp (continuous_const.prodMk continuous_id)
  have hk : ∀ V : Link4D Nc → G, Continuous fun u : Subtype S → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V * W (patchLinks S u U) :=
    fun V ↦ ((continuous_stapledBlockKer_left G hs a V).comp hpc).mul (hW.comp hpc)
  have hkpos : ∀ (V : Link4D Nc → G) (U' : Link4D Nf → G), 0 < stapledBlockKer G s a U' V * W U' :=
    fun V U' ↦ mul_pos (stapledBlockKer_pos G hs a U' V) (hWpos U')
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hk V₁).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hk V₂).continuousOn
  have hφm : Measurable fun u : Subtype S → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V₁ *
        (W (patchLinks S u U) * f (patchLinks S u U)) :=
    ((continuous_stapledBlockKer_left G hs a V₁).comp hpc).measurable.mul
      ((hW.comp hpc).measurable.mul (hfm.comp hpc.measurable))
  have hφi : Integrable (fun u : Subtype S → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V₁ *
        (W (patchLinks S u U) * f (patchLinks S u U)))
      (Measure.pi fun _ : Subtype S ↦ probHaar G) := by
    refine Integrable.of_bound hφm.aestronglyMeasurable B₁ (Filter.Eventually.of_forall fun u ↦ ?_)
    have h1 := hB₁ u (Set.mem_univ u)
    rw [Real.norm_eq_abs, abs_of_pos (hkpos V₁ _)] at h1
    rw [← mul_assoc, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkpos V₁ _).le (hf0 _))]
    exact (mul_le_of_le_one_right (hkpos V₁ _).le (hf1 _)).trans h1
  have hw := integral_le_of_cleaning 𝒬 (fun j ↦ (R j).subtype S) q hq (probHaar G)
    (N := fun i : Subtype S ↦ N i.1) (fun i ↦ hN i.1) hm (fun i ↦ hNm i.1) hφi
    (hk V₂).measurable (fun u ↦ (hkpos V₂ _).le)
    (fun u ↦ (Real.le_norm_self _).trans (hB₂ u (Set.mem_univ u))) ?_
  · rw [stepSetIntegral_zero_eq, stepSetIntegral_zero_eq]
    refine hw.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.card_subtype, Finset.filter_true_of_mem (hRS j hj)]
  · intro u hu
    have hfu : 0 < f (patchLinks S u U) := by
      rcases (hf0 (patchLinks S u U)).eq_or_lt with h | h
      · rw [← h, mul_zero, mul_zero] at hu
        exact absurd hu (lt_irrefl _)
      · exact h
    obtain ⟨j, hj, hY⟩ := hclean (patchLinks S u U)
      (fun e he ↦ patchLinks_of_neg S u U he) hfu
    refine ⟨j, hj, fun y hy ↦ ?_⟩
    have h1 := hY (patchLinks S (((R j).subtype S).piecewise y u) U) (fun e he ↦ ?_) fun e he ↦ ?_
    · refine le_trans ?_ h1
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (hkpos V₁ _).le (hf1 _)
    · by_cases hS : S e
      · rw [patchLinks_of_pos S _ U hS, patchLinks_of_pos S _ U hS]
        exact Finset.piecewise_eq_of_notMem _ _ _ fun hc ↦ he (Finset.mem_subtype.mp hc)
      · rw [patchLinks_of_neg S _ U hS, patchLinks_of_neg S _ U hS]
    · have hS := hRS j hj e he
      have hm' : (⟨e, hS⟩ : Subtype S) ∈ (R j).subtype S := Finset.mem_subtype.mpr he
      rw [patchLinks_of_pos S _ U hS, Finset.piecewise_eq_of_mem _ _ _ hm']
      exact hy ⟨e, hS⟩ hm'

/-- **(4) `stepSetCondExpectW_le_of_cleaning`.** THE MEAN OF AN EVENT AT EVERY OUTSIDE: under
    the cleaning inequality at one coarse field the mean over the links of `S` is at most
    `∑ j, q j / m ^ #(R j)`. -/
theorem stepSetCondExpectW_le_of_cleaning {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] {f : (Link4D Nf → G) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ U', 0 ≤ f U') (hf1 : ∀ U', f U' ≤ 1)
    {J : Type*} (𝒬 : Finset J) (R : J → Finset (Link4D Nf)) (q : J → ℝ)
    (hq : ∀ j ∈ 𝒬, 0 ≤ q j) (hRS : ∀ j ∈ 𝒬, ∀ e ∈ R j, S e)
    {N : Link4D Nf → Set G} (hN : ∀ e, MeasurableSet (N e)) {m : ℝ} (hm : 0 < m)
    (hNm : ∀ e, m ≤ (probHaar G).real (N e)) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hclean : ∀ U' : Link4D Nf → G, (∀ e, ¬ S e → U' e = U e) → 0 < f U' →
      ∃ j ∈ 𝒬, ∀ Y : Link4D Nf → G, (∀ e, e ∉ R j → Y e = U' e) → (∀ e ∈ R j, Y e ∈ N e) →
        stapledBlockKer G s a U' Vc * W U' ≤ q j * (stapledBlockKer G s a Y Vc * W Y)) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U ≤
      ∑ j ∈ 𝒬, q j / m ^ (R j).card := by
  rw [stepSetCondExpectW_eq_div G hs a W S f Vc U,
    div_le_iff₀ (stepSetIntegral_pos hs a hW hWpos S Vc U)]
  exact stepSetIntegral_le_of_cleaning hs a hW hWpos S hfm hf0 hf1 𝒬 R q hq hRS hN hm hNm Vc Vc
    U hclean

omit [T2Space G] in
/-- **(5) `stepStapledWeight_le_of_cleaning`.** THE WEIGHT OF THE STEP AT TWO COARSE FIELDS: if
    every fine field has a region on which it is cleaned with the factor `q j`, its density at
    `V₁` against the density of the cleaned field at `V₂`, then the weight of the step at `V₁`
    is at most `∑ j, q j / m ^ #(R j)` times its value at `V₂`. -/
theorem stepStapledWeight_le_of_cleaning {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {J : Type*} (𝒬 : Finset J) (R : J → Finset (Link4D Nf)) (q : J → ℝ)
    (hq : ∀ j ∈ 𝒬, 0 ≤ q j)
    {N : Link4D Nf → Set G} (hN : ∀ e, MeasurableSet (N e)) {m : ℝ} (hm : 0 < m)
    (hNm : ∀ e, m ≤ (probHaar G).real (N e)) (V₁ V₂ : Link4D Nc → G)
    (hclean : ∀ U : Link4D Nf → G, ∃ j ∈ 𝒬, ∀ Y : Link4D Nf → G,
      (∀ e, e ∉ R j → Y e = U e) → (∀ e ∈ R j, Y e ∈ N e) →
        stapledBlockKer G s a U V₁ * W U ≤ q j * (stapledBlockKer G s a Y V₂ * W Y)) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V₁ ≤
      (∑ j ∈ 𝒬, q j / m ^ (R j).card) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V₂ := by
  classical
  have hk : ∀ V : Link4D Nc → G, Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U :=
    fun V ↦ (continuous_stapledBlockKer_left G hs a V).mul hW
  have hkpos : ∀ (V : Link4D Nc → G) (U' : Link4D Nf → G), 0 < stapledBlockKer G s a U' V * W U' :=
    fun V U' ↦ mul_pos (stapledBlockKer_pos G hs a U' V) (hWpos U')
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hk V₁).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hk V₂).continuousOn
  unfold stepStapledWeight linkHaar4D
  refine integral_le_of_cleaning 𝒬 R q hq (probHaar G) hN hm hNm
    (Integrable.of_bound (hk V₁).measurable.aestronglyMeasurable B₁
      (Filter.Eventually.of_forall fun U ↦ hB₁ U (Set.mem_univ U)))
    (hk V₂).measurable (fun U ↦ (hkpos V₂ U).le)
    (fun U ↦ (Real.le_norm_self _).trans (hB₂ U (Set.mem_univ U))) fun U _ ↦ ?_
  obtain ⟨j, hj, hY⟩ := hclean U
  exact ⟨j, hj, fun y hy ↦ hY _ (fun e he ↦ Finset.piecewise_eq_of_notMem _ _ _ he) fun e he ↦ by
    rw [Finset.piecewise_eq_of_mem _ _ _ he]
    exact hy e he⟩

/-- **(6) `stepSetCondExpectW_forall_rough_le`.** HEALING AT EVERY OUTSIDE, FOR EVERY CORE. The
    cells `c` have distances `d c` from a core (the cells at the distance zero), the energies
    `e c ≥ 0` read the fine field, `R k ⊆ S` holds the links of the cells within the distance
    `k`. Suppose that cleaning a rough core on `R k` gains `κ c₁` times the energy inside and
    loses at most `κ K` times the energy outside with the weights `ρ ^ (d c - k)`, up to `b k`,
    and that the energies are small against the growth at the depth `k₀`. Then the mean over the
    links of `S`, at every outside, of the event that all the cells of the core have the energy
    `e₀` is at most `∑ k < k₀, exp (b k - κ (c₁ / 2) e₀ #core) / m ^ #(R k)`: no connected
    pocket, no clean annulus and no condition on the outside is asked. -/
theorem stepSetCondExpectW_forall_rough_le {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {α : Type*} [Fintype α] (d : α → ℕ) (e : α → (Link4D Nf → G) → ℝ)
    (hem : ∀ c, Measurable (e c)) (he0 : ∀ c U', 0 ≤ e c U')
    {e₀ κ c₁ K ρ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 < c₁) (hK : 0 < K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (b : ℕ → ℝ) (k₀ : ℕ) (R : ℕ → Finset (Link4D Nf)) (hRS : ∀ k < k₀, ∀ ℓ ∈ R k, S ℓ)
    {N : Link4D Nf → Set G} (hN : ∀ ℓ, MeasurableSet (N ℓ)) {m : ℝ} (hm : 0 < m)
    (hNm : ∀ ℓ, m ≤ (probHaar G).real (N ℓ)) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hvol : ∀ U' : Link4D Nf → G, (∀ ℓ, ¬ S ℓ → U' ℓ = U ℓ) →
      ∑ c, ρ ^ (d c - k₀) * e c U' <
        (1 + (1 / ρ - 1) * (c₁ / (2 * K) / (1 + c₁ / (2 * K)))) ^ k₀ *
          (e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ)))
    (hclean : ∀ U' : Link4D Nf → G, (∀ ℓ, ¬ S ℓ → U' ℓ = U ℓ) → (∀ c, d c = 0 → e₀ ≤ e c U') →
      ∀ k < k₀, ∀ Y : Link4D Nf → G, (∀ ℓ, ℓ ∉ R k → Y ℓ = U' ℓ) → (∀ ℓ ∈ R k, Y ℓ ∈ N ℓ) →
        stapledBlockKer G s a U' Vc * W U' ≤
          Real.exp (b k - κ * (c₁ * ∑ c with d c ≤ k, e c U' -
              K * ∑ c with k < d c, ρ ^ (d c - k) * e c U')) *
            (stapledBlockKer G s a Y Vc * W Y)) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
        ({U' : Link4D Nf → G | ∀ c, d c = 0 → e₀ ≤ e c U'}.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      ∑ k ∈ Finset.range k₀, Real.exp (b k - κ * (c₁ / 2 *
        (e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ)))) / m ^ (R k).card := by
  have hTm : MeasurableSet {U' : Link4D Nf → G | ∀ c, d c = 0 → e₀ ≤ e c U'} := by
    have h1 : {U' : Link4D Nf → G | ∀ c, d c = 0 → e₀ ≤ e c U'} =
        ⋂ c, ⋂ _ : d c = 0, {U' : Link4D Nf → G | e₀ ≤ e c U'} := by
      ext U'
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    exact MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (hem c)
  refine stepSetCondExpectW_le_of_cleaning hs a hW hWpos S (measurable_const.indicator hTm)
    (fun U' ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U')
    (fun U' ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) U')
    (Finset.range k₀) R _ (fun k _ ↦ (Real.exp_pos _).le)
    (fun k hk ↦ hRS k (Finset.mem_range.mp hk)) hN hm hNm Vc U ?_
  intro U' hU' hf
  have hT : ∀ c, d c = 0 → e₀ ≤ e c U' := by
    by_contra hcon
    have h2 : U' ∉ {U' : Link4D Nf → G | ∀ c, d c = 0 → e₀ ≤ e c U'} := hcon
    rw [Set.indicator_of_notMem h2] at hf
    exact absurd hf (lt_irrefl _)
  have hδ : 0 < c₁ / (2 * K) := by positivity
  have hcore : e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ) ≤
      ∑ c with d c = 0, e c U' := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun c hc ↦ hT c (Finset.mem_filter.mp hc).2
  have hg : 0 ≤ 1 + (1 / ρ - 1) * (c₁ / (2 * K) / (1 + c₁ / (2 * K))) := by
    have h5 : 0 ≤ 1 / ρ - 1 := by
      rw [sub_nonneg, le_div_iff₀ hρ0, one_mul]
      exact hρ1.le
    have h6 : 0 ≤ (1 / ρ - 1) * (c₁ / (2 * K) / (1 + c₁ / (2 * K))) :=
      mul_nonneg h5 (by positivity)
    linarith
  obtain ⟨k, hk, hout⟩ := exists_collar d (fun c ↦ he0 c U') hρ0 hρ1 hδ (k₀ := k₀)
    ((hvol U' hU').trans_le (mul_le_mul_of_nonneg_left hcore (pow_nonneg hg _)))
  refine ⟨k, Finset.mem_range.mpr hk, fun Y hY hYN ↦
    (hclean U' hU' hT k hk Y hY hYN).trans (mul_le_mul_of_nonneg_right ?_
      (mul_pos (stapledBlockKer_pos G hs a Y Vc) (hWpos Y)).le)⟩
  have hin : ∑ c with d c = 0, e c U' ≤ ∑ c with d c ≤ k, e c U' :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun c hc ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ c, by rw [(Finset.mem_filter.mp hc).2]; exact Nat.zero_le k⟩)
      fun c _ _ ↦ he0 c U'
  have h7 : K * ∑ c with k < d c, ρ ^ (d c - k) * e c U' ≤
      c₁ / 2 * ∑ c with d c ≤ k, e c U' := by
    refine (mul_le_mul_of_nonneg_left hout hK.le).trans (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    field_simp
  have h8 : c₁ / 2 * (e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ)) ≤
      c₁ / 2 * ∑ c with d c ≤ k, e c U' :=
    mul_le_mul_of_nonneg_left (hcore.trans hin) (by positivity)
  have h9 : c₁ / 2 * (e₀ * ((Finset.univ.filter fun c ↦ d c = 0).card : ℝ)) ≤
      c₁ * ∑ c with d c ≤ k, e c U' - K * ∑ c with k < d c, ρ ^ (d c - k) * e c U' := by
    have h10 : c₁ * ∑ c with d c ≤ k, e c U' =
        c₁ / 2 * ∑ c with d c ≤ k, e c U' + c₁ / 2 * ∑ c with d c ≤ k, e c U' := by ring
    linarith
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h9 hκ])

end Step

end

end Aperanton.CleaningOnABallTheFieldChooses4D
