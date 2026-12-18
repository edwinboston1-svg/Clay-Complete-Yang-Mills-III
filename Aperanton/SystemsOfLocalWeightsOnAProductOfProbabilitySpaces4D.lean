/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# Local weights on a product of probability spaces: the totals of the sets of coordinates

Namespace `Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D`.

`ι` is a finite type of coordinates, each with values in `E` and the probability measure `ν`;
`P` is a finite type of plaquettes; the plaquette `p` has the nonempty set `supp p` of
coordinates and the weight `w p`, a positive bounded measurable function of the coordinates of
`supp p`. The total of a set `T` of coordinates is the integral, against the product measure, of
the product of the weights of the plaquettes inside `T`.

## The statements
* `extend`, `measurable_extend`, `integral_mul_of_disjoint`: for the product measure, the
  integral of a product of a function of the coordinates of `S` and a function of the
  coordinates of `T`, `S` and `T` disjoint, is the product of the integrals.
* `LocalWeights`, `weightIn`, `setZ`.
* `LocalWeights.weightIn_pos`, `measurable_weightIn`, `integrable_weightIn`,
  `weightIn_dep`.
* `LocalWeights.setZ_empty` (the value `1`), `LocalWeights.setZ_pos`,
  `setZ_univ` (the integral of the product of all the weights).
* `LocalWeights.setZ_union_of_unrelated`: the total of the union of two disjoint sets such that
  no plaquette holds a coordinate of each is the product of their totals.
-/

set_option autoImplicit false

namespace Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-! ## Section 1. Functions of disjoint sets of coordinates -/

section Independence

variable {ι : Type*} {E : Type*}

/-- A vector on the coordinates of `S`, continued by a fixed value. -/
def extend [DecidableEq ι] (S : Finset ι) (e₀ : E) (a : S → E) : ι → E := fun i ↦
  if h : i ∈ S then a ⟨i, h⟩ else e₀

theorem extend_apply_of_mem [DecidableEq ι] (S : Finset ι) (e₀ : E) (a : S → E) {i : ι}
    (h : i ∈ S) : extend S e₀ a i = a ⟨i, h⟩ := by
  unfold extend
  simp only [h, ↓reduceDIte]

theorem extend_apply_of_notMem [DecidableEq ι] (S : Finset ι) (e₀ : E) (a : S → E) {i : ι}
    (h : i ∉ S) : extend S e₀ a i = e₀ := by
  unfold extend
  simp only [h, ↓reduceDIte]

theorem measurable_extend [DecidableEq ι] [MeasurableSpace E] (S : Finset ι) (e₀ : E) :
    Measurable (extend S e₀ : (S → E) → ι → E) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i ∈ S
  · have e : (fun a : S → E ↦ extend S e₀ a i) = fun a ↦ a ⟨i, h⟩ :=
      funext fun a ↦ extend_apply_of_mem S e₀ a h
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun a : S → E ↦ extend S e₀ a i) = fun _ ↦ e₀ :=
      funext fun a ↦ extend_apply_of_notMem S e₀ a h
    rw [e]
    exact measurable_const

/-- **THE INTEGRAL OF A PRODUCT OF FUNCTIONS OF DISJOINT SETS OF COORDINATES.** For the product
    of one probability measure over the coordinates, a measurable function of the coordinates
    of `S` and a measurable function of the coordinates of `T`, `S` and `T` disjoint. -/
theorem integral_mul_of_disjoint [Fintype ι] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {S T : Finset ι} (hST : Disjoint S T)
    {F₁ F₂ : (ι → E) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (h₁ : ∀ U U', (∀ i ∈ S, U i = U' i) → F₁ U = F₁ U')
    (h₂ : ∀ U U', (∀ i ∈ T, U i = U' i) → F₂ U = F₂ U') :
    ∫ U, F₁ U * F₂ U ∂(Measure.pi fun _ : ι ↦ ν) =
      (∫ U, F₁ U ∂(Measure.pi fun _ : ι ↦ ν)) * ∫ U, F₂ U ∂(Measure.pi fun _ : ι ↦ ν) := by
  classical
  obtain ⟨e₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hX : iIndepFun (fun (i : ι) (U : ι → E) ↦ U i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (X := fun (_ : ι) (e : E) ↦ e) (μ := fun _ : ι ↦ ν) fun _ ↦ aemeasurable_id
  have hind := hX.indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  have e₁ : ∀ U : ι → E, F₁ U = F₁ (extend S e₀ fun i : S ↦ U i) := fun U ↦
    h₁ _ _ fun i hi ↦ (extend_apply_of_mem S e₀ (fun j : S ↦ U j) hi).symm
  have e₂ : ∀ U : ι → E, F₂ U = F₂ (extend T e₀ fun i : T ↦ U i) := fun U ↦
    h₂ _ _ fun i hi ↦ (extend_apply_of_mem T e₀ (fun j : T ↦ U j) hi).symm
  have key := hind.integral_fun_comp_mul_comp (f := fun a ↦ F₁ (extend S e₀ a))
    (g := fun b ↦ F₂ (extend T e₀ b))
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).aemeasurable
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).aemeasurable
    (hF₁.comp (measurable_extend S e₀)).aestronglyMeasurable
    (hF₂.comp (measurable_extend T e₀)).aestronglyMeasurable
  calc ∫ U, F₁ U * F₂ U ∂(Measure.pi fun _ : ι ↦ ν)
      = ∫ U, F₁ (extend S e₀ fun i : S ↦ U i) * F₂ (extend T e₀ fun i : T ↦ U i)
          ∂(Measure.pi fun _ : ι ↦ ν) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
          change F₁ U * F₂ U = _
          rw [e₁ U, e₂ U])
    _ = (∫ U, F₁ (extend S e₀ fun i : S ↦ U i) ∂(Measure.pi fun _ : ι ↦ ν)) *
          ∫ U, F₂ (extend T e₀ fun i : T ↦ U i) ∂(Measure.pi fun _ : ι ↦ ν) := key
    _ = (∫ U, F₁ U ∂(Measure.pi fun _ : ι ↦ ν)) * ∫ U, F₂ U ∂(Measure.pi fun _ : ι ↦ ν) :=
        congrArg₂ (· * ·)
          (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (e₁ U).symm))
          (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (e₂ U).symm))

end Independence

/-! ## Section 2. The local weights and the totals of the sets of coordinates -/

section Weights

variable {ι : Type*} [DecidableEq ι] {E : Type*} {P : Type*} [Fintype P]

/-- **Local weights.** Every plaquette `p` has a nonempty set `supp p` of coordinates and a
    weight `w p` that is measurable, a function of the coordinates of `supp p`, positive and
    bounded. -/
structure LocalWeights [MeasurableSpace E] (supp : P → Finset ι) (w : P → (ι → E) → ℝ) :
    Prop where
  nonempty : ∀ p, (supp p).Nonempty
  meas : ∀ p, Measurable (w p)
  dep : ∀ p U U', (∀ i ∈ supp p, U i = U' i) → w p U = w p U'
  pos : ∀ p U, 0 < w p U
  bdd : ∀ p, ∃ B : ℝ, ∀ U, w p U ≤ B

/-- The product of the weights of the plaquettes inside `T`. -/
def weightIn (supp : P → Finset ι) (w : P → (ι → E) → ℝ) (T : Finset ι) (U : ι → E) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p ↦ supp p ⊆ T), w p U

/-- The total of the set `T` of coordinates: the integral of the product of the weights of the
    plaquettes inside `T` against the product measure. -/
def setZ [Fintype ι] [MeasurableSpace E] (ν : Measure E) (supp : P → Finset ι)
    (w : P → (ι → E) → ℝ) (T : Finset ι) : ℝ :=
  ∫ U, weightIn supp w T U ∂(Measure.pi fun _ : ι ↦ ν)

theorem LocalWeights.weightIn_pos [MeasurableSpace E] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (T : Finset ι) (U : ι → E) :
    0 < weightIn supp w T U :=
  Finset.prod_pos fun p _ ↦ h.pos p U

theorem LocalWeights.measurable_weightIn [MeasurableSpace E] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (T : Finset ι) :
    Measurable (weightIn supp w T) :=
  Finset.measurable_prod _ fun p _ ↦ h.meas p

/-- The product of the weights of the plaquettes inside `T` is a function of the coordinates of
    `T`. -/
theorem LocalWeights.weightIn_dep [MeasurableSpace E] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (T : Finset ι) (U U' : ι → E)
    (hU : ∀ i ∈ T, U i = U' i) : weightIn supp w T U = weightIn supp w T U' := by
  unfold weightIn
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact h.dep p U U' fun i hi ↦ hU i (hp.2 hi)

theorem LocalWeights.integrable_weightIn [Fintype ι] [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) (T : Finset ι) :
    Integrable (weightIn supp w T) (Measure.pi fun _ : ι ↦ ν) := by
  choose B hB using h.bdd
  refine Integrable.mono' (integrable_const
    (∏ p ∈ Finset.univ.filter (fun p ↦ supp p ⊆ T), B p))
    (h.measurable_weightIn T).aestronglyMeasurable (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (h.weightIn_pos T U)]
  exact Finset.prod_le_prod₀ (fun p _ ↦ (h.pos p U).le) fun p _ ↦ hB p U

/-- **The total of the empty set is `1`.** -/
theorem LocalWeights.setZ_empty [Fintype ι] [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) : setZ ν supp w ∅ = 1 := by
  have h1 : (fun U : ι → E ↦ weightIn supp w ∅ U) = fun _ ↦ (1 : ℝ) := by
    funext U
    unfold weightIn
    have h2 : Finset.univ.filter (fun p ↦ supp p ⊆ (∅ : Finset ι)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      obtain ⟨x, hx⟩ := h.nonempty p
      exact Finset.notMem_empty x (hp hx)
    rw [h2, Finset.prod_empty]
  unfold setZ
  rw [h1, integral_const, smul_eq_mul, mul_one]
  exact probReal_univ

/-- **The total of every set is positive.** -/
theorem LocalWeights.setZ_pos [Fintype ι] [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) (T : Finset ι) : 0 < setZ ν supp w T := by
  unfold setZ
  rw [integral_pos_iff_support_of_nonneg (fun U ↦ (h.weightIn_pos T U).le)
    (h.integrable_weightIn ν T)]
  have hs : Function.support (weightIn supp w T) = Set.univ :=
    Set.eq_univ_of_forall fun U ↦ (h.weightIn_pos T U).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

/-- The total of all the coordinates is the integral of the product of all the weights. -/
theorem setZ_univ [Fintype ι] [MeasurableSpace E] (ν : Measure E) (supp : P → Finset ι)
    (w : P → (ι → E) → ℝ) :
    setZ ν supp w Finset.univ = ∫ U, ∏ p, w p U ∂(Measure.pi fun _ : ι ↦ ν) := by
  unfold setZ weightIn
  have h2 : Finset.univ.filter (fun p ↦ supp p ⊆ (Finset.univ : Finset ι)) = Finset.univ :=
    Finset.filter_true_of_mem fun p _ ↦ Finset.subset_univ _
  rw [h2]

/-- **THE TOTAL OF TWO DISJOINT SETS WITH NO PLAQUETTE ACROSS THEM IS THE PRODUCT OF THEIR
    TOTALS.** -/
theorem LocalWeights.setZ_union_of_unrelated [Fintype ι] [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) {T₁ T₂ : Finset ι} (hdisj : Disjoint T₁ T₂)
    (hunr : ∀ a ∈ T₁, ∀ b ∈ T₂, ¬ ∃ p, a ∈ supp p ∧ b ∈ supp p) :
    setZ ν supp w (T₁ ∪ T₂) = setZ ν supp w T₁ * setZ ν supp w T₂ := by
  classical
  have hsplit : Finset.univ.filter (fun p ↦ supp p ⊆ T₁ ∪ T₂) =
      Finset.univ.filter (fun p ↦ supp p ⊆ T₁) ∪ Finset.univ.filter (fun p ↦ supp p ⊆ T₂) := by
    ext p
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, hp⟩
      by_contra hno
      have hn1 : ¬ supp p ⊆ T₁ := fun k ↦ hno (Or.inl ⟨Finset.mem_univ p, k⟩)
      have hn2 : ¬ supp p ⊆ T₂ := fun k ↦ hno (Or.inr ⟨Finset.mem_univ p, k⟩)
      obtain ⟨a, ha, ha1⟩ := Finset.not_subset.mp hn1
      obtain ⟨b, hb, hb2⟩ := Finset.not_subset.mp hn2
      have ha2 : a ∈ T₂ := by
        rcases Finset.mem_union.mp (hp ha) with k | k
        · exact absurd k ha1
        · exact k
      have hb1 : b ∈ T₁ := by
        rcases Finset.mem_union.mp (hp hb) with k | k
        · exact k
        · exact absurd k hb2
      exact hunr b hb1 a ha2 ⟨p, hb, ha⟩
    · rintro (⟨-, hp⟩ | ⟨-, hp⟩)
      · exact ⟨Finset.mem_univ p, hp.trans Finset.subset_union_left⟩
      · exact ⟨Finset.mem_univ p, hp.trans Finset.subset_union_right⟩
  have hdis : Disjoint (Finset.univ.filter (fun p ↦ supp p ⊆ T₁))
      (Finset.univ.filter (fun p ↦ supp p ⊆ T₂)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    obtain ⟨x, hx⟩ := h.nonempty p
    exact Finset.disjoint_left.mp hdisj (hp1.2 hx) (hp2.2 hx)
  have hmul : ∀ U : ι → E, weightIn supp w (T₁ ∪ T₂) U =
      weightIn supp w T₁ U * weightIn supp w T₂ U := by
    intro U
    unfold weightIn
    rw [hsplit, Finset.prod_union hdis]
  unfold setZ
  rw [show (fun U : ι → E ↦ weightIn supp w (T₁ ∪ T₂) U) =
    fun U ↦ weightIn supp w T₁ U * weightIn supp w T₂ U from funext hmul]
  exact integral_mul_of_disjoint ν hdisj (h.measurable_weightIn T₁) (h.measurable_weightIn T₂)
    (h.weightIn_dep T₁) (h.weightIn_dep T₂)

end Weights

end

end Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
