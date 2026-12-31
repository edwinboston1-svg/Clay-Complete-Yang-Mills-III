/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# Two laws on many cells are revealed together, cell by cell

Namespace `Aperanton.TwoLawsRevealedTogetherCellByCell4D`.

## What it binds

Finitely many cells `i`, each with a space `X i` and a probability measure `μ i`. A `Weight` is a
measurable bounded function `w ≥ 0` of all cells; its law has the density `w`. Every cell `j` has a
set `cl j` of CLEAN fields. `mass μ cl v R Y x` is the integral of `v` over the fields that agree
with `x` on the cells `R` and are clean at the cells `Y`. `Known` is what is known of two fields
`x, x'` after some draws: the seen cells, the cells noted as clean in both, and the list of the
cells at which a draw failed. `given` is a conditional mean, given what is known.

## What it proves

1. ONE DRAW (`step`). At a cell `c` with a ball `B` the two densities of the value at `c` together
   with a clean ball have a common part (`common`). With this part both fields get the SAME value
   at `c` and the ball is noted as clean; with the rest the whole ball is drawn in both fields,
   independently. Each of the two laws keeps its own conditional means (`step_first`,
   `step_second`), whatever the other field is.
2. A SUPERSOLUTION IN THE PLACE OF A COUPLING (`given_le_add`). Let `U` be a function of what is
   known that a draw does not raise. If the conditional mean of `f` in the first law is at most
   that in the second one plus `U` wherever the draws stop, then it is so at the start. No measure
   on pairs of fields is built; the proof is an induction on the number of the cells not seen.
3. CERTIFICATES (`cert`, `step_cert_le`). For a set `S` of cells the number `cert` is the smallest
   of three: a product of the numbers `p` over the cells of `S` that fail with clean balls, and the
   conditional chances, in each law by itself, that the balls of `F` and of `F'` are not clean. A
   draw does not raise it. At the start it is at most `θ ^ |S|` if `p` and `q` are at most `θ ^ 3`
   (`cert_start_le`), and it is at least one where all cells of `S` have failed (`one_le_cert`).
4. THE EXCHANGE FROM A PLAN (`mean_le_of_plan`). A plan says which cell is drawn next, and that the
   common part of the densities there misses at most `p`. If the draws stop only where the two
   conditional means of `f` agree or where all cells of a set of a family `Fam` have failed, then
   `mean of f in the first law ≤ mean of f in the second law + ∑ S ∈ Fam, (4 θ) ^ |S|`.
   The number of cells and the number of draws are not in the bound.

## The use

Two coarse fields that agree on a layer give two laws of the finer fields. The draws go from the
places where the coarse fields differ towards the place of `f` and leave a surface behind them on
which the two finer fields are equal; what is beyond it has the same law in both. The family `Fam`
holds the chains of failed cells that would have to cross the layer.

## The proof

A place that is not clean is paid by the law of the whole field at the start, not by a bound given
all that is known: the chance that the balls of `F` are not clean is a conditional mean of one law,
and a draw does not change it. So nothing is asked of the law given values that may be rough.
Of three sets that cover `S` one has a third of its cells; this is the exponent `3`.

## The row

Root 2912 pays for a rough place by its chance at every value of the held links. Here the rough
places are paid by a bound for the whole field, and two laws are compared that differ far away.

## The constants at the values the hypotheses force

For `θ ≥ 1/4` a set in `Fam` gives no bound below one. For small `θ` the sum over the chains of
`n` cells with at most `N` choices for each step is a multiple of `(4 N θ) ^ n`.

## The controls

`Fam` empty: the draws never fail up to their stop, and the two means are in the order that the
conditional means have there. The forged claim leaves out that the balls are rarely rough in the
SECOND law: a second law that lives on fields that are not clean, against a first one that lives on
clean ones, has `p = q = 0` in the other hypotheses, and the bound would be zero.

## The field it works towards

The exchange across a clean layer at every level of a tower of block steps, with a rate that is
free of the number of levels: the statement on which the class of a level is passed from the finer
levels to the coarser one.

## The names it supplies

`updateFinset_off`; `lmarginal_mono_on`; `lmarginal_congr_on`; `lmarginal_mul_const_on`;
`lmarginal_add_on`; `lmarginal_const_prob`; `allClean`; `ReadOff`; `flag`; `mass`; `Weight`;
`mem_allClean_union`; `measurableSet_allClean`; `flag_of_mem`; `flag_of_notMem`; `flag_le_one`;
`measurable_flag`; `flag_congr`; `mass_congr`; `mass_mono`; `mass_ne_top`; `measurable_mass`;
`mass_tower`; `mass_clean`; `mass_flag_mul`; `mass_empty`; `ratio_first`; `ratio_second`;
`inv_mul_absorb`; `inv_mul_mul_le`; `pairOff`; `pairOff_mono_on`; `pairOff_left`; `pairOff_right`;
`pairOff_add`; `pairOff_const_le`; `pairOff_mul_le`; `rate`; `common`; `kept`; `lost`; `Place`;
`step`; `measurable_rate`; `measurable_common`; `measurable_kept`; `measurable_lost`;
`kept_le_one`; `keep_split`; `keep`; `mul_ratio_self`; `lost_add`; `part_le_one`; `lost_total`;
`lost_clean`; `step_mono_on`; `ratio_le_one`; `step_first`; `step_second`; `step_add`;
`step_const_le`; `step_clean_le`; `Known`; `Known.same`; `Known.fail`; `given`; `Live`; `Plan`;
`measurable_given`; `given_le_add`; `slot`; `certN`; `roughOn`; `cert`; `bill`; `measurable_slot`;
`measurableSet_roughOn`; `readOff_roughOn`; `slot_le`; `measurable_cert`; `step_certN_le`;
`step_cert_le`; `step_sum_le`; `step_bill_le`; `given_indicator_eq_one`; `one_le_cert`;
`cert_start_le`; `mean_le_of_plan`.

## The domain of the statements

Every finite set of cells, all measurable spaces and probability measures on them, all measurable
bounded weights, all measurable sets of clean fields.
-/

set_option autoImplicit false

namespace Aperanton.TwoLawsRevealedTogetherCellByCell4D

open MeasureTheory Function
open scoped ENNReal

noncomputable section

/-! ## 1. Integrals over some cells, with the others held -/

section Fibre

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i))

omit [∀ i, MeasurableSpace (X i)] in
theorem updateFinset_off {s : Finset δ} (x : ∀ i, X i) (z : ∀ i : s, X i) {i : δ}
    (hi : i ∉ s) : updateFinset x s z i = x i := by
  simp [updateFinset, hi]

/-- Two functions are compared on the fields that agree with `x` off the integrated cells. -/
theorem lmarginal_mono_on {s : Finset δ} {f g : (∀ i, X i) → ℝ≥0∞} {x : ∀ i, X i}
    (h : ∀ y : ∀ i, X i, (∀ i ∉ s, y i = x i) → f y ≤ g y) :
    (∫⋯∫⁻_s, f ∂μ) x ≤ (∫⋯∫⁻_s, g ∂μ) x :=
  lintegral_mono fun z ↦ h (updateFinset x s z) fun _ hi ↦ updateFinset_off x z hi

theorem lmarginal_congr_on {s : Finset δ} {f g : (∀ i, X i) → ℝ≥0∞} {x : ∀ i, X i}
    (h : ∀ y : ∀ i, X i, (∀ i ∉ s, y i = x i) → f y = g y) :
    (∫⋯∫⁻_s, f ∂μ) x = (∫⋯∫⁻_s, g ∂μ) x :=
  le_antisymm (lmarginal_mono_on μ fun y hy ↦ (h y hy).le)
    (lmarginal_mono_on μ fun y hy ↦ (h y hy).ge)

/-- A factor that is constant on the fibre comes out of the integral. -/
theorem lmarginal_mul_const_on {s : Finset δ} {f g : (∀ i, X i) → ℝ≥0∞} {x : ∀ i, X i}
    {a : ℝ≥0∞} (hf : Measurable f) (h : ∀ y : ∀ i, X i, (∀ i ∉ s, y i = x i) → g y = a) :
    (∫⋯∫⁻_s, (fun y ↦ f y * g y) ∂μ) x = (∫⋯∫⁻_s, f ∂μ) x * a := by
  have h1 : (∫⋯∫⁻_s, (fun y ↦ f y * g y) ∂μ) x =
      ∫⁻ z, f (updateFinset x s z) * a ∂Measure.pi (fun i : s ↦ μ i) :=
    lintegral_congr fun z ↦ by
      change f (updateFinset x s z) * g (updateFinset x s z) = f (updateFinset x s z) * a
      rw [h _ fun _ hi ↦ updateFinset_off x z hi]
  exact h1.trans (lintegral_mul_const a (hf.comp measurable_updateFinset))

theorem lmarginal_add_on {s : Finset δ} {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f)
    (g : (∀ i, X i) → ℝ≥0∞) (x : ∀ i, X i) :
    (∫⋯∫⁻_s, (fun y ↦ f y + g y) ∂μ) x = (∫⋯∫⁻_s, f ∂μ) x + (∫⋯∫⁻_s, g ∂μ) x :=
  lintegral_add_left (hf.comp measurable_updateFinset) _

theorem lmarginal_const_prob [∀ i, IsProbabilityMeasure (μ i)] (s : Finset δ) (a : ℝ≥0∞)
    (x : ∀ i, X i) : (∫⋯∫⁻_s, (fun _ ↦ a) ∂μ) x = a := by
  simp [lmarginal]

end Fibre

/-! ## 2. The mass of the fields with some cells held and some balls clean -/

section Mass

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))

/-- The fields that are clean at every cell of `Y`. -/
def allClean (Y : Finset δ) : Set (∀ i, X i) := {y | ∀ j ∈ Y, y ∈ cl j}

/-- The set `P` is read off the cells `R`. -/
def ReadOff (R : Finset δ) (P : Set (∀ i, X i)) : Prop :=
  ∀ y z : ∀ i, X i, (∀ i ∈ R, y i = z i) → y ∈ P → z ∈ P

/-- One on `S`, zero off `S`. -/
def flag (S : Set (∀ i, X i)) : (∀ i, X i) → ℝ≥0∞ := S.indicator fun _ ↦ 1

/-- The mass, for the weight `v`, of the fields that agree with `x` on the cells `R` and are
clean at the cells `Y`. -/
def mass (v : (∀ i, X i) → ℝ≥0∞) (R Y : Finset δ) : (∀ i, X i) → ℝ≥0∞ :=
  ∫⋯∫⁻_Rᶜ, (allClean cl Y).indicator v ∂μ

/-- A weight is measurable and bounded. -/
structure Weight (w : (∀ i, X i) → ℝ≥0∞) : Prop where
  measurable : Measurable w
  bounded : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ y, w y ≤ C

variable {cl}

omit [Fintype δ] [∀ i, MeasurableSpace (X i)] in
theorem mem_allClean_union {Y B : Finset δ} {y : ∀ i, X i} :
    y ∈ allClean cl (Y ∪ B) ↔ y ∈ allClean cl Y ∧ y ∈ allClean cl B := by
  simp only [allClean, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]

omit [Fintype δ] [DecidableEq δ] in
theorem measurableSet_allClean (hcl : ∀ j, MeasurableSet (cl j)) (Y : Finset δ) :
    MeasurableSet (allClean cl Y) := by
  have h : allClean cl Y = ⋂ j ∈ Y, cl j := by
    ext y
    simp [allClean]
  rw [h]
  exact Finset.measurableSet_biInter Y fun j _ ↦ hcl j

omit [Fintype δ] [DecidableEq δ] [∀ i, MeasurableSpace (X i)] in
theorem flag_of_mem {S : Set (∀ i, X i)} {y : ∀ i, X i} (h : y ∈ S) : flag S y = 1 :=
  Set.indicator_of_mem h _

omit [Fintype δ] [DecidableEq δ] [∀ i, MeasurableSpace (X i)] in
theorem flag_of_notMem {S : Set (∀ i, X i)} {y : ∀ i, X i} (h : y ∉ S) : flag S y = 0 :=
  Set.indicator_of_notMem h _

omit [Fintype δ] [DecidableEq δ] [∀ i, MeasurableSpace (X i)] in
theorem flag_le_one (S : Set (∀ i, X i)) (y : ∀ i, X i) : flag S y ≤ 1 :=
  Set.indicator_le_self S (fun _ ↦ (1 : ℝ≥0∞)) y

omit [Fintype δ] [DecidableEq δ] in
theorem measurable_flag {S : Set (∀ i, X i)} (h : MeasurableSet S) : Measurable (flag S) :=
  measurable_const.indicator h

omit [Fintype δ] [DecidableEq δ] [∀ i, MeasurableSpace (X i)] in
theorem flag_congr {R : Finset δ} {S : Set (∀ i, X i)} (h : ReadOff R S) {y z : ∀ i, X i}
    (hyz : ∀ i ∈ R, y i = z i) : flag S y = flag S z := by
  by_cases hy : y ∈ S
  · rw [flag_of_mem hy, flag_of_mem (h y z hyz hy)]
  · rw [flag_of_notMem hy, flag_of_notMem fun hz ↦ hy (h z y (fun i hi ↦ (hyz i hi).symm) hz)]

theorem mass_congr (v : (∀ i, X i) → ℝ≥0∞) {R : Finset δ} (Y : Finset δ) {x y : ∀ i, X i}
    (h : ∀ i ∈ R, x i = y i) : mass μ cl v R Y x = mass μ cl v R Y y :=
  lmarginal_congr μ _ fun i hi ↦ h i (by simpa using hi)

theorem mass_mono {v w : (∀ i, X i) → ℝ≥0∞} (h : ∀ y, v y ≤ w y) (R Y : Finset δ)
    (x : ∀ i, X i) : mass μ cl v R Y x ≤ mass μ cl w R Y x :=
  lmarginal_mono_on μ fun y _ ↦ by
    by_cases hy : y ∈ allClean cl Y
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      exact h y
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem mass_ne_top {w : (∀ i, X i) → ℝ≥0∞} (hw : Weight w) (R Y : Finset δ)
    (x : ∀ i, X i) : mass μ cl w R Y x ≠ ∞ := by
  obtain ⟨C, hC, h⟩ := hw.bounded
  refine ne_top_of_le_ne_top hC ?_
  have h1 : mass μ cl w R Y x ≤ (∫⋯∫⁻_Rᶜ, (fun _ ↦ C) ∂μ) x :=
    lmarginal_mono_on μ fun y _ ↦ (Set.indicator_le_self _ _ y).trans (h y)
  exact h1.trans_eq (lmarginal_const_prob μ _ C x)

theorem measurable_mass (hcl : ∀ j, MeasurableSet (cl j)) {v : (∀ i, X i) → ℝ≥0∞}
    (hv : Measurable v) (R Y : Finset δ) : Measurable (mass μ cl v R Y) :=
  (hv.indicator (measurableSet_allClean hcl Y)).lmarginal μ

/-- The mass with fewer cells held is the integral of the mass with more cells held. -/
theorem mass_tower (hcl : ∀ j, MeasurableSet (cl j)) {v : (∀ i, X i) → ℝ≥0∞}
    (hv : Measurable v) {R R₂ : Finset δ} (h : R ⊆ R₂) (Y : Finset δ) (x : ∀ i, X i) :
    (∫⋯∫⁻_(R₂ \ R), mass μ cl v R₂ Y ∂μ) x = mass μ cl v R Y x := by
  have hs : Rᶜ = (R₂ \ R) ∪ R₂ᶜ := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hi
      by_cases h2 : i ∈ R₂
      · exact Or.inl ⟨h2, hi⟩
      · exact Or.inr h2
    · rintro (hi | hi)
      · exact hi.2
      · exact fun h3 ↦ hi (h h3)
  have hd : Disjoint (R₂ \ R) R₂ᶜ := Finset.disjoint_left.2 fun i h1 h2 ↦
    (Finset.mem_compl.1 h2) (Finset.mem_sdiff.1 h1).1
  unfold mass
  rw [hs, lmarginal_union μ _ (hv.indicator (measurableSet_allClean hcl Y)) hd]

/-- A ball that is read off the held cells is clean or not, once for the whole fibre. -/
theorem mass_clean {R₂ B : Finset δ} (hB : ReadOff R₂ (allClean cl B))
    (v : (∀ i, X i) → ℝ≥0∞) (Y : Finset δ) (y : ∀ i, X i) :
    mass μ cl v R₂ (Y ∪ B) y = flag (allClean cl B) y * mass μ cl v R₂ Y y := by
  have hoff : ∀ z : ∀ i, X i, (∀ i ∉ R₂ᶜ, z i = y i) → ∀ i ∈ R₂, z i = y i :=
    fun z hz i hi ↦ hz i (by simpa using hi)
  by_cases hy : y ∈ allClean cl B
  · rw [flag_of_mem hy, one_mul]
    refine lmarginal_congr_on μ fun z hz ↦ ?_
    have hzB : z ∈ allClean cl B := hB y z (fun i hi ↦ (hoff z hz i hi).symm) hy
    by_cases hzY : z ∈ allClean cl Y
    · rw [Set.indicator_of_mem hzY, Set.indicator_of_mem (mem_allClean_union.2 ⟨hzY, hzB⟩)]
    · rw [Set.indicator_of_notMem hzY,
        Set.indicator_of_notMem fun h ↦ hzY (mem_allClean_union.1 h).1]
  · rw [flag_of_notMem hy, zero_mul]
    have h0 : mass μ cl v R₂ (Y ∪ B) y = (∫⋯∫⁻_R₂ᶜ, (fun _ ↦ (0 : ℝ≥0∞)) ∂μ) y :=
      lmarginal_congr_on μ fun z hz ↦ Set.indicator_of_notMem
        (fun h ↦ hy (hB z y (hoff z hz) (mem_allClean_union.1 h).2)) _
    rw [h0, lmarginal_const_prob]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem mass_flag_mul {B : Finset δ} (w : (∀ i, X i) → ℝ≥0∞) (R Y : Finset δ) :
    mass μ cl (fun y ↦ flag (allClean cl B) y * w y) R Y = mass μ cl w R (Y ∪ B) := by
  have h : (allClean cl Y).indicator (fun y ↦ flag (allClean cl B) y * w y) =
      (allClean cl (Y ∪ B)).indicator w := by
    ext y
    by_cases hY : y ∈ allClean cl Y
    · by_cases hB : y ∈ allClean cl B
      · rw [Set.indicator_of_mem hY, flag_of_mem hB, one_mul,
          Set.indicator_of_mem (mem_allClean_union.2 ⟨hY, hB⟩)]
      · rw [Set.indicator_of_mem hY, flag_of_notMem hB, zero_mul,
          Set.indicator_of_notMem fun h ↦ hB (mem_allClean_union.1 h).2]
    · rw [Set.indicator_of_notMem hY,
        Set.indicator_of_notMem fun h ↦ hY (mem_allClean_union.1 h).1]
  unfold mass
  rw [h]

theorem mass_empty (v : (∀ i, X i) → ℝ≥0∞) (x : ∀ i, X i) :
    mass μ cl v ∅ ∅ x = ∫⁻ y, v y ∂Measure.pi μ := by
  have h : allClean cl (∅ : Finset δ) = Set.univ := by
    ext y
    simp [allClean]
  unfold mass
  rw [h, Set.indicator_univ, Finset.compl_empty, lmarginal_univ]

end Mass

/-! ## 3. Arithmetic of ratios -/

theorem ratio_first {m a D v : ℝ≥0∞} (ha : a ≠ ∞) (hD : D ≠ 0) (hD' : D ≠ ∞) (hv : v ≤ a) :
    m * (v / a) = m / (a / D) * v * D⁻¹ := by
  by_cases h : a = 0
  · have h0 : v = 0 := by simpa [h] using hv
    simp [h0]
  · simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl h) (Or.inl ha), inv_inv]
    calc m * (v * a⁻¹) = m * (v * a⁻¹) * (D * D⁻¹) := by
          rw [ENNReal.mul_inv_cancel hD hD', mul_one]
      _ = m * (a⁻¹ * D) * v * D⁻¹ := by ring

theorem ratio_second {t a D v : ℝ≥0∞} (ha : a ≠ ∞) (hv : v ≤ a) :
    t * (a / D) * (v / a) = t * v * D⁻¹ := by
  by_cases h : a = 0
  · have h0 : v = 0 := by simpa [h] using hv
    simp [h0]
  · simp only [div_eq_mul_inv]
    calc t * (a * D⁻¹) * (v * a⁻¹) = t * v * D⁻¹ * (a * a⁻¹) := by ring
      _ = t * v * D⁻¹ := by rw [ENNReal.mul_inv_cancel h ha, mul_one]

theorem inv_mul_absorb {a Q : ℝ≥0∞} (ha : a ≠ ∞) (hQ : Q ≤ a) : a⁻¹ * (Q * a) = Q := by
  by_cases h : a = 0
  · have h0 : Q = 0 := by simpa [h] using hQ
    simp [h0]
  · calc a⁻¹ * (Q * a) = Q * (a * a⁻¹) := by ring
      _ = Q := by rw [ENNReal.mul_inv_cancel h ha, mul_one]

theorem inv_mul_mul_le (a z : ℝ≥0∞) : a⁻¹ * (a * z) ≤ z := by
  calc a⁻¹ * (a * z) = a / a * z := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ 1 * z := mul_le_mul' ENNReal.div_self_le_one le_rfl
    _ = z := one_mul z

/-! ## 4. Two rest laws drawn independently -/

section PairOff

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i))

/-- The two rest laws, with the densities `L` and `L'` on the cells `s` and the common mass
`a`, drawn independently. -/
def pairOff (s : Finset δ) (L L' : (∀ i, X i) → ℝ≥0∞) (a : ℝ≥0∞)
    (Ψ : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞) (x x' : ∀ i, X i) : ℝ≥0∞ :=
  a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * Ψ y y') ∂μ) x') ∂μ) x

variable {μ} {s : Finset δ} {L L' : (∀ i, X i) → ℝ≥0∞} {a : ℝ≥0∞} {x x' : ∀ i, X i}

theorem pairOff_mono_on {Ψ Ψ' : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞}
    (h : ∀ y y' : ∀ i, X i, (∀ i ∉ s, y i = x i) → (∀ i ∉ s, y' i = x' i) → L y ≠ 0 →
      L' y' ≠ 0 → Ψ y y' ≤ Ψ' y y') :
    pairOff μ s L L' a Ψ x x' ≤ pairOff μ s L L' a Ψ' x x' := by
  refine mul_le_mul' le_rfl (lmarginal_mono_on μ fun y hy ↦ ?_)
  by_cases h0 : L y = 0
  · simp [h0]
  refine mul_le_mul' le_rfl (lmarginal_mono_on μ fun y' hy' ↦ ?_)
  by_cases h0' : L' y' = 0
  · simp [h0']
  exact mul_le_mul' le_rfl (h y y' hy hy' h0 h0')

variable [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- A function of the first field alone. -/
theorem pairOff_left (hL : Measurable L) (hL' : Measurable L') {g : (∀ i, X i) → ℝ≥0∞}
    (hg : Measurable g) (hg1 : ∀ y, g y ≤ 1) (ha : a ≠ ∞) (h : (∫⋯∫⁻_s, L ∂μ) x = a)
    (h' : (∫⋯∫⁻_s, L' ∂μ) x' = a) :
    pairOff μ s L L' a (fun y _ ↦ g y) x x' = (∫⋯∫⁻_s, (fun y ↦ L y * g y) ∂μ) x := by
  have h2 : ∀ y, (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y) ∂μ) x' = a * g y := fun y ↦ by
    exact (lmarginal_mul_const_on μ (g := fun _ ↦ g y) (a := g y) hL' fun _ _ ↦ rfl).trans
      (by rw [h'])
  have hm : Measurable fun y ↦ L y * g y := hL.mul hg
  have h1 : (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y) ∂μ) x') ∂μ) x =
      (∫⋯∫⁻_s, (fun y ↦ L y * g y) ∂μ) x * a := by
    refine Eq.trans (lmarginal_congr_on μ fun y _ ↦ ?_)
      (lmarginal_mul_const_on μ (g := fun _ ↦ a) (a := a) hm fun _ _ ↦ rfl)
    rw [h2 y]
    ring
  have h3 : (∫⋯∫⁻_s, (fun y ↦ L y * g y) ∂μ) x ≤ a := by
    rw [← h]
    exact lmarginal_mono_on μ fun y _ ↦ (mul_le_mul' le_rfl (hg1 y)).trans_eq (mul_one _)
  change a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y) ∂μ) x') ∂μ) x = _
  rw [h1]
  exact inv_mul_absorb ha h3

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- A function of the second field alone. -/
theorem pairOff_right (hL : Measurable L) {g : (∀ i, X i) → ℝ≥0∞}
    (hg1 : ∀ y, g y ≤ 1) (ha : a ≠ ∞) (h : (∫⋯∫⁻_s, L ∂μ) x = a)
    (h' : (∫⋯∫⁻_s, L' ∂μ) x' = a) :
    pairOff μ s L L' a (fun _ y' ↦ g y') x x' = (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x' := by
  have h3 : (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x' ≤ a := by
    rw [← h']
    exact lmarginal_mono_on μ fun y _ ↦ (mul_le_mul' le_rfl (hg1 y)).trans_eq (mul_one _)
  have h1 : (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x') ∂μ) x =
      a * (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x' := by
    exact (lmarginal_mul_const_on μ (g := fun _ ↦ (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x')
      (a := (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x') hL fun _ _ ↦ rfl).trans (by rw [h])
  change a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * g y') ∂μ) x') ∂μ) x = _
  rw [h1, mul_comm a]
  exact inv_mul_absorb ha h3

theorem pairOff_add (hL : Measurable L) (hL' : Measurable L')
    {Ψ₁ : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞} (h₁ : Measurable (uncurry Ψ₁))
    (Ψ₂ : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞) :
    pairOff μ s L L' a (fun y y' ↦ Ψ₁ y y' + Ψ₂ y y') x x' =
      pairOff μ s L L' a Ψ₁ x x' + pairOff μ s L L' a Ψ₂ x x' := by
  have hin : ∀ y, (∫⋯∫⁻_s, (fun y' ↦ L' y' * (Ψ₁ y y' + Ψ₂ y y')) ∂μ) x' =
      (∫⋯∫⁻_s, (fun y' ↦ L' y' * Ψ₁ y y') ∂μ) x' +
        (∫⋯∫⁻_s, (fun y' ↦ L' y' * Ψ₂ y y') ∂μ) x' := fun y ↦ by
    have hm1 : Measurable fun y' ↦ L' y' * Ψ₁ y y' :=
      hL'.mul (h₁.comp measurable_prodMk_left)
    exact (lmarginal_congr_on μ fun y' _ ↦ mul_add _ _ _).trans (lmarginal_add_on μ hm1 _ x')
  have hm : Measurable fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * Ψ₁ y y') ∂μ) x' := by
    refine hL.mul ?_
    have h2 : Measurable fun q : (∀ i, X i) × (∀ i : s, X i) ↦
        L' (updateFinset x' s q.2) * Ψ₁ q.1 (updateFinset x' s q.2) :=
      (hL'.comp (measurable_updateFinset.comp measurable_snd)).mul
        (h₁.comp (measurable_fst.prodMk (measurable_updateFinset.comp measurable_snd)))
    exact h2.lintegral_prod_right'
  change a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y *
      (∫⋯∫⁻_s, (fun y' ↦ L' y' * (Ψ₁ y y' + Ψ₂ y y')) ∂μ) x') ∂μ) x =
    a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * Ψ₁ y y') ∂μ) x') ∂μ) x +
    a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * Ψ₂ y y') ∂μ) x') ∂μ) x
  rw [← mul_add, ← lmarginal_add_on μ hm]
  refine congrArg (a⁻¹ * ·) (lmarginal_congr_on μ fun y _ ↦ ?_)
  rw [hin y, mul_add]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem pairOff_const_le (hL : Measurable L) (hL' : Measurable L')
    (h : (∫⋯∫⁻_s, L ∂μ) x = a) (h' : (∫⋯∫⁻_s, L' ∂μ) x' = a) (b : ℝ≥0∞) :
    pairOff μ s L L' a (fun _ _ ↦ b) x x' ≤ a * b := by
  have h2 : (∫⋯∫⁻_s, (fun y' ↦ L' y' * b) ∂μ) x' = a * b := by
    exact (lmarginal_mul_const_on μ (g := fun _ ↦ b) (a := b) hL' fun _ _ ↦ rfl).trans
      (by rw [h'])
  have h1 : (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * b) ∂μ) x') ∂μ) x =
      a * (a * b) := by
    rw [h2]
    exact (lmarginal_mul_const_on μ (g := fun _ ↦ a * b) (a := a * b) hL fun _ _ ↦ rfl).trans
      (by rw [h])
  change a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y * (∫⋯∫⁻_s, (fun y' ↦ L' y' * b) ∂μ) x') ∂μ) x ≤ _
  rw [h1]
  exact inv_mul_mul_le a _

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The chance that both fields have a property, at most the smaller of the two masses. -/
theorem pairOff_mul_le (hL : Measurable L) (hL' : Measurable L') {e e' : (∀ i, X i) → ℝ≥0∞}
    (he : Measurable e) (he' : Measurable e') {α α' : ℝ≥0∞} (hα : α ≤ a) (hα' : α' ≤ a)
    (h : (∫⋯∫⁻_s, (fun y ↦ L y * e y) ∂μ) x = α)
    (h' : (∫⋯∫⁻_s, (fun y' ↦ L' y' * e' y') ∂μ) x' = α') (b : ℝ≥0∞) :
    pairOff μ s L L' a (fun y y' ↦ e y * (e' y' * b)) x x' ≤ min α α' * b := by
  have hm : Measurable fun y ↦ L y * e y := hL.mul he
  have hm' : Measurable fun y' ↦ L' y' * e' y' := hL'.mul he'
  have h2 : ∀ y, (∫⋯∫⁻_s, (fun y' ↦ L' y' * (e y * (e' y' * b))) ∂μ) x' = α' * (e y * b) :=
    fun y ↦ by
    refine Eq.trans (lmarginal_congr_on μ fun y' _ ↦ ?_)
      ((lmarginal_mul_const_on μ (g := fun _ ↦ e y * b) (a := e y * b) hm'
        fun _ _ ↦ rfl).trans (by rw [h']))
    ring
  have h1 : (∫⋯∫⁻_s, (fun y ↦ L y *
      (∫⋯∫⁻_s, (fun y' ↦ L' y' * (e y * (e' y' * b))) ∂μ) x') ∂μ) x = α * (α' * b) := by
    refine Eq.trans (lmarginal_congr_on μ fun y _ ↦ ?_)
      ((lmarginal_mul_const_on μ (g := fun _ ↦ α' * b) (a := α' * b) hm
        fun _ _ ↦ rfl).trans (by rw [h]))
    rw [h2 y]
    ring
  change a⁻¹ * (∫⋯∫⁻_s, (fun y ↦ L y *
    (∫⋯∫⁻_s, (fun y' ↦ L' y' * (e y * (e' y' * b))) ∂μ) x') ∂μ) x ≤ _
  rw [h1]
  rcases le_total α α' with hle | hle
  · rw [min_eq_left hle]
    calc a⁻¹ * (α * (α' * b)) ≤ a⁻¹ * (α * (a * b)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hα' le_rfl))
      _ = a⁻¹ * (a * (α * b)) := by ring
      _ ≤ α * b := inv_mul_mul_le a _
  · rw [min_eq_right hle]
    calc a⁻¹ * (α * (α' * b)) ≤ a⁻¹ * (a * (α' * b)) :=
          mul_le_mul' le_rfl (mul_le_mul' hα le_rfl)
      _ ≤ α' * b := inv_mul_mul_le a _

end PairOff

/-! ## 5. One draw -/

section OneDraw

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))

/-- The density of the value `u` of the cell `c` together with a clean ball `B`, given the
values `x` on the cells `R` and clean cells `Y`. -/
def rate (w : (∀ i, X i) → ℝ≥0∞) (R Y B : Finset δ) (c : δ) (x : ∀ i, X i) (u : X c) :
    ℝ≥0∞ :=
  mass μ cl w (insert c R) (Y ∪ B) (update x c u) / mass μ cl w R Y x

/-- The common part of the two densities. -/
def common (w w' : (∀ i, X i) → ℝ≥0∞) (R Y B : Finset δ) (c : δ) (x x' : ∀ i, X i)
    (u : X c) : ℝ≥0∞ :=
  min (rate μ cl w R Y B c x u) (rate μ cl w' R Y B c x' u)

/-- The share of a field that goes with the part `m` of the density. -/
def kept {c : δ} (m : X c → ℝ≥0∞) (w : (∀ i, X i) → ℝ≥0∞) (R Y B : Finset δ)
    (x y : ∀ i, X i) : ℝ≥0∞ :=
  flag (allClean cl B) y * (m (y c) / rate μ cl w R Y B c x (y c))

/-- The density, on the cells of the ball, of what is left when the part `m` is taken out. -/
def lost {c : δ} (m : X c → ℝ≥0∞) (w : (∀ i, X i) → ℝ≥0∞) (R Y B : Finset δ)
    (x y : ∀ i, X i) : ℝ≥0∞ :=
  (1 - kept μ cl m w R Y B x y) * (mass μ cl w (R ∪ B) Y y / mass μ cl w R Y x)

/-- The place of a draw: the cell `c` is not known, it lies in the ball `B`, and whether the
ball is clean is read off the known cells and the ball. -/
structure Place (R B : Finset δ) (c : δ) : Prop where
  mem : c ∈ B
  fresh : c ∉ R
  read : ReadOff (R ∪ B) (allClean cl B)

/-- One draw. With the common part of the densities both fields get the same value at `c` and
the ball is noted as clean; else the whole ball is drawn in both, independently. -/
def step (w w' : (∀ i, X i) → ℝ≥0∞) (R Y B : Finset δ) (c : δ)
    (Φ Ψ : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞) (x x' : ∀ i, X i) : ℝ≥0∞ :=
  (∫⁻ u, common μ cl w w' R Y B c x x' u * Φ (update x c u) (update x' c u) ∂μ c) +
    pairOff μ (B \ R) (lost μ cl (common μ cl w w' R Y B c x x') w R Y B x)
      (lost μ cl (common μ cl w w' R Y B c x x') w' R Y B x')
      (1 - ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c) Ψ x x'

variable {cl} [∀ i, IsProbabilityMeasure (μ i)] {v w w' : (∀ i, X i) → ℝ≥0∞}
  {R Y B : Finset δ} {c : δ} {x x' : ∀ i, X i}

theorem measurable_rate (hcl : ∀ j, MeasurableSet (cl j)) (hw : Measurable w)
    (R Y B : Finset δ) (c : δ) (x : ∀ i, X i) : Measurable (rate μ cl w R Y B c x) :=
  ((measurable_mass μ hcl hw _ _).comp (measurable_update x)).div_const _

theorem measurable_common (hcl : ∀ j, MeasurableSet (cl j)) (hw : Measurable w)
    (hw' : Measurable w') (R Y B : Finset δ) (c : δ) (x x' : ∀ i, X i) :
    Measurable (common μ cl w w' R Y B c x x') :=
  (measurable_rate μ hcl hw R Y B c x).min (measurable_rate μ hcl hw' R Y B c x')

theorem measurable_kept (hcl : ∀ j, MeasurableSet (cl j)) (hw : Measurable w)
    {m : X c → ℝ≥0∞} (hm : Measurable m) (R Y B : Finset δ) (x : ∀ i, X i) :
    Measurable (kept μ cl m w R Y B x) :=
  (measurable_flag (measurableSet_allClean hcl B)).mul
    ((hm.comp (measurable_pi_apply c)).div
      ((measurable_rate μ hcl hw R Y B c x).comp (measurable_pi_apply c)))

theorem measurable_lost (hcl : ∀ j, MeasurableSet (cl j)) (hw : Measurable w)
    {m : X c → ℝ≥0∞} (hm : Measurable m) (R Y B : Finset δ) (x : ∀ i, X i) :
    Measurable (lost μ cl m w R Y B x) :=
  (measurable_const.sub (measurable_kept μ hcl hw hm R Y B x)).mul
    ((measurable_mass μ hcl hw _ _).div_const _)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem kept_le_one {m : X c → ℝ≥0∞} (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u)
    (y : ∀ i, X i) : kept μ cl m w R Y B x y ≤ 1 := by
  refine (mul_le_mul' (flag_le_one _ y) (ENNReal.div_le_of_le_mul ?_)).trans_eq (one_mul 1)
  rw [one_mul]
  exact hle _

/-- A mass is the sum of the part that goes with `m` and of the rest. -/
theorem keep_split (hcl : ∀ j, MeasurableSet (cl j)) (hw : Measurable w) (hv : Measurable v)
    (hP : Place cl R B c) {m : X c → ℝ≥0∞} (hm : Measurable m)
    (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u) :
    (∫⁻ u, m u / rate μ cl w R Y B c x u *
        mass μ cl v (insert c R) (Y ∪ B) (update x c u) ∂μ c) +
      (∫⋯∫⁻_(B \ R), (fun y ↦ (1 - kept μ cl m w R Y B x y) * mass μ cl v (R ∪ B) Y y) ∂μ) x =
    mass μ cl v R Y x := by
  have hk : Measurable fun y ↦ kept μ cl m w R Y B x y * mass μ cl v (R ∪ B) Y y :=
    (measurable_kept μ hcl hw hm R Y B x).mul (measurable_mass μ hcl hv (R ∪ B) Y)
  have hMv' : Measurable (mass μ cl v (R ∪ B) (Y ∪ B)) := measurable_mass μ hcl hv _ _
  have hins : B \ R = insert c (B \ insert c R) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : i = c
      · exact Or.inl h
      · exact Or.inr ⟨h1, h, h2⟩
    · rintro (h | ⟨h1, _, h2⟩)
      · rw [h]
        exact ⟨hP.mem, hP.fresh⟩
      · exact ⟨h1, h2⟩
  have hsub : insert c R ⊆ R ∪ B :=
    Finset.insert_subset (Finset.mem_union_right _ hP.mem) Finset.subset_union_left
  have hd1 : (R ∪ B) \ insert c R = B \ insert c R := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, not_or]
    tauto
  have hd2 : (R ∪ B) \ R = B \ R := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have h1 : (∫⁻ u, m u / rate μ cl w R Y B c x u *
        mass μ cl v (insert c R) (Y ∪ B) (update x c u) ∂μ c) =
      (∫⋯∫⁻_(B \ R), (fun y ↦ kept μ cl m w R Y B x y * mass μ cl v (R ∪ B) Y y) ∂μ) x := by
    have hc' : c ∉ B \ insert c R := by simp
    rw [hins, lmarginal_insert _ hk hc' x]
    refine lintegral_congr fun u ↦ ?_
    have h2 : ∀ y : ∀ i, X i, (∀ i ∉ B \ insert c R, y i = update x c u i) →
        kept μ cl m w R Y B x y * mass μ cl v (R ∪ B) Y y =
          mass μ cl v (R ∪ B) (Y ∪ B) y * (m u / rate μ cl w R Y B c x u) := by
      intro y hy
      have hyc : y c = u := by
        rw [hy c (by simp)]
        simp
      rw [mass_clean μ hP.read, kept, hyc]
      ring
    calc m u / rate μ cl w R Y B c x u * mass μ cl v (insert c R) (Y ∪ B) (update x c u)
        = (∫⋯∫⁻_(B \ insert c R), mass μ cl v (R ∪ B) (Y ∪ B) ∂μ) (update x c u) *
            (m u / rate μ cl w R Y B c x u) := by
          rw [← hd1, mass_tower μ hcl hv hsub, mul_comm]
      _ = (∫⋯∫⁻_(B \ insert c R), (fun y ↦ mass μ cl v (R ∪ B) (Y ∪ B) y *
            (m u / rate μ cl w R Y B c x u)) ∂μ) (update x c u) :=
          (lmarginal_mul_const_on μ (g := fun _ ↦ m u / rate μ cl w R Y B c x u)
            (a := m u / rate μ cl w R Y B c x u) hMv' fun _ _ ↦ rfl).symm
      _ = _ := (lmarginal_congr_on μ h2).symm
  calc (∫⁻ u, m u / rate μ cl w R Y B c x u *
        mass μ cl v (insert c R) (Y ∪ B) (update x c u) ∂μ c) +
      (∫⋯∫⁻_(B \ R), (fun y ↦ (1 - kept μ cl m w R Y B x y) * mass μ cl v (R ∪ B) Y y) ∂μ) x
      = (∫⋯∫⁻_(B \ R), (fun y ↦ kept μ cl m w R Y B x y * mass μ cl v (R ∪ B) Y y +
          (1 - kept μ cl m w R Y B x y) * mass μ cl v (R ∪ B) Y y) ∂μ) x := by
        rw [h1]
        exact (lmarginal_add_on μ hk _ x).symm
    _ = (∫⋯∫⁻_(B \ R), mass μ cl v (R ∪ B) Y ∂μ) x := lmarginal_congr_on μ fun y _ ↦ by
        rw [← add_mul, add_tsub_cancel_of_le (kept_le_one μ hle y), one_mul]
    _ = mass μ cl v R Y x := by
        rw [← hd2]
        exact mass_tower μ hcl hv Finset.subset_union_left Y x

/-- The same as an equation of conditional means. -/
theorem keep (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hv : Measurable v)
    (hvw : ∀ y, v y ≤ w y) (hP : Place cl R B c) {m : X c → ℝ≥0∞} (hm : Measurable m)
    (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u) (hD : mass μ cl w R Y x ≠ 0) :
    (∫⁻ u, m u * (mass μ cl v (insert c R) (Y ∪ B) (update x c u) /
        mass μ cl w (insert c R) (Y ∪ B) (update x c u)) ∂μ c) +
      (∫⋯∫⁻_(B \ R), (fun y ↦ lost μ cl m w R Y B x y *
        (mass μ cl v (R ∪ B) Y y / mass μ cl w (R ∪ B) Y y)) ∂μ) x =
    mass μ cl v R Y x / mass μ cl w R Y x := by
  have hfin := mass_ne_top (cl := cl) μ hw
  have hr : Measurable fun y ↦ (1 - kept μ cl m w R Y B x y) * mass μ cl v (R ∪ B) Y y :=
    (measurable_const.sub (measurable_kept μ hcl hw.measurable hm R Y B x)).mul
      (measurable_mass μ hcl hv _ _)
  have e1 : (∫⁻ u, m u * (mass μ cl v (insert c R) (Y ∪ B) (update x c u) /
        mass μ cl w (insert c R) (Y ∪ B) (update x c u)) ∂μ c) =
      (∫⁻ u, m u / rate μ cl w R Y B c x u *
        mass μ cl v (insert c R) (Y ∪ B) (update x c u) ∂μ c) * (mass μ cl w R Y x)⁻¹ :=
    (lintegral_congr fun u ↦ ratio_first (hfin _ _ _) hD (hfin _ _ _)
      (mass_mono μ hvw _ _ _)).trans (lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hD))
  have e2 : (∫⋯∫⁻_(B \ R), (fun y ↦ lost μ cl m w R Y B x y *
        (mass μ cl v (R ∪ B) Y y / mass μ cl w (R ∪ B) Y y)) ∂μ) x =
      (∫⋯∫⁻_(B \ R), (fun y ↦ (1 - kept μ cl m w R Y B x y) *
        mass μ cl v (R ∪ B) Y y) ∂μ) x * (mass μ cl w R Y x)⁻¹ := by
    refine Eq.trans (lmarginal_congr_on μ fun y _ ↦ ?_)
      (lmarginal_mul_const_on μ (g := fun _ ↦ (mass μ cl w R Y x)⁻¹)
        (a := (mass μ cl w R Y x)⁻¹) hr fun _ _ ↦ rfl)
    exact ratio_second (hfin _ _ _) (mass_mono μ hvw _ _ _)
  rw [e1, e2, ← add_mul, keep_split μ hcl hw.measurable hv hP hm hle, ← div_eq_mul_inv]

theorem mul_ratio_self {m : X c → ℝ≥0∞} (hw : Weight w)
    (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u) (u : X c) :
    m u * (mass μ cl w (insert c R) (Y ∪ B) (update x c u) /
      mass μ cl w (insert c R) (Y ∪ B) (update x c u)) = m u := by
  by_cases h0 : mass μ cl w (insert c R) (Y ∪ B) (update x c u) = 0
  · have h1 : m u = 0 := by
      have h := hle u
      rw [rate, h0, ENNReal.zero_div] at h
      simpa using h
    rw [h1, zero_mul]
  · rw [ENNReal.div_self h0 (mass_ne_top μ hw _ _ _), mul_one]

/-- The rest and the part `m` make up the whole. -/
theorem lost_add (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hP : Place cl R B c)
    {m : X c → ℝ≥0∞} (hm : Measurable m) (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u)
    (hD : mass μ cl w R Y x ≠ 0) :
    (∫⋯∫⁻_(B \ R), lost μ cl m w R Y B x ∂μ) x + ∫⁻ u, m u ∂μ c = 1 := by
  have e2 : ∀ y, lost μ cl m w R Y B x y *
      (mass μ cl w (R ∪ B) Y y / mass μ cl w (R ∪ B) Y y) = lost μ cl m w R Y B x y :=
    fun y ↦ by
    by_cases h0 : mass μ cl w (R ∪ B) Y y = 0
    · simp [lost, h0]
    · rw [ENNReal.div_self h0 (mass_ne_top μ hw _ _ _), mul_one]
  calc (∫⋯∫⁻_(B \ R), lost μ cl m w R Y B x ∂μ) x + ∫⁻ u, m u ∂μ c
      = ∫⁻ u, m u ∂μ c + (∫⋯∫⁻_(B \ R), lost μ cl m w R Y B x ∂μ) x := add_comm _ _
    _ = (∫⁻ u, m u * (mass μ cl w (insert c R) (Y ∪ B) (update x c u) /
          mass μ cl w (insert c R) (Y ∪ B) (update x c u)) ∂μ c) +
        (∫⋯∫⁻_(B \ R), (fun y ↦ lost μ cl m w R Y B x y *
          (mass μ cl w (R ∪ B) Y y / mass μ cl w (R ∪ B) Y y)) ∂μ) x :=
        congrArg₂ (· + ·) (lintegral_congr fun u ↦ (mul_ratio_self μ hw hle u).symm)
          (lmarginal_congr_on μ fun y _ ↦ (e2 y).symm)
    _ = mass μ cl w R Y x / mass μ cl w R Y x :=
        keep μ hcl hw hw.measurable (fun _ ↦ le_rfl) hP hm hle hD
    _ = 1 := ENNReal.div_self hD (mass_ne_top μ hw _ _ _)

theorem part_le_one (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hP : Place cl R B c)
    {m : X c → ℝ≥0∞} (hm : Measurable m) (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u)
    (hD : mass μ cl w R Y x ≠ 0) : ∫⁻ u, m u ∂μ c ≤ 1 :=
  le_add_self.trans_eq (lost_add μ hcl hw hP hm hle hD)

theorem lost_total (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hP : Place cl R B c)
    {m : X c → ℝ≥0∞} (hm : Measurable m) (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u)
    (hD : mass μ cl w R Y x ≠ 0) :
    (∫⋯∫⁻_(B \ R), lost μ cl m w R Y B x ∂μ) x = 1 - ∫⁻ u, m u ∂μ c :=
  ENNReal.eq_sub_of_add_eq
    (ne_top_of_le_ne_top ENNReal.one_ne_top (part_le_one μ hcl hw hP hm hle hD))
    (lost_add μ hcl hw hP hm hle hD)

/-- The part of the rest with a clean ball, and `m`, make up the chance of a clean ball. -/
theorem lost_clean (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hP : Place cl R B c)
    {m : X c → ℝ≥0∞} (hm : Measurable m) (hle : ∀ u, m u ≤ rate μ cl w R Y B c x u)
    (hD : mass μ cl w R Y x ≠ 0) :
    (∫⋯∫⁻_(B \ R), (fun y ↦ lost μ cl m w R Y B x y * flag (allClean cl B) y) ∂μ) x +
      ∫⁻ u, m u ∂μ c = mass μ cl w R (Y ∪ B) x / mass μ cl w R Y x := by
  have hv : Measurable fun y ↦ flag (allClean cl B) y * w y :=
    (measurable_flag (measurableSet_allClean hcl B)).mul hw.measurable
  have hvw : ∀ y, flag (allClean cl B) y * w y ≤ w y := fun y ↦
    (mul_le_mul' (flag_le_one _ y) le_rfl).trans_eq (one_mul _)
  have hYB : Y ∪ B ∪ B = Y ∪ B := by rw [Finset.union_assoc, Finset.union_self]
  have h := keep μ hcl hw hv hvw hP hm hle hD
  rw [mass_flag_mul, mass_flag_mul, mass_flag_mul, hYB] at h
  have e2 : ∀ y, lost μ cl m w R Y B x y *
      (mass μ cl w (R ∪ B) (Y ∪ B) y / mass μ cl w (R ∪ B) Y y) =
        lost μ cl m w R Y B x y * flag (allClean cl B) y := fun y ↦ by
    rw [mass_clean μ hP.read]
    by_cases h0 : mass μ cl w (R ∪ B) Y y = 0
    · simp [lost, h0]
    · rw [mul_div_assoc, ENNReal.div_self h0 (mass_ne_top μ hw _ _ _), mul_one]
  rw [← h, add_comm]
  exact congrArg₂ (· + ·) (lintegral_congr fun u ↦ (mul_ratio_self μ hw hle u).symm)
    (lmarginal_congr_on μ fun y _ ↦ (e2 y).symm)

end OneDraw

/-! ## 6. The rules of one draw -/

section StepRules

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) {cl : δ → Set (∀ i, X i)} {v w w' : (∀ i, X i) → ℝ≥0∞}
  {R Y B : Finset δ} {c : δ} {x x' : ∀ i, X i}

theorem step_mono_on {Φ Φ' Ψ Ψ' : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞}
    (hΦ : ∀ u, mass μ cl w (insert c R) (Y ∪ B) (update x c u) ≠ 0 →
      mass μ cl w' (insert c R) (Y ∪ B) (update x' c u) ≠ 0 →
      Φ (update x c u) (update x' c u) ≤ Φ' (update x c u) (update x' c u))
    (hΨ : ∀ y y' : ∀ i, X i, (∀ i ∉ B \ R, y i = x i) → (∀ i ∉ B \ R, y' i = x' i) →
      mass μ cl w (R ∪ B) Y y ≠ 0 → mass μ cl w' (R ∪ B) Y y' ≠ 0 → Ψ y y' ≤ Ψ' y y') :
    step μ cl w w' R Y B c Φ Ψ x x' ≤ step μ cl w w' R Y B c Φ' Ψ' x x' := by
  refine add_le_add (lintegral_mono fun u ↦ ?_) (pairOff_mono_on fun y y' hy hy' h0 h0' ↦ ?_)
  · by_cases h : mass μ cl w (insert c R) (Y ∪ B) (update x c u) = 0
    · have h1 : common μ cl w w' R Y B c x x' u ≤ 0 :=
        (min_le_left _ _).trans_eq (by rw [rate, h, ENNReal.zero_div])
      have h2 : common μ cl w w' R Y B c x x' u = 0 := le_antisymm h1 (by simp)
      simp [h2]
    · by_cases h' : mass μ cl w' (insert c R) (Y ∪ B) (update x' c u) = 0
      · have h1 : common μ cl w w' R Y B c x x' u ≤ 0 :=
          (min_le_right _ _).trans_eq (by rw [rate, h', ENNReal.zero_div])
        have h2 : common μ cl w w' R Y B c x x' u = 0 := le_antisymm h1 (by simp)
        simp [h2]
      · exact mul_le_mul' le_rfl (hΦ u h h')
  · refine hΨ y y' hy hy' (fun h ↦ h0 ?_) (fun h ↦ h0' ?_)
    · rw [lost, h, ENNReal.zero_div, mul_zero]
    · rw [lost, h, ENNReal.zero_div, mul_zero]

variable [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem ratio_le_one (hvw : ∀ y, v y ≤ w y) (R Y : Finset δ) (y : ∀ i, X i) :
    mass μ cl v R Y y / mass μ cl w R Y y ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact mass_mono μ hvw R Y y)

/-- A conditional mean of the first law is not changed by a draw. -/
theorem step_first (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (hv : Measurable v) (hvw : ∀ y, v y ≤ w y) (hP : Place cl R B c)
    (hD : mass μ cl w R Y x ≠ 0) (hD' : mass μ cl w' R Y x' ≠ 0) :
    step μ cl w w' R Y B c
      (fun y _ ↦ mass μ cl v (insert c R) (Y ∪ B) y / mass μ cl w (insert c R) (Y ∪ B) y)
      (fun y _ ↦ mass μ cl v (R ∪ B) Y y / mass μ cl w (R ∪ B) Y y) x x' =
    mass μ cl v R Y x / mass μ cl w R Y x := by
  have hm := measurable_common μ hcl hw.measurable hw'.measurable R Y B c x x'
  have h1 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w R Y B c x u :=
    fun u ↦ min_le_left _ _
  have h2 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w' R Y B c x' u :=
    fun u ↦ min_le_right _ _
  have hg : Measurable fun y ↦ mass μ cl v (R ∪ B) Y y / mass μ cl w (R ∪ B) Y y :=
    (measurable_mass μ hcl hv _ _).div (measurable_mass μ hcl hw.measurable _ _)
  have ha : 1 - ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c ≠ ∞ :=
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  exact (congrArg₂ (· + ·) rfl (pairOff_left
    (measurable_lost μ hcl hw.measurable hm R Y B x)
    (measurable_lost μ hcl hw'.measurable hm R Y B x') hg
    (fun y ↦ ratio_le_one μ hvw (R ∪ B) Y y) ha (lost_total μ hcl hw hP hm h1 hD)
    (lost_total μ hcl hw' hP hm h2 hD'))).trans (keep μ hcl hw hv hvw hP hm h1 hD)

/-- A conditional mean of the second law is not changed by a draw. -/
theorem step_second (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (hv : Measurable v) (hvw : ∀ y, v y ≤ w' y) (hP : Place cl R B c)
    (hD : mass μ cl w R Y x ≠ 0) (hD' : mass μ cl w' R Y x' ≠ 0) :
    step μ cl w w' R Y B c
      (fun _ y' ↦ mass μ cl v (insert c R) (Y ∪ B) y' / mass μ cl w' (insert c R) (Y ∪ B) y')
      (fun _ y' ↦ mass μ cl v (R ∪ B) Y y' / mass μ cl w' (R ∪ B) Y y') x x' =
    mass μ cl v R Y x' / mass μ cl w' R Y x' := by
  have hm := measurable_common μ hcl hw.measurable hw'.measurable R Y B c x x'
  have h1 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w R Y B c x u :=
    fun u ↦ min_le_left _ _
  have h2 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w' R Y B c x' u :=
    fun u ↦ min_le_right _ _
  have ha : 1 - ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c ≠ ∞ :=
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  exact (congrArg₂ (· + ·) rfl (pairOff_right
    (measurable_lost μ hcl hw.measurable hm R Y B x)
    (fun y ↦ ratio_le_one μ hvw (R ∪ B) Y y) ha (lost_total μ hcl hw hP hm h1 hD)
    (lost_total μ hcl hw' hP hm h2 hD'))).trans (keep μ hcl hw' hv hvw hP hm h2 hD')

theorem step_add (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    {Φ₁ Ψ₁ : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞} (h₁ : Measurable (uncurry Φ₁))
    (h₂ : Measurable (uncurry Ψ₁)) (Φ₂ Ψ₂ : (∀ i, X i) → (∀ i, X i) → ℝ≥0∞) :
    step μ cl w w' R Y B c (fun y y' ↦ Φ₁ y y' + Φ₂ y y') (fun y y' ↦ Ψ₁ y y' + Ψ₂ y y')
        x x' =
      step μ cl w w' R Y B c Φ₁ Ψ₁ x x' + step μ cl w w' R Y B c Φ₂ Ψ₂ x x' := by
  have hm := measurable_common μ hcl hw.measurable hw'.measurable R Y B c x x'
  have e1 : (∫⁻ u, common μ cl w w' R Y B c x x' u *
        (Φ₁ (update x c u) (update x' c u) + Φ₂ (update x c u) (update x' c u)) ∂μ c) =
      (∫⁻ u, common μ cl w w' R Y B c x x' u * Φ₁ (update x c u) (update x' c u) ∂μ c) +
        ∫⁻ u, common μ cl w w' R Y B c x x' u * Φ₂ (update x c u) (update x' c u) ∂μ c := by
    have h3 : Measurable fun u ↦
        common μ cl w w' R Y B c x x' u * Φ₁ (update x c u) (update x' c u) :=
      hm.mul (h₁.comp ((measurable_update x).prodMk (measurable_update x')))
    rw [← lintegral_add_left h3]
    exact lintegral_congr fun u ↦ mul_add _ _ _
  refine (congrArg₂ (· + ·) e1 (pairOff_add (measurable_lost μ hcl hw.measurable hm R Y B x)
    (measurable_lost μ hcl hw'.measurable hm R Y B x') h₂ Ψ₂)).trans ?_
  exact add_add_add_comm _ _ _ _

theorem step_const_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (hP : Place cl R B c) (hD : mass μ cl w R Y x ≠ 0) (hD' : mass μ cl w' R Y x' ≠ 0)
    (b : ℝ≥0∞) : step μ cl w w' R Y B c (fun _ _ ↦ b) (fun _ _ ↦ b) x x' ≤ b := by
  have hm := measurable_common μ hcl hw.measurable hw'.measurable R Y B c x x'
  have h1 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w R Y B c x u :=
    fun u ↦ min_le_left _ _
  have h2 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w' R Y B c x' u :=
    fun u ↦ min_le_right _ _
  calc step μ cl w w' R Y B c (fun _ _ ↦ b) (fun _ _ ↦ b) x x'
      ≤ (∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c) * b +
          (1 - ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c) * b :=
        add_le_add (lintegral_mul_const b hm).le
          (pairOff_const_le (measurable_lost μ hcl hw.measurable hm R Y B x)
            (measurable_lost μ hcl hw'.measurable hm R Y B x')
            (lost_total μ hcl hw hP hm h1 hD) (lost_total μ hcl hw' hP hm h2 hD') b)
    _ = b := by
        rw [← add_mul, add_tsub_cancel_of_le (part_le_one μ hcl hw hP hm h1 hD), one_mul]

/-- The chance that a draw fails with both balls clean is at most `p`, if the common part of
the densities misses at most `p` of the smaller chance of a clean ball. -/
theorem step_clean_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (hP : Place cl R B c) (hD : mass μ cl w R Y x ≠ 0) (hD' : mass μ cl w' R Y x' ≠ 0)
    {p : ℝ≥0∞} (hp : min (mass μ cl w R (Y ∪ B) x / mass μ cl w R Y x)
      (mass μ cl w' R (Y ∪ B) x' / mass μ cl w' R Y x') ≤
        (∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c) + p) (b : ℝ≥0∞) :
    step μ cl w w' R Y B c (fun _ _ ↦ 0)
      (fun y y' ↦ flag (allClean cl B) y * (flag (allClean cl B) y' * b)) x x' ≤ p * b := by
  have hm := measurable_common μ hcl hw.measurable hw'.measurable R Y B c x x'
  have h1 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w R Y B c x u :=
    fun u ↦ min_le_left _ _
  have h2 : ∀ u, common μ cl w w' R Y B c x x' u ≤ rate μ cl w' R Y B c x' u :=
    fun u ↦ min_le_right _ _
  have hMt : ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (part_le_one μ hcl hw hP hm h1 hD)
  have hfl : Measurable (flag (allClean cl B)) := measurable_flag (measurableSet_allClean hcl B)
  obtain ⟨α, hα⟩ : ∃ α, (∫⋯∫⁻_(B \ R), (fun y ↦ lost μ cl (common μ cl w w' R Y B c x x') w
    R Y B x y * flag (allClean cl B) y) ∂μ) x = α := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α, (∫⋯∫⁻_(B \ R), (fun y ↦ lost μ cl (common μ cl w w' R Y B c x x') w'
    R Y B x' y * flag (allClean cl B) y) ∂μ) x' = α := ⟨_, rfl⟩
  have hs := lost_clean μ hcl hw hP hm h1 hD
  have hs' := lost_clean μ hcl hw' hP hm h2 hD'
  rw [hα] at hs
  rw [hα'] at hs'
  have hle : α ≤ 1 - ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c := by
    rw [← hα, ← lost_total μ hcl hw hP hm h1 hD]
    exact lmarginal_mono_on μ fun y _ ↦
      (mul_le_mul' le_rfl (flag_le_one _ y)).trans_eq (mul_one _)
  have hle' : α' ≤ 1 - ∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c := by
    rw [← hα', ← lost_total μ hcl hw' hP hm h2 hD']
    exact lmarginal_mono_on μ fun y _ ↦
      (mul_le_mul' le_rfl (flag_le_one _ y)).trans_eq (mul_one _)
  have hmin : min α α' ≤ p := by
    rw [← hs, ← hs'] at hp
    rcases le_total α α' with h | h
    · rw [min_eq_left (add_le_add h le_rfl), add_comm α] at hp
      rw [min_eq_left h]
      exact ENNReal.le_of_add_le_add_left hMt hp
    · rw [min_eq_right (add_le_add h le_rfl), add_comm α'] at hp
      rw [min_eq_right h]
      exact ENNReal.le_of_add_le_add_left hMt hp
  have h0 : (∫⁻ u, common μ cl w w' R Y B c x x' u * 0 ∂μ c) ≤ 0 := by simp
  calc step μ cl w w' R Y B c (fun _ _ ↦ 0)
        (fun y y' ↦ flag (allClean cl B) y * (flag (allClean cl B) y' * b)) x x'
      ≤ 0 + min α α' * b :=
        add_le_add h0 (pairOff_mul_le (measurable_lost μ hcl hw.measurable hm R Y B x)
          (measurable_lost μ hcl hw'.measurable hm R Y B x') hfl hfl hle hle' hα hα' b)
    _ ≤ p * b := by
        rw [zero_add]
        exact mul_le_mul' hmin le_rfl

end StepRules

/-! ## 7. What is known, and a plan -/

/-- What is known of two fields: the cells that are seen, the cells noted as clean in both,
and the cells at which a draw failed, the last one first. -/
structure Known (δ : Type*) where
  /-- the cells whose values are seen in both fields -/
  seen : Finset δ
  /-- the cells noted as clean in both fields -/
  noted : Finset δ
  /-- the cells at which a draw failed -/
  failed : List δ

section Plans

variable {δ : Type*} [DecidableEq δ]

/-- After a draw with equal values. -/
def Known.same (k : Known δ) (B : Finset δ) (c : δ) : Known δ :=
  ⟨insert c k.seen, k.noted ∪ B, k.failed⟩

/-- After a draw that failed. -/
def Known.fail (k : Known δ) (B : Finset δ) (c : δ) : Known δ :=
  ⟨k.seen ∪ B, k.noted, c :: k.failed⟩

variable [Fintype δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  (cl : δ → Set (∀ i, X i))

/-- The conditional mean of `v / w`, given what is known. -/
def given (v w : (∀ i, X i) → ℝ≥0∞) (k : Known δ) (x : ∀ i, X i) : ℝ≥0∞ :=
  mass μ cl v k.seen k.noted x / mass μ cl w k.seen k.noted x

/-- What is known has a positive chance in both laws. -/
def Live (w w' : (∀ i, X i) → ℝ≥0∞) (k : Known δ) (x x' : ∀ i, X i) : Prop :=
  mass μ cl w k.seen k.noted x ≠ 0 ∧ mass μ cl w' k.seen k.noted x' ≠ 0

/-- A plan for the draws. `next k` is the cell that is drawn next, `ball` the ball of a cell,
`I` a relation that stays true along the draws. The rule `near` says that the common part of
the densities at the next cell misses at most `p`. -/
structure Plan (w w' : (∀ i, X i) → ℝ≥0∞) (ball : δ → Finset δ) (next : Known δ → Option δ)
    (I : Known δ → (∀ i, X i) → (∀ i, X i) → Prop) (p : ℝ≥0∞) : Prop where
  place : ∀ k x x' c, I k x x' → next k = some c → Place cl k.seen (ball c) c
  same : ∀ k x x' c, I k x x' → next k = some c → ∀ u,
    Live μ cl w w' (k.same (ball c) c) (update x c u) (update x' c u) →
      I (k.same (ball c) c) (update x c u) (update x' c u)
  fail : ∀ k x x' c, I k x x' → next k = some c → ∀ y y' : ∀ i, X i,
    (∀ i ∉ ball c \ k.seen, y i = x i) → (∀ i ∉ ball c \ k.seen, y' i = x' i) →
      Live μ cl w w' (k.fail (ball c) c) y y' → I (k.fail (ball c) c) y y'
  old : ∀ k x x', I k x x' → ∀ a ∈ k.failed,
    a ∈ k.seen ∧ ReadOff k.seen (allClean cl (ball a))
  near : ∀ k x x' c, I k x x' → next k = some c → Live μ cl w w' k x x' →
    min (mass μ cl w k.seen (k.noted ∪ ball c) x / mass μ cl w k.seen k.noted x)
      (mass μ cl w' k.seen (k.noted ∪ ball c) x' / mass μ cl w' k.seen k.noted x') ≤
        (∫⁻ u, common μ cl w w' k.seen k.noted (ball c) c x x' u ∂μ c) + p

variable {μ cl} [∀ i, IsProbabilityMeasure (μ i)] {w w' : (∀ i, X i) → ℝ≥0∞}
  {ball : δ → Finset δ} {next : Known δ → Option δ}
  {I : Known δ → (∀ i, X i) → (∀ i, X i) → Prop} {p : ℝ≥0∞}

theorem measurable_given (hcl : ∀ j, MeasurableSet (cl j)) {v : (∀ i, X i) → ℝ≥0∞}
    (hv : Measurable v) (hw : Weight w) (k : Known δ) : Measurable (given μ cl v w k) :=
  (measurable_mass μ hcl hv _ _).div (measurable_mass μ hcl hw.measurable _ _)

/-- THE COMPARISON BY A SUPERSOLUTION. A function `U` that a draw does not raise and that pays
for the comparison where the draws stop pays for it at the start. -/
theorem given_le_add (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (H : Plan μ cl w w' ball next I p) {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f)
    (hf1 : ∀ y, f y ≤ 1) {U : Known δ → (∀ i, X i) → (∀ i, X i) → ℝ≥0∞}
    (hstop : ∀ k x x', I k x x' → Live μ cl w w' k x x' → next k = none →
      given μ cl (fun y ↦ f y * w y) w k x ≤
        given μ cl (fun y ↦ f y * w' y) w' k x' + U k x x')
    (hstep : ∀ k x x' c, I k x x' → Live μ cl w w' k x x' → next k = some c →
      step μ cl w w' k.seen k.noted (ball c) c (U (k.same (ball c) c))
        (U (k.fail (ball c) c)) x x' ≤ U k x x') :
    ∀ (n : ℕ) (k : Known δ) (x x' : ∀ i, X i), k.seenᶜ.card ≤ n → I k x x' →
      Live μ cl w w' k x x' → given μ cl (fun y ↦ f y * w y) w k x ≤
        given μ cl (fun y ↦ f y * w' y) w' k x' + U k x x' := by
  have hv : Measurable fun y ↦ f y * w y := hf.mul hw.measurable
  have hv' : Measurable fun y ↦ f y * w' y := hf.mul hw'.measurable
  have hvw : ∀ y, f y * w y ≤ w y := fun y ↦
    (mul_le_mul' (hf1 y) le_rfl).trans_eq (one_mul _)
  have hvw' : ∀ y, f y * w' y ≤ w' y := fun y ↦
    (mul_le_mul' (hf1 y) le_rfl).trans_eq (one_mul _)
  intro n
  induction n with
  | zero =>
    intro k x x' hn hI hL
    rcases hk : next k with _ | c
    · exact hstop k x x' hI hL hk
    · have h1 : c ∈ k.seenᶜ := Finset.mem_compl.2 (H.place k x x' c hI hk).fresh
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at h1
      exact absurd h1 (Finset.notMem_empty c)
  | succ n ih =>
    intro k x x' hn hI hL
    rcases hk : next k with _ | c
    · exact hstop k x x' hI hL hk
    have hP := H.place k x x' c hI hk
    have hcard : ∀ S : Finset δ, insert c k.seen ⊆ S → Sᶜ.card ≤ n := by
      intro S hS
      have h1 : Sᶜ ⊆ k.seenᶜ.erase c := by
        intro i hi
        have h2 := Finset.mem_compl.1 hi
        rw [Finset.mem_erase, Finset.mem_compl]
        refine ⟨fun h ↦ h2 (hS ?_), fun h ↦ h2 (hS (Finset.mem_insert_of_mem h))⟩
        rw [h]
        exact Finset.mem_insert_self _ _
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hP.fresh)] at h2
      omega
    have hsub : insert c k.seen ⊆ k.seen ∪ ball c :=
      Finset.insert_subset (Finset.mem_union_right _ hP.mem) Finset.subset_union_left
    have hm1 : ∀ K : Known δ, Measurable (uncurry fun (_ y' : ∀ i, X i) ↦
        given μ cl (fun y ↦ f y * w' y) w' K y') := fun K ↦
      (measurable_given (μ := μ) hcl hv' hw' K).comp measurable_snd
    calc given μ cl (fun y ↦ f y * w y) w k x
        = step μ cl w w' k.seen k.noted (ball c) c
            (fun y _ ↦ given μ cl (fun y ↦ f y * w y) w (k.same (ball c) c) y)
            (fun y _ ↦ given μ cl (fun y ↦ f y * w y) w (k.fail (ball c) c) y) x x' :=
          (step_first μ hcl hw hw' hv hvw hP hL.1 hL.2).symm
      _ ≤ step μ cl w w' k.seen k.noted (ball c) c
            (fun y y' ↦ given μ cl (fun y ↦ f y * w' y) w' (k.same (ball c) c) y' +
              U (k.same (ball c) c) y y')
            (fun y y' ↦ given μ cl (fun y ↦ f y * w' y) w' (k.fail (ball c) c) y' +
              U (k.fail (ball c) c) y y') x x' :=
          step_mono_on μ
            (fun u h h' ↦ ih _ _ _ (hcard _ subset_rfl)
              (H.same k x x' c hI hk u ⟨h, h'⟩) ⟨h, h'⟩)
            (fun y y' hy hy' h h' ↦ ih _ _ _ (hcard _ hsub)
              (H.fail k x x' c hI hk y y' hy hy' ⟨h, h'⟩) ⟨h, h'⟩)
      _ = step μ cl w w' k.seen k.noted (ball c) c
            (fun _ y' ↦ given μ cl (fun y ↦ f y * w' y) w' (k.same (ball c) c) y')
            (fun _ y' ↦ given μ cl (fun y ↦ f y * w' y) w' (k.fail (ball c) c) y') x x' +
          step μ cl w w' k.seen k.noted (ball c) c (U (k.same (ball c) c))
            (U (k.fail (ball c) c)) x x' :=
          step_add μ hcl hw hw' (hm1 _) (hm1 _) _ _
      _ ≤ given μ cl (fun y ↦ f y * w' y) w' k x' + U k x x' :=
          add_le_add (step_second μ hcl hw hw' hv' hvw' hP hL.1 hL.2).le
            (hstep k x x' c hI hL hk)

end Plans

/-! ## 8. The certificate of a set of failed cells -/

section Certificates

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))

/-- The factor of one cell: the number `p` before the cell is seen; if a draw failed there, one
as long as both fields are clean on its ball; zero if it is seen and no draw failed there. -/
def slot (ball : δ → Finset δ) (p : ℝ≥0∞) (k : Known δ) (x x' : ∀ i, X i) (a : δ) : ℝ≥0∞ :=
  if a ∈ k.failed then flag (allClean cl (ball a)) x * flag (allClean cl (ball a)) x'
  else if a ∈ k.seen then 0 else p

/-- The certificate that the cells `S` all fail with clean balls in both fields. -/
def certN (ball : δ → Finset δ) (p : ℝ≥0∞) (S : Finset δ) (k : Known δ) (x x' : ∀ i, X i) :
    ℝ≥0∞ :=
  ∏ a ∈ S, slot cl ball p k x x' a

/-- The fields that are not clean on the balls of the cells `F` and clean on their sets
`low a`. -/
def roughOn (ball low : δ → Finset δ) (F : Finset δ) : Set (∀ i, X i) :=
  {y | ∀ a ∈ F, y ∉ allClean cl (ball a) ∧ y ∈ allClean cl (low a)}

/-- The certificate that the cells `S` fail with clean balls, that the first field is not clean
on the balls of `F` and the second not on those of `F'`: the smallest of three numbers. -/
def cert (w w' : (∀ i, X i) → ℝ≥0∞) (ball low : δ → Finset δ) (p : ℝ≥0∞)
    (S F F' : Finset δ) (k : Known δ) (x x' : ∀ i, X i) : ℝ≥0∞ :=
  min (certN cl ball p S k x x') (min (given μ cl ((roughOn cl ball low F).indicator w) w k x)
    (given μ cl ((roughOn cl ball low F').indicator w') w' k x'))

/-- The sum of the certificates over a family of sets and over the kinds of their failures. -/
def bill (w w' : (∀ i, X i) → ℝ≥0∞) (ball low : δ → Finset δ) (p : ℝ≥0∞)
    (Fam : Finset (Finset δ)) (k : Known δ) (x x' : ∀ i, X i) : ℝ≥0∞ :=
  ∑ S ∈ Fam, ∑ q ∈ S.powerset ×ˢ S.powerset,
    cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x'

variable {μ cl} {w w' : (∀ i, X i) → ℝ≥0∞} {ball low : δ → Finset δ} {p : ℝ≥0∞}

omit [Fintype δ] in
theorem measurable_slot (hcl : ∀ j, MeasurableSet (cl j)) (k : Known δ) (a : δ) :
    Measurable fun q : (∀ i, X i) × (∀ i, X i) ↦ slot cl ball p k q.1 q.2 a := by
  have hf : Measurable (flag (allClean cl (ball a))) :=
    measurable_flag (measurableSet_allClean hcl _)
  unfold slot
  split_ifs
  · exact (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  · exact measurable_const
  · exact measurable_const

omit [Fintype δ] [DecidableEq δ] in
theorem measurableSet_roughOn (hcl : ∀ j, MeasurableSet (cl j)) (F : Finset δ) :
    MeasurableSet (roughOn cl ball low F) := by
  have h : roughOn cl ball low F =
      ⋂ a ∈ F, (allClean cl (ball a))ᶜ ∩ allClean cl (low a) := by
    ext y
    simp [roughOn]
  rw [h]
  exact Finset.measurableSet_biInter F fun a _ ↦
    (measurableSet_allClean hcl _).compl.inter (measurableSet_allClean hcl _)

omit [Fintype δ] [DecidableEq δ] [∀ i, MeasurableSpace (X i)] in
theorem readOff_roughOn {R : Finset δ} {F : Finset δ}
    (h : ∀ a ∈ F, ReadOff R (allClean cl (ball a)) ∧ ReadOff R (allClean cl (low a))) :
    ReadOff R (roughOn cl ball low F) := fun y z hyz hy a ha ↦
  ⟨fun hz ↦ (hy a ha).1 ((h a ha).1 z y (fun i hi ↦ (hyz i hi).symm) hz),
    (h a ha).2 y z hyz (hy a ha).2⟩

omit [Fintype δ] [∀ i, MeasurableSpace (X i)] in
/-- The factor of a cell that is not drawn does not rise. -/
theorem slot_le {k k' : Known δ} {x x' y y' : ∀ i, X i} {a : δ} (hs : k.seen ⊆ k'.seen)
    (h1 : a ∈ k.failed → a ∈ k'.failed) (h2 : a ∈ k'.failed → a ∈ k.failed)
    (hr : a ∈ k.failed → ReadOff k.seen (allClean cl (ball a)))
    (hy : ∀ i ∈ k.seen, y i = x i) (hy' : ∀ i ∈ k.seen, y' i = x' i) :
    slot cl ball p k' y y' a ≤ slot cl ball p k x x' a := by
  unfold slot
  by_cases h : a ∈ k.failed
  · rw [ite_eq_left h, ite_eq_left (h1 h), flag_congr (hr h) hy, flag_congr (hr h) hy']
  · rw [ite_eq_right h, ite_eq_right fun h3 ↦ h (h2 h3)]
    by_cases h3 : a ∈ k.seen
    · rw [ite_eq_left h3, ite_eq_left (hs h3)]
    · rw [ite_eq_right h3]
      split_ifs
      · simp
      · exact le_rfl

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_cert (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (S F F' : Finset δ) (k : Known δ) :
    Measurable (uncurry (cert μ cl w w' ball low p S F F' k)) := by
  have h1 : Measurable fun q : (∀ i, X i) × (∀ i, X i) ↦ certN cl ball p S k q.1 q.2 :=
    Finset.measurable_prod S fun a _ ↦ measurable_slot hcl k a
  have h2 : Measurable (given μ cl ((roughOn cl ball low F).indicator w) w k) :=
    measurable_given hcl (hw.measurable.indicator (measurableSet_roughOn hcl F)) hw k
  have h3 : Measurable (given μ cl ((roughOn cl ball low F').indicator w') w' k) :=
    measurable_given hcl (hw'.measurable.indicator (measurableSet_roughOn hcl F')) hw' k
  exact h1.min ((h2.comp measurable_fst).min (h3.comp measurable_snd))

variable {next : Known δ → Option δ} {I : Known δ → (∀ i, X i) → (∀ i, X i) → Prop}

theorem step_certN_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (H : Plan μ cl w w' ball next I p) (S : Finset δ) {k : Known δ} {x x' : ∀ i, X i} {c : δ}
    (hI : I k x x') (hL : Live μ cl w w' k x x') (hk : next k = some c) :
    step μ cl w w' k.seen k.noted (ball c) c (certN cl ball p S (k.same (ball c) c))
      (certN cl ball p S (k.fail (ball c) c)) x x' ≤ certN cl ball p S k x x' := by
  have hP := H.place k x x' c hI hk
  have hcf : c ∉ k.failed := fun h ↦ hP.fresh (H.old k x x' hI c h).1
  have hup : ∀ (z : ∀ i, X i) (u : X c), ∀ i ∈ k.seen, update z c u i = z i := by
    intro z u i hi
    refine update_of_ne (fun h ↦ hP.fresh ?_) _ _
    rw [← h]
    exact hi
  have hoff : ∀ {z y : ∀ i, X i}, (∀ i ∉ ball c \ k.seen, y i = z i) →
      ∀ i ∈ k.seen, y i = z i := fun h i hi ↦
    h i fun h2 ↦ (Finset.mem_sdiff.1 h2).2 hi
  have hr : ∀ a ∈ k.failed, ReadOff k.seen (allClean cl (ball a)) :=
    fun a h ↦ (H.old k x x' hI a h).2
  by_cases hc : c ∈ S
  · obtain ⟨b, hb⟩ : ∃ b, ∏ a ∈ S.erase c, slot cl ball p k x x' a = b := ⟨_, rfl⟩
    have hslot : slot cl ball p k x x' c = p := by
      unfold slot
      rw [ite_eq_right hcf, ite_eq_right hP.fresh]
    have hk0 : certN cl ball p S k x x' = p * b := by
      rw [certN, ← Finset.mul_prod_erase S _ hc, hslot, hb]
    rw [hk0]
    refine (step_mono_on μ (Φ' := fun _ _ ↦ 0)
      (Ψ' := fun y y' ↦ flag (allClean cl (ball c)) y * (flag (allClean cl (ball c)) y' * b))
      (fun u _ _ ↦ ?_) (fun y y' hy hy' _ _ ↦ ?_)).trans
      (step_clean_le μ hcl hw hw' hP hL.1 hL.2 (H.near k x x' c hI hk hL) b)
    · have h0 : slot cl ball p (k.same (ball c) c) (update x c u) (update x' c u) c = 0 := by
        have h1 : c ∉ (k.same (ball c) c).failed := hcf
        have h2 : c ∈ (k.same (ball c) c).seen := Finset.mem_insert_self _ _
        unfold slot
        rw [ite_eq_right h1, ite_eq_left h2]
      exact (Finset.prod_eq_zero hc h0).le
    · have h1 : c ∈ (k.fail (ball c) c).failed := List.mem_cons_self
      have h2 : slot cl ball p (k.fail (ball c) c) y y' c =
          flag (allClean cl (ball c)) y * flag (allClean cl (ball c)) y' := by
        unfold slot
        rw [ite_eq_left h1]
      rw [certN, ← Finset.mul_prod_erase S _ hc, h2, ← mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [← hb]
      refine Finset.prod_le_prod fun a ha ↦ slot_le Finset.subset_union_left
        (List.mem_cons_of_mem _) (fun h ↦ ?_) (hr a) (hoff hy) (hoff hy')
      exact (List.mem_cons.1 h).resolve_left (Finset.ne_of_mem_erase ha)
  · refine (step_mono_on μ (Φ' := fun _ _ ↦ certN cl ball p S k x x')
      (Ψ' := fun _ _ ↦ certN cl ball p S k x x') (fun u _ _ ↦ ?_)
      (fun y y' hy hy' _ _ ↦ ?_)).trans (step_const_le μ hcl hw hw' hP hL.1 hL.2 _)
    · exact Finset.prod_le_prod fun a _ ↦ slot_le (Finset.subset_insert _ _) id id (hr a)
        (hup x u) (hup x' u)
    · refine Finset.prod_le_prod fun a ha ↦ slot_le Finset.subset_union_left
        (List.mem_cons_of_mem _) (fun h ↦ ?_) (hr a) (hoff hy) (hoff hy')
      refine (List.mem_cons.1 h).resolve_left fun h2 ↦ hc ?_
      rw [← h2]
      exact ha

/-- A certificate is not raised by a draw. -/
theorem step_cert_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (H : Plan μ cl w w' ball next I p) (S F F' : Finset δ) {k : Known δ} {x x' : ∀ i, X i}
    {c : δ} (hI : I k x x') (hL : Live μ cl w w' k x x') (hk : next k = some c) :
    step μ cl w w' k.seen k.noted (ball c) c
      (cert μ cl w w' ball low p S F F' (k.same (ball c) c))
      (cert μ cl w w' ball low p S F F' (k.fail (ball c) c)) x x' ≤
    cert μ cl w w' ball low p S F F' k x x' := by
  have hP := H.place k x x' c hI hk
  have hv : ∀ (F : Finset δ) {w : (∀ i, X i) → ℝ≥0∞}, Weight w →
      Measurable ((roughOn cl ball low F).indicator w) :=
    fun F _ h ↦ h.measurable.indicator (measurableSet_roughOn hcl F)
  have hvw : ∀ (F : Finset δ) (w : (∀ i, X i) → ℝ≥0∞) (y : ∀ i, X i),
      (roughOn cl ball low F).indicator w y ≤ w y :=
    fun F w y ↦ Set.indicator_le_self _ _ y
  refine le_min ?_ (le_min ?_ ?_)
  · exact (step_mono_on μ (fun _ _ _ ↦ min_le_left _ _) fun _ _ _ _ _ _ ↦
      min_le_left _ _).trans (step_certN_le hcl hw hw' H S hI hL hk)
  · exact (step_mono_on μ (fun _ _ _ ↦ (min_le_right _ _).trans (min_le_left _ _))
      fun _ _ _ _ _ _ ↦ (min_le_right _ _).trans (min_le_left _ _)).trans
      (step_first μ hcl hw hw' (hv F hw) (hvw F w) hP hL.1 hL.2).le
  · exact (step_mono_on μ (fun _ _ _ ↦ (min_le_right _ _).trans (min_le_right _ _))
      fun _ _ _ _ _ _ ↦ (min_le_right _ _).trans (min_le_right _ _)).trans
      (step_second μ hcl hw hw' (hv F' hw') (hvw F' w') hP hL.1 hL.2).le

theorem step_sum_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    {R Y B : Finset δ} {c : δ} {x x' : ∀ i, X i} (hP : Place cl R B c)
    (hD : mass μ cl w R Y x ≠ 0) (hD' : mass μ cl w' R Y x' ≠ 0) {ι : Type*} (T : Finset ι)
    {Φ Ψ : ι → (∀ i, X i) → (∀ i, X i) → ℝ≥0∞} (h₁ : ∀ i, Measurable (uncurry (Φ i)))
    (h₂ : ∀ i, Measurable (uncurry (Ψ i))) {b : ι → ℝ≥0∞}
    (hb : ∀ i, step μ cl w w' R Y B c (Φ i) (Ψ i) x x' ≤ b i) :
    step μ cl w w' R Y B c (fun y y' ↦ ∑ i ∈ T, Φ i y y') (fun y y' ↦ ∑ i ∈ T, Ψ i y y') x x' ≤
      ∑ i ∈ T, b i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact step_const_le μ hcl hw hw' hP hD hD' 0
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    rw [step_add μ hcl hw hw' (h₁ a) (h₂ a)]
    exact add_le_add (hb a) ih

theorem step_bill_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (H : Plan μ cl w w' ball next I p) (Fam : Finset (Finset δ)) {k : Known δ}
    {x x' : ∀ i, X i} {c : δ} (hI : I k x x') (hL : Live μ cl w w' k x x')
    (hk : next k = some c) :
    step μ cl w w' k.seen k.noted (ball c) c
      (bill μ cl w w' ball low p Fam (k.same (ball c) c))
      (bill μ cl w w' ball low p Fam (k.fail (ball c) c)) x x' ≤
    bill μ cl w w' ball low p Fam k x x' := by
  have hP := H.place k x x' c hI hk
  have hm1 : ∀ (K : Known δ) (S : Finset δ), Measurable (uncurry fun (y y' : ∀ i, X i) ↦
      ∑ q ∈ S.powerset ×ˢ S.powerset,
        cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 K y y') := by
    intro K S
    have h := Finset.measurable_sum (S.powerset ×ˢ S.powerset)
      fun q (_ : q ∈ S.powerset ×ˢ S.powerset) ↦
        measurable_cert (μ := μ) (ball := ball) (low := low) (p := p) hcl hw hw'
          (S \ (q.1 ∪ q.2)) q.1 q.2 K
    exact h
  refine step_sum_le hcl hw hw' hP hL.1 hL.2 Fam (fun S ↦ hm1 _ S) (fun S ↦ hm1 _ S) fun S ↦ ?_
  exact step_sum_le hcl hw hw' hP hL.1 hL.2 (S.powerset ×ˢ S.powerset)
    (fun q ↦ measurable_cert hcl hw hw' _ _ _ _) (fun q ↦ measurable_cert hcl hw hw' _ _ _ _)
    fun q ↦ step_cert_le hcl hw hw' H _ _ _ hI hL hk

theorem given_indicator_eq_one (hw : Weight w) {k : Known δ} {x : ∀ i, X i}
    {E : Set (∀ i, X i)} (hE : ReadOff k.seen E) (hx : x ∈ E)
    (hL : mass μ cl w k.seen k.noted x ≠ 0) : given μ cl (E.indicator w) w k x = 1 := by
  have h : mass μ cl (E.indicator w) k.seen k.noted x = mass μ cl w k.seen k.noted x :=
    lmarginal_congr_on μ fun z hz ↦ by
      have hzE : z ∈ E := hE x z (fun i hi ↦ (hz i (by simpa using hi)).symm) hx
      by_cases hY : z ∈ allClean cl k.noted
      · rw [Set.indicator_of_mem hY, Set.indicator_of_mem hY, Set.indicator_of_mem hzE]
      · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem hY]
  rw [given, h, ENNReal.div_self hL (mass_ne_top μ hw _ _ _)]

/-- Where all cells of `S` have failed, one of the certificates of `S` is at least one. -/
theorem one_le_cert (hw : Weight w) (hw' : Weight w') {k : Known δ} {x x' : ∀ i, X i}
    (hL : Live μ cl w w' k x x') {S : Finset δ} (hS : ∀ a ∈ S, a ∈ k.failed)
    (hball : ∀ a ∈ S, ReadOff k.seen (allClean cl (ball a)))
    (hlow : ∀ a ∈ S, x ∈ allClean cl (low a) ∧ x' ∈ allClean cl (low a) ∧
      ReadOff k.seen (allClean cl (low a))) :
    ∃ F ⊆ S, ∃ F' ⊆ S, 1 ≤ cert μ cl w w' ball low p (S \ (F ∪ F')) F F' k x x' := by
  classical
  refine ⟨S.filter fun a ↦ x ∉ allClean cl (ball a), Finset.filter_subset _ _,
    S.filter fun a ↦ x' ∉ allClean cl (ball a), Finset.filter_subset _ _, ?_⟩
  refine le_min ?_ (le_min ?_ ?_)
  · refine (Finset.prod_eq_one fun a ha ↦ ?_).ge
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, not_or] at ha
    have h1 : x ∈ allClean cl (ball a) := by
      by_contra h
      exact ha.2.1 ⟨ha.1, h⟩
    have h2 : x' ∈ allClean cl (ball a) := by
      by_contra h
      exact ha.2.2 ⟨ha.1, h⟩
    unfold slot
    rw [ite_eq_left (hS a ha.1), flag_of_mem h1, flag_of_mem h2, one_mul]
  · refine (given_indicator_eq_one hw (readOff_roughOn fun a ha ↦ ?_) (fun a ha ↦ ?_) hL.1).ge
    · exact ⟨hball a (Finset.mem_filter.1 ha).1, (hlow a (Finset.mem_filter.1 ha).1).2.2⟩
    · exact ⟨(Finset.mem_filter.1 ha).2, (hlow a (Finset.mem_filter.1 ha).1).1⟩
  · refine (given_indicator_eq_one hw' (readOff_roughOn fun a ha ↦ ?_) (fun a ha ↦ ?_) hL.2).ge
    · exact ⟨hball a (Finset.mem_filter.1 ha).1, (hlow a (Finset.mem_filter.1 ha).1).2.2⟩
    · exact ⟨(Finset.mem_filter.1 ha).2, (hlow a (Finset.mem_filter.1 ha).1).2.1⟩

/-- At the start a certificate of `S` is at most `θ ^ |S|`: of three sets that cover `S` one
has a third of its cells. -/
theorem cert_start_le {q θ : ℝ≥0∞} (hθ : θ ≤ 1) (hp : p ≤ θ ^ 3) (hqθ : q ≤ θ ^ 3)
    {S F F' : Finset δ} (x x' : ∀ i, X i)
    (hq : ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
      q ^ F.card * ∫⁻ y, w y ∂Measure.pi μ)
    (hq' : ∫⁻ y, (roughOn cl ball low F').indicator w' y ∂Measure.pi μ ≤
      q ^ F'.card * ∫⁻ y, w' y ∂Measure.pi μ) :
    cert μ cl w w' ball low p (S \ (F ∪ F')) F F' ⟨∅, ∅, []⟩ x x' ≤ θ ^ S.card := by
  have hpow : ∀ {r : ℝ≥0∞} {n : ℕ}, r ≤ θ ^ 3 → S.card ≤ 3 * n → r ^ n ≤ θ ^ S.card := by
    intro r n hr hn
    calc r ^ n ≤ (θ ^ 3) ^ n := pow_le_pow_left' hr n
      _ = θ ^ (3 * n) := (pow_mul θ 3 n).symm
      _ ≤ θ ^ S.card := pow_le_pow_right_of_le_one' hθ hn
  have h1 : S.card ≤ (S \ (F ∪ F')).card + (F.card + F'.card) := by
    have h2 := Finset.card_sdiff_add_card S (F ∪ F')
    have h3 : S.card ≤ (S ∪ (F ∪ F')).card := Finset.card_le_card Finset.subset_union_left
    have h4 := Finset.card_union_le F F'
    omega
  have hN : certN cl ball p (S \ (F ∪ F')) ⟨∅, ∅, []⟩ x x' = p ^ (S \ (F ∪ F')).card := by
    rw [certN, Finset.prod_congr rfl fun a _ ↦ (by simp [slot] :
      slot cl ball p ⟨∅, ∅, []⟩ x x' a = p), Finset.prod_const]
  have hF : given μ cl ((roughOn cl ball low F).indicator w) w ⟨∅, ∅, []⟩ x ≤ q ^ F.card := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [mass_empty, mass_empty]
    exact hq
  have hF' : given μ cl ((roughOn cl ball low F').indicator w') w' ⟨∅, ∅, []⟩ x' ≤
      q ^ F'.card := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [mass_empty, mass_empty]
    exact hq'
  have h5 : S.card ≤ 3 * (S \ (F ∪ F')).card ∨ S.card ≤ 3 * F.card ∨ S.card ≤ 3 * F'.card := by
    omega
  rcases h5 with h | h | h
  · exact (min_le_left _ _).trans (hN.le.trans (hpow hp h))
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hF.trans (hpow hqθ h))
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hF'.trans (hpow hqθ h))

/-- THE EXCHANGE FROM A PLAN. Two weights on the same cells are compared. If the draws of a
plan stop only where the conditional means of `f` agree or where all cells of a set of the
family `Fam` have failed, the two means of `f` differ by at most the sum of `(4 θ) ^ |S|` over
the family. The number of cells and the number of draws do not enter. -/
theorem mean_le_of_plan (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (H : Plan μ cl w w' ball next I p)
    (hlow : ∀ k x x', I k x x' → ∀ a ∈ k.failed, x ∈ allClean cl (low a) ∧
      x' ∈ allClean cl (low a) ∧ ReadOff k.seen (allClean cl (low a)))
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1)
    {Fam : Finset (Finset δ)}
    (hstop : ∀ k x x', I k x x' → Live μ cl w w' k x x' → next k = none →
      given μ cl (fun y ↦ f y * w y) w k x ≤ given μ cl (fun y ↦ f y * w' y) w' k x' ∨
        ∃ S ∈ Fam, ∀ a ∈ S, a ∈ k.failed)
    {q θ : ℝ≥0∞} (hθ : θ ≤ 1) (hp : p ≤ θ ^ 3) (hqθ : q ≤ θ ^ 3)
    (hq : ∀ S ∈ Fam, ∀ F ⊆ S, ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
      q ^ F.card * ∫⁻ y, w y ∂Measure.pi μ)
    (hq' : ∀ S ∈ Fam, ∀ F ⊆ S, ∫⁻ y, (roughOn cl ball low F).indicator w' y ∂Measure.pi μ ≤
      q ^ F.card * ∫⁻ y, w' y ∂Measure.pi μ)
    {x x' : ∀ i, X i} (hI : I ⟨∅, ∅, []⟩ x x') (h0 : ∫⁻ y, w y ∂Measure.pi μ ≠ 0)
    (h0' : ∫⁻ y, w' y ∂Measure.pi μ ≠ 0) :
    (∫⁻ y, f y * w y ∂Measure.pi μ) / (∫⁻ y, w y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * w' y ∂Measure.pi μ) / (∫⁻ y, w' y ∂Measure.pi μ) +
        ∑ S ∈ Fam, (4 * θ) ^ S.card := by
  have hvw : ∀ y, f y * w y ≤ w y := fun y ↦
    (mul_le_mul' (hf1 y) le_rfl).trans_eq (one_mul _)
  have hstop' : ∀ k x x', I k x x' → Live μ cl w w' k x x' → next k = none →
      given μ cl (fun y ↦ f y * w y) w k x ≤ given μ cl (fun y ↦ f y * w' y) w' k x' +
        bill μ cl w w' ball low p Fam k x x' := by
    intro k x x' hI hL hk
    rcases hstop k x x' hI hL hk with h | ⟨S, hS, hSf⟩
    · exact h.trans le_self_add
    · obtain ⟨F, hF, F', hF', h1⟩ := one_le_cert (p := p) (ball := ball) (low := low) hw hw' hL
        hSf (fun a ha ↦ (H.old k x x' hI a (hSf a ha)).2) fun a ha ↦ hlow k x x' hI a (hSf a ha)
      have h2 : cert μ cl w w' ball low p (S \ (F ∪ F')) F F' k x x' ≤
          ∑ q ∈ S.powerset ×ˢ S.powerset,
            cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x' :=
        Finset.single_le_sum
          (f := fun q : Finset δ × Finset δ ↦
            cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x')
          (fun _ _ ↦ by simp) (a := (F, F'))
          (Finset.mem_product.2 ⟨Finset.mem_powerset.2 hF, Finset.mem_powerset.2 hF'⟩)
      have h3 : ∑ q ∈ S.powerset ×ˢ S.powerset,
            cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x' ≤
          bill μ cl w w' ball low p Fam k x x' :=
        Finset.single_le_sum
          (f := fun S : Finset δ ↦ ∑ q ∈ S.powerset ×ˢ S.powerset,
            cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x')
          (fun _ _ ↦ by simp) hS
      exact (((ratio_le_one μ hvw _ _ x).trans h1).trans (h2.trans h3)).trans le_add_self
  have h := given_le_add hcl hw hw' H hf hf1 hstop'
    (fun k x x' c hI hL hk ↦ step_bill_le hcl hw hw' H Fam hI hL hk) _ ⟨∅, ∅, []⟩ x x' le_rfl hI
    ⟨by rw [mass_empty]; exact h0, by rw [mass_empty]; exact h0'⟩
  rw [given, given, mass_empty, mass_empty, mass_empty, mass_empty] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun S hS ↦ ?_))
  calc ∑ q ∈ S.powerset ×ˢ S.powerset,
        cert μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 ⟨∅, ∅, []⟩ x x'
      ≤ ∑ _q ∈ S.powerset ×ˢ S.powerset, θ ^ S.card :=
        Finset.sum_le_sum fun r hr ↦ by
          have h1 := Finset.mem_product.1 hr
          exact cert_start_le hθ hp hqθ x x' (hq S hS _ (Finset.mem_powerset.1 h1.1))
            (hq' S hS _ (Finset.mem_powerset.1 h1.2))
    _ = (4 * θ) ^ S.card := by
        have h1 : (((2 ^ S.card * 2 ^ S.card : ℕ)) : ℝ≥0∞) = 4 ^ S.card := by
          rw [← mul_pow]
          push_cast
          norm_num
        rw [Finset.sum_const, Finset.card_product, Finset.card_powerset, nsmul_eq_mul, h1,
          mul_pow]

end Certificates

end

end Aperanton.TwoLawsRevealedTogetherCellByCell4D
