/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TwoLawsRevealedTogetherCellByCell4D

/-!
# Rough balls, common parts of densities, and weights that split

Namespace `Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D`.

## What it binds

The cells, weights, clean sets and masses of root 2947. `ballMean μ cl U B c v φ` is the integral,
over the cells `U` with all other cells held, of a function `φ` of the value at the cell `c`, on
the fields that are clean on the ball `B`, for the weight `v`.

## What it proves

1. ROUGH BALLS FAR FROM EACH OTHER (`rough_le`). If the ball of a cell `c` is not clean with a
   chance of at most `q` in the cells `Z c` at every value of all other cells for which the cells
   `low c` are clean, and if the events of the other cells of `F` are read off the cells not in
   `Z c`, all balls of `F` are rough with a chance of at most `q ^ |F|`.
2. THE COMMON PART (`le_min_add`, `min_le_min_add`). Two densities with masses at most one: if the
   normalized means of every function of the value with values in `[0, 1]` differ by at most `p`,
   the common part of the densities misses at most `p` of the smaller mass.
3. FROM ONE BALL TO ALL THAT IS KNOWN (`near_of_ball`). A comparison of the two conditional means of
   the value at `c` in ONE ball, at any two outsides that agree with what is known, gives the same
   comparison given what is known of the two fields: the cells far away, about which more is known,
   enter as a mixture.
4. WHERE THE DRAWS STOP (`given_eq_of_split`). If the unknown cells form two sets that no factor and
   no clean set joins, and the factors that read the first set are the same in the two weights at
   equal known values, a function that reads no cell of the second set has the same conditional
   mean in both laws.

## The use

The two inputs of the exchange across a clean layer are statements on one ball at every outside;
here they become the rules that the draws of root 2947 ask, given the whole past of the draws.

## The proof

(1) is an induction on `|F|`: the cell with the largest level is taken first, and the events of the
others come out of the integral over `Z c`. (2) uses the function that is one where the first
normalized density is larger. (3) is one comparison on each fibre, integrated against the product
of the two outsides. (4) is the product rule for two sets of cells that no factor joins.

## The row

Root 2912 holds the bound of a rough place for one block step; here the same rule is used for many
rough balls of different levels at once.

## The constants at the values the hypotheses force

`q = 1` gives the bound one in (1). In (2) and (3) the loss is `p` itself, with no factor.

## The controls

`F` empty gives the total mass. The forged claim leaves out that the events of the other cells are
read off the cells not in `Z c`: two cells with one and the same ball are rough together with the
chance `q` and not `q²`.

## The field it works towards

The exchange across a clean layer at every level of a tower of block steps, with a rate that is
free of the number of levels: the statement on which the class of a level is passed from the finer
levels to the coarser one.

## The names it supplies

`rough_le`; `le_min_add`; `min_le_min_add`; `ballMean`; `measurable_ballMean`; `mass_eq_ballMean`;
`fibre_le`; `lintegral_mul_mass`; `near_of_ball`; `lmarginal_union_mul`; `lmarginal_congr_read`;
`given_eq_of_split`.

## The domain of the statements

Every finite set of cells, all measurable spaces and probability measures on them, all measurable
bounded weights, all measurable sets of clean fields.
-/

set_option autoImplicit false

namespace Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D

noncomputable section

/-! ## 1. Rough balls far from each other, one ball at a time -/

section Rough

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {cl : δ → Set (∀ i, X i)}

/-- If a rough ball has, given all cells off `Z c`, a chance of at most `q`, and the events of
the other cells are read off these cells, all cells of `F` are rough with a chance of at most
`q ^ |F|`. The cell with the largest `lev` is taken first. -/
theorem rough_le (hcl : ∀ j, MeasurableSet (cl j)) {w : (∀ i, X i) → ℝ≥0∞} (hw : Weight w)
    {ball low : δ → Finset δ} (Z : δ → Finset δ) (lev : δ → ℕ) {q : ℝ≥0∞} :
    ∀ (n : ℕ) (F : Finset δ), F.card = n →
      (∀ c ∈ F, ∀ x, x ∈ allClean cl (low c) →
        (∫⋯∫⁻_(Z c), (allClean cl (ball c))ᶜ.indicator w ∂μ) x ≤
          q * (∫⋯∫⁻_(Z c), w ∂μ) x) →
      (∀ c ∈ F, ReadOff (Z c)ᶜ (allClean cl (low c))) →
      (∀ c ∈ F, ∀ a ∈ F, a ≠ c → lev a ≤ lev c →
        ReadOff (Z c)ᶜ (allClean cl (ball a)) ∧ ReadOff (Z c)ᶜ (allClean cl (low a))) →
      ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
        q ^ n * ∫⁻ y, w y ∂Measure.pi μ := by
  intro n
  induction n with
  | zero =>
    intro F hF _ _ _
    rw [Finset.card_eq_zero.1 hF, pow_zero, one_mul]
    exact lintegral_mono fun y ↦ Set.indicator_le_self _ _ y
  | succ n ih =>
    intro F hF hA hlow hsep
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨c, hc, hmax⟩ := F.exists_max_image lev hne
    have hsub : ∀ a ∈ F.erase c, a ∈ F := fun a ha ↦ Finset.mem_of_mem_erase ha
    have h1 := ih (F.erase c) (by rw [Finset.card_erase_of_mem hc]; omega)
      (fun a ha ↦ hA a (hsub a ha)) (fun a ha ↦ hlow a (hsub a ha))
      (fun a ha b hb ↦ hsep a (hsub a ha) b (hsub b hb))
    have hm : ∀ G : Finset δ, Measurable ((roughOn cl ball low G).indicator w) :=
      fun G ↦ hw.measurable.indicator (measurableSet_roughOn hcl G)
    have hread : ReadOff (Z c)ᶜ (roughOn cl ball low (F.erase c)) :=
      readOff_roughOn fun a ha ↦ hsep c hc a (hsub a ha) (Finset.ne_of_mem_erase ha)
        (hmax a (hsub a ha))
    have h2 : ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
        ∫⁻ y, (roughOn cl ball low (F.erase c)).indicator w y * q ∂Measure.pi μ := by
      refine lintegral_le_of_lmarginal_le (Z c) (hm F) ((hm (F.erase c)).mul_const q) fun x ↦ ?_
      by_cases hx : x ∈ roughOn cl ball low (F.erase c) ∧ x ∈ allClean cl (low c)
      · calc (∫⋯∫⁻_(Z c), (roughOn cl ball low F).indicator w ∂μ) x
            ≤ (∫⋯∫⁻_(Z c), (allClean cl (ball c))ᶜ.indicator w ∂μ) x :=
              lmarginal_mono_on μ fun y _ ↦ by
                by_cases hy : y ∈ roughOn cl ball low F
                · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
                    (show y ∈ (allClean cl (ball c))ᶜ from (hy c hc).1)]
                · rw [Set.indicator_of_notMem hy]
                  simp
          _ ≤ q * (∫⋯∫⁻_(Z c), w ∂μ) x := hA c hc x hx.2
          _ = (∫⋯∫⁻_(Z c), (fun y ↦ w y * q) ∂μ) x := by
              rw [mul_comm]
              exact (lmarginal_mul_const_on μ (g := fun _ ↦ q) (a := q) hw.measurable
                fun _ _ ↦ rfl).symm
          _ = (∫⋯∫⁻_(Z c), (fun y ↦ (roughOn cl ball low (F.erase c)).indicator w y * q) ∂μ)
                x := lmarginal_congr_on μ fun y hy ↦ by
              rw [Set.indicator_of_mem (hread x y (fun i hi ↦
                (hy i (Finset.mem_compl.1 hi)).symm) hx.1)]
      · refine le_trans (le_of_eq ?_) (show (0 : ℝ≥0∞) ≤ _ by simp)
        refine (lmarginal_congr_on μ (g := fun _ ↦ 0) fun y hy ↦
          Set.indicator_of_notMem (fun h ↦ hx ⟨?_, ?_⟩) _).trans (lmarginal_const_prob μ (Z c) 0 x)
        · exact hread y x (fun i hi ↦ hy i (Finset.mem_compl.1 hi)) fun a ha ↦ h a (hsub a ha)
        · exact hlow c hc y x (fun i hi ↦ hy i (Finset.mem_compl.1 hi)) (h c hc).2
    calc ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ
        ≤ ∫⁻ y, (roughOn cl ball low (F.erase c)).indicator w y * q ∂Measure.pi μ := h2
      _ = (∫⁻ y, (roughOn cl ball low (F.erase c)).indicator w y ∂Measure.pi μ) * q :=
          lintegral_mul_const q (hm _)
      _ ≤ (q ^ n * ∫⁻ y, w y ∂Measure.pi μ) * q := mul_le_mul' h1 le_rfl
      _ = q ^ (n + 1) * ∫⁻ y, w y ∂Measure.pi μ := by ring

end Rough

/-! ## 2. The common part of two densities -/

section CommonPart

/-- The common part of two densities misses at most `p` of the smaller mass, if every function
of the value with values in `[0, 1]` has nearly the same mean. -/
theorem le_min_add {α : Type*} [MeasurableSpace α] {ν : Measure α} {r r' : α → ℝ≥0∞}
    (hr : Measurable r) (hr' : Measurable r') {p : ℝ≥0∞} (h1 : ∫⁻ u, r u ∂ν ≤ 1)
    (h1' : ∫⁻ u, r' u ∂ν ≤ 1) (hle : ∫⁻ u, r u ∂ν ≤ ∫⁻ u, r' u ∂ν)
    (h : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
      (∫⁻ u, φ u * r u ∂ν) * ∫⁻ u, r' u ∂ν ≤ (∫⁻ u, φ u * r' u ∂ν) * ∫⁻ u, r u ∂ν +
        p * ((∫⁻ u, r u ∂ν) * ∫⁻ u, r' u ∂ν)) :
    ∫⁻ u, r u ∂ν ≤ (∫⁻ u, min (r u) (r' u) ∂ν) + p := by
  by_cases h0 : ∫⁻ u, r' u ∂ν = 0
  · exact (hle.trans_eq h0).trans (by simp)
  have ht : ∫⁻ u, r' u ∂ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1'
  have hS : MeasurableSet {u | r' u < r u} := measurableSet_lt hr' hr
  obtain ⟨φ, hφ⟩ : ∃ φ : α → ℝ≥0∞, φ = {u | r' u < r u}.indicator fun _ ↦ 1 := ⟨_, rfl⟩
  have hφm : Measurable φ := hφ ▸ measurable_const.indicator hS
  have hφ1 : ∀ u, r' u < r u → φ u = 1 := fun u hu ↦ by
    rw [hφ]
    exact Set.indicator_of_mem (show u ∈ {u | r' u < r u} from hu) _
  have hφ0 : ∀ u, ¬ r' u < r u → φ u = 0 := fun u hu ↦ by
    rw [hφ]
    exact Set.indicator_of_notMem (show u ∉ {u | r' u < r u} from hu) _
  have hφl : ∀ u, φ u ≤ 1 := fun u ↦ by
    by_cases hu : r' u < r u
    · rw [hφ1 u hu]
    · rw [hφ0 u hu]
      simp
  have h2 : ∫⁻ u, φ u * r u ∂ν ≤ (∫⁻ u, φ u * r' u ∂ν) + p := by
    refine (ENNReal.mul_le_mul_iff_left h0 ht).1 ((h φ hφm hφl).trans ?_)
    rw [add_mul]
    refine add_le_add (mul_le_mul' le_rfl hle) (mul_le_mul' le_rfl ?_)
    exact (mul_le_mul' h1 le_rfl).trans_eq (one_mul _)
  have e1 : ∫⁻ u, r u ∂ν = (∫⁻ u, φ u * r u ∂ν) + ∫⁻ u, (1 - φ u) * r u ∂ν := by
    refine Eq.trans ?_ (lintegral_add_left (μ := ν) (f := fun u ↦ φ u * r u) (hφm.mul hr)
      fun u ↦ (1 - φ u) * r u)
    refine lintegral_congr fun u ↦ ?_
    rw [← add_mul, add_tsub_cancel_of_le (hφl u), one_mul]
  have e2 : ∫⁻ u, min (r u) (r' u) ∂ν =
      (∫⁻ u, φ u * r' u ∂ν) + ∫⁻ u, (1 - φ u) * r u ∂ν := by
    refine Eq.trans ?_ (lintegral_add_left (μ := ν) (f := fun u ↦ φ u * r' u) (hφm.mul hr')
      fun u ↦ (1 - φ u) * r u)
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : r' u < r u
    · rw [hφ1 u hu, min_eq_right hu.le]
      simp
    · rw [hφ0 u hu, min_eq_left (not_lt.1 hu)]
      simp
  calc ∫⁻ u, r u ∂ν = (∫⁻ u, φ u * r u ∂ν) + ∫⁻ u, (1 - φ u) * r u ∂ν := e1
    _ ≤ ((∫⁻ u, φ u * r' u ∂ν) + p) + ∫⁻ u, (1 - φ u) * r u ∂ν := add_le_add h2 le_rfl
    _ = (∫⁻ u, min (r u) (r' u) ∂ν) + p := by
        rw [e2]
        ring

theorem min_le_min_add {α : Type*} [MeasurableSpace α] {ν : Measure α} {r r' : α → ℝ≥0∞}
    (hr : Measurable r) (hr' : Measurable r') {p : ℝ≥0∞} (h1 : ∫⁻ u, r u ∂ν ≤ 1)
    (h1' : ∫⁻ u, r' u ∂ν ≤ 1)
    (h : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
      (∫⁻ u, φ u * r u ∂ν) * ∫⁻ u, r' u ∂ν ≤ (∫⁻ u, φ u * r' u ∂ν) * ∫⁻ u, r u ∂ν +
        p * ((∫⁻ u, r u ∂ν) * ∫⁻ u, r' u ∂ν))
    (h' : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
      (∫⁻ u, φ u * r' u ∂ν) * ∫⁻ u, r u ∂ν ≤ (∫⁻ u, φ u * r u ∂ν) * ∫⁻ u, r' u ∂ν +
        p * ((∫⁻ u, r' u ∂ν) * ∫⁻ u, r u ∂ν)) :
    min (∫⁻ u, r u ∂ν) (∫⁻ u, r' u ∂ν) ≤ (∫⁻ u, min (r u) (r' u) ∂ν) + p := by
  rcases le_total (∫⁻ u, r u ∂ν) (∫⁻ u, r' u ∂ν) with hle | hle
  · rw [min_eq_left hle]
    exact le_min_add hr hr' h1 h1' hle h
  · rw [min_eq_right hle]
    refine (le_min_add hr' hr h1' h1 hle h').trans_eq ?_
    simp only [min_comm]

end CommonPart

/-! ## 3. The far field is integrated: the common part from one ball -/

section Mixture

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))

/-- The integral over the cells `U` of the function `φ` of the value at `c`, on the fields
that are clean on `B`, with all cells off `U` held. -/
def ballMean (U B : Finset δ) (c : δ) (v : (∀ i, X i) → ℝ≥0∞) (φ : X c → ℝ≥0∞) :
    (∀ i, X i) → ℝ≥0∞ :=
  ∫⋯∫⁻_U, (fun y ↦ flag (allClean cl B) y * (φ (y c) * v y)) ∂μ

variable {cl} [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype δ] in
theorem measurable_ballMean (hcl : ∀ j, MeasurableSet (cl j)) (U B : Finset δ) (c : δ)
    {v : (∀ i, X i) → ℝ≥0∞} (hv : Measurable v) {φ : X c → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (ballMean μ cl U B c v φ) :=
  ((measurable_flag (measurableSet_allClean hcl B)).mul
    ((hφ.comp (measurable_pi_apply c)).mul hv)).lmarginal μ

/-- The integral over all cells that are not known, in two steps. -/
theorem mass_eq_ballMean (hcl : ∀ j, MeasurableSet (cl j)) {v : (∀ i, X i) → ℝ≥0∞}
    (hv : Measurable v) {R Y B U : Finset δ} {c : δ} (hUR : U ⊆ Rᶜ)
    (hY : ReadOff Uᶜ (allClean cl (Y \ B))) {φ : X c → ℝ≥0∞} (hφ : Measurable φ)
    (x : ∀ i, X i) :
    mass μ cl (fun y ↦ φ (y c) * v y) R (Y ∪ B) x =
      (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y * ballMean μ cl U B c v φ y) ∂μ)
        x := by
  have hs : Rᶜ = (Rᶜ \ U) ∪ U := (Finset.sdiff_union_of_subset hUR).symm
  have hd : Disjoint (Rᶜ \ U) U := Finset.sdiff_disjoint
  have hYB : Y ∪ B = Y \ B ∪ B := (Finset.sdiff_union_self_eq_union).symm
  have hφv : Measurable fun y : ∀ i, X i ↦ φ (y c) * v y :=
    (hφ.comp (measurable_pi_apply c)).mul hv
  have hm : Measurable ((allClean cl (Y \ B ∪ B)).indicator fun y ↦ φ (y c) * v y) :=
    hφv.indicator (measurableSet_allClean hcl _)
  have hin : (∫⋯∫⁻_U, (allClean cl (Y \ B ∪ B)).indicator (fun y ↦ φ (y c) * v y) ∂μ) =
      fun y ↦ flag (allClean cl (Y \ B)) y * ballMean μ cl U B c v φ y := by
    ext z
    have hmf : Measurable fun y : ∀ i, X i ↦ flag (allClean cl B) y * (φ (y c) * v y) :=
      (measurable_flag (measurableSet_allClean hcl B)).mul hφv
    rw [mul_comm]
    refine Eq.trans (lmarginal_congr_on μ fun y hy ↦ ?_)
      (lmarginal_mul_const_on μ (g := fun _ ↦ flag (allClean cl (Y \ B)) z)
        (a := flag (allClean cl (Y \ B)) z) hmf fun _ _ ↦ rfl)
    rw [← flag_congr hY fun i hi ↦ hy i (Finset.mem_compl.1 hi)]
    by_cases h1 : y ∈ allClean cl (Y \ B)
    · by_cases h2 : y ∈ allClean cl B
      · rw [Set.indicator_of_mem (mem_allClean_union.2 ⟨h1, h2⟩), flag_of_mem h1, flag_of_mem h2,
          one_mul, mul_one]
      · rw [Set.indicator_of_notMem fun h ↦ h2 (mem_allClean_union.1 h).2, flag_of_notMem h2,
          zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem fun h ↦ h1 (mem_allClean_union.1 h).1, flag_of_notMem h1,
        mul_zero]
  have h1 : (∫⋯∫⁻_Rᶜ, (allClean cl (Y \ B ∪ B)).indicator (fun y ↦ φ (y c) * v y) ∂μ) =
      ∫⋯∫⁻_((Rᶜ \ U) ∪ U), (allClean cl (Y \ B ∪ B)).indicator (fun y ↦ φ (y c) * v y) ∂μ := by
    rw [← hs]
  change (∫⋯∫⁻_Rᶜ, (allClean cl (Y ∪ B)).indicator (fun y ↦ φ (y c) * v y) ∂μ) x = _
  rw [hYB, h1, lmarginal_union μ _ hm hd, hin]

omit [Fintype δ] [∀ i, IsProbabilityMeasure (μ i)] in
/-- One comparison on a fibre, integrated. -/
theorem fibre_le {s : Finset δ} {e F G : (∀ i, X i) → ℝ≥0∞} (he : Measurable e)
    (hF : Measurable F) (hG : Measurable G) {a b p : ℝ≥0∞} {x : ∀ i, X i}
    (h : ∀ z : ∀ i, X i, (∀ i ∉ s, z i = x i) → F z * a ≤ G z * b + p * (G z * a)) :
    (∫⋯∫⁻_s, (fun y ↦ e y * F y) ∂μ) x * a ≤
      (∫⋯∫⁻_s, (fun y ↦ e y * G y) ∂μ) x * b +
        p * ((∫⋯∫⁻_s, (fun y ↦ e y * G y) ∂μ) x * a) := by
  have hF' : Measurable fun y ↦ e y * F y := he.mul hF
  have hG' : Measurable fun y ↦ e y * G y := he.mul hG
  calc (∫⋯∫⁻_s, (fun y ↦ e y * F y) ∂μ) x * a
      = (∫⋯∫⁻_s, (fun y ↦ e y * F y * a) ∂μ) x :=
        (lmarginal_mul_const_on μ (g := fun _ ↦ a) (a := a) hF' fun _ _ ↦ rfl).symm
    _ ≤ (∫⋯∫⁻_s, (fun y ↦ e y * G y * (b + p * a)) ∂μ) x :=
        lmarginal_mono_on μ fun z hz ↦ by
          calc e z * F z * a = e z * (F z * a) := by ring
            _ ≤ e z * (G z * b + p * (G z * a)) := mul_le_mul' le_rfl (h z hz)
            _ = e z * G z * (b + p * a) := by ring
    _ = (∫⋯∫⁻_s, (fun y ↦ e y * G y) ∂μ) x * (b + p * a) :=
        lmarginal_mul_const_on μ (g := fun _ ↦ b + p * a) (a := b + p * a) hG' fun _ _ ↦ rfl
    _ = _ := by ring

/-- The integral of a function of the value at `c` against the density of this value. -/
theorem lintegral_mul_mass (hcl : ∀ j, MeasurableSet (cl j)) {v : (∀ i, X i) → ℝ≥0∞}
    (hv : Measurable v) {R Z : Finset δ} {c : δ} (hc : c ∉ R) {φ : X c → ℝ≥0∞}
    (hφ : Measurable φ) (x : ∀ i, X i) :
    ∫⁻ u, φ u * mass μ cl v (insert c R) Z (update x c u) ∂μ c =
      mass μ cl (fun y ↦ φ (y c) * v y) R Z x := by
  have hφv : Measurable fun y : ∀ i, X i ↦ φ (y c) * v y :=
    (hφ.comp (measurable_pi_apply c)).mul hv
  have hd : insert c R \ R = {c} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · exact absurd h h2
    · intro h
      rw [h]
      exact ⟨Or.inl rfl, hc⟩
  have h1 : ∀ u, φ u * mass μ cl v (insert c R) Z (update x c u) =
      mass μ cl (fun y ↦ φ (y c) * v y) (insert c R) Z (update x c u) := by
    intro u
    rw [mul_comm]
    refine Eq.symm (Eq.trans (lmarginal_congr_on μ fun y hy ↦ ?_)
      (lmarginal_mul_const_on μ (g := fun _ ↦ φ u) (a := φ u)
        (hv.indicator (measurableSet_allClean hcl Z)) fun _ _ ↦ rfl))
    have hyc : y c = u := by
      rw [hy c (by simp)]
      simp
    by_cases h : y ∈ allClean cl Z
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hyc, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  calc ∫⁻ u, φ u * mass μ cl v (insert c R) Z (update x c u) ∂μ c
      = ∫⁻ u, mass μ cl (fun y ↦ φ (y c) * v y) (insert c R) Z (update x c u) ∂μ c :=
        lintegral_congr h1
    _ = (∫⋯∫⁻_{c}, mass μ cl (fun y ↦ φ (y c) * v y) (insert c R) Z ∂μ) x :=
        (congrFun (lmarginal_singleton _ c) x).symm
    _ = mass μ cl (fun y ↦ φ (y c) * v y) R Z x := by
        rw [← hd]
        exact mass_tower μ hcl hφv (Finset.subset_insert c R) Z x

/-- THE RULE `near` OF A PLAN FROM ONE BALL. If the comparison of the means of the value at `c`
holds for the integrals over the cells `U` with any values off `U` that agree with what is
known, it holds given what is known. -/
theorem near_of_ball (hcl : ∀ j, MeasurableSet (cl j)) {w w' : (∀ i, X i) → ℝ≥0∞}
    (hw : Weight w) (hw' : Weight w') {R Y B U : Finset δ} {c : δ} (hc : c ∉ R) (hUR : U ⊆ Rᶜ)
    (hY : ReadOff Uᶜ (allClean cl (Y \ B))) {x x' : ∀ i, X i} {p : ℝ≥0∞}
    (hD : mass μ cl w R Y x ≠ 0) (hD' : mass μ cl w' R Y x' ≠ 0)
    (h : ∀ z z' : ∀ i, X i, (∀ i ∈ R, z i = x i) → (∀ i ∈ R, z' i = x' i) →
      ∀ φ : X c → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
      ballMean μ cl U B c w φ z * ballMean μ cl U B c w' (fun _ ↦ 1) z' ≤
          ballMean μ cl U B c w' φ z' * ballMean μ cl U B c w (fun _ ↦ 1) z +
            p * (ballMean μ cl U B c w (fun _ ↦ 1) z * ballMean μ cl U B c w' (fun _ ↦ 1) z') ∧
        ballMean μ cl U B c w' φ z' * ballMean μ cl U B c w (fun _ ↦ 1) z ≤
          ballMean μ cl U B c w φ z * ballMean μ cl U B c w' (fun _ ↦ 1) z' +
            p * (ballMean μ cl U B c w' (fun _ ↦ 1) z' *
              ballMean μ cl U B c w (fun _ ↦ 1) z)) :
    min (mass μ cl w R (Y ∪ B) x / mass μ cl w R Y x)
      (mass μ cl w' R (Y ∪ B) x' / mass μ cl w' R Y x') ≤
        (∫⁻ u, common μ cl w w' R Y B c x x' u ∂μ c) + p := by
  have hone : ∀ v : (∀ i, X i) → ℝ≥0∞, (fun y : ∀ i, X i ↦ (fun _ : X c ↦ (1 : ℝ≥0∞)) (y c) *
      v y) = v := fun v ↦ by
    ext y
    exact one_mul _
  have he : Measurable (flag (allClean cl (Y \ B))) :=
    measurable_flag (measurableSet_allClean hcl _)
  have hoff : ∀ {x z : ∀ i, X i}, (∀ i ∉ Rᶜ \ U, z i = x i) → ∀ i ∈ R, z i = x i := by
    intro x z hz i hi
    refine hz i fun h2 ↦ ?_
    exact (Finset.mem_compl.1 (Finset.mem_sdiff.1 h2).1) hi
  -- the density of the value at `c`
  have hrate : ∀ (v : (∀ i, X i) → ℝ≥0∞), Measurable v → ∀ (z : ∀ i, X i),
      mass μ cl v R Y z ≠ 0 → ∀ φ : X c → ℝ≥0∞, Measurable φ →
      ∫⁻ u, φ u * rate μ cl v R Y B c z u ∂μ c =
        mass μ cl (fun y ↦ φ (y c) * v y) R (Y ∪ B) z * (mass μ cl v R Y z)⁻¹ := by
    intro v hv z hz φ hφ
    rw [← lintegral_mul_mass μ hcl hv hc hφ z,
      ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hz)]
    refine lintegral_congr fun u ↦ ?_
    rw [rate, div_eq_mul_inv, mul_assoc]
  have hrate1 : ∀ (v : (∀ i, X i) → ℝ≥0∞), Measurable v → ∀ (z : ∀ i, X i),
      mass μ cl v R Y z ≠ 0 → ∫⁻ u, rate μ cl v R Y B c z u ∂μ c =
        mass μ cl v R (Y ∪ B) z * (mass μ cl v R Y z)⁻¹ := by
    intro v hv z hz
    exact (lintegral_congr fun u ↦ (one_mul _).symm).trans
      ((hrate v hv z hz (fun _ ↦ 1) measurable_const).trans
        (congrArg (fun g ↦ mass μ cl g R (Y ∪ B) z * (mass μ cl v R Y z)⁻¹) (hone v)))
  have hle1 : ∀ (v : (∀ i, X i) → ℝ≥0∞), Weight v → ∀ (z : ∀ i, X i),
      mass μ cl v R Y z ≠ 0 → ∫⁻ u, rate μ cl v R Y B c z u ∂μ c ≤ 1 := by
    intro v hv z hz
    rw [hrate1 v hv.measurable z hz, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, ← mass_flag_mul]
    exact mass_mono μ (fun y ↦ (mul_le_mul' (flag_le_one _ y) le_rfl).trans_eq (one_mul _)) _ _ _
  -- the comparison given what is known
  have hN : ∀ (v v' : (∀ i, X i) → ℝ≥0∞), Measurable v → Measurable v' → ∀ z₀ z₀' : ∀ i, X i,
      ∀ φ : X c → ℝ≥0∞, Measurable φ →
      (∀ z z' : ∀ i, X i, (∀ i ∈ R, z i = z₀ i) → (∀ i ∈ R, z' i = z₀' i) →
        ballMean μ cl U B c v φ z * ballMean μ cl U B c v' (fun _ ↦ 1) z' ≤
          ballMean μ cl U B c v' φ z' * ballMean μ cl U B c v (fun _ ↦ 1) z +
            p * (ballMean μ cl U B c v (fun _ ↦ 1) z *
              ballMean μ cl U B c v' (fun _ ↦ 1) z')) →
      mass μ cl (fun y ↦ φ (y c) * v y) R (Y ∪ B) z₀ * mass μ cl v' R (Y ∪ B) z₀' ≤
        mass μ cl (fun y ↦ φ (y c) * v' y) R (Y ∪ B) z₀' * mass μ cl v R (Y ∪ B) z₀ +
          p * (mass μ cl v R (Y ∪ B) z₀ * mass μ cl v' R (Y ∪ B) z₀') := by
    intro v v' hv hv' z₀ z₀' φ hφ hz
    have e1 := (congrArg (fun g ↦ mass μ cl g R (Y ∪ B) z₀) (hone v).symm).trans
      (mass_eq_ballMean (cl := cl) (c := c) μ hcl hv hUR hY (φ := fun _ ↦ 1)
        measurable_const z₀)
    have e1' := (congrArg (fun g ↦ mass μ cl g R (Y ∪ B) z₀') (hone v').symm).trans
      (mass_eq_ballMean (cl := cl) (c := c) μ hcl hv' hUR hY (φ := fun _ ↦ 1)
        measurable_const z₀')
    have mv := measurable_ballMean μ hcl U B c hv hφ
    have mv' := measurable_ballMean μ hcl U B c hv' hφ
    have m1 := measurable_ballMean μ hcl U B c hv (φ := fun _ ↦ 1) measurable_const
    have m1' := measurable_ballMean μ hcl U B c hv' (φ := fun _ ↦ 1) measurable_const
    rw [e1, e1', mass_eq_ballMean (cl := cl) μ hcl hv hUR hY hφ z₀,
      mass_eq_ballMean (cl := cl) μ hcl hv' hUR hY hφ z₀']
    obtain ⟨A, hA⟩ : ∃ A, (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
      ballMean μ cl U B c v φ y) ∂μ) z₀ = A := ⟨_, rfl⟩
    obtain ⟨A₁, hA₁⟩ : ∃ A, (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
      ballMean μ cl U B c v (fun _ ↦ 1) y) ∂μ) z₀ = A := ⟨_, rfl⟩
    have h1 : ∀ z' : ∀ i, X i, (∀ i ∈ R, z' i = z₀' i) →
        A * ballMean μ cl U B c v' (fun _ ↦ 1) z' ≤
          A₁ * ballMean μ cl U B c v' φ z' +
            p * (A₁ * ballMean μ cl U B c v' (fun _ ↦ 1) z') := by
      intro z' hz'
      rw [← hA, ← hA₁]
      refine fibre_le μ he mv m1 fun z hz1 ↦ ?_
      refine (hz z z' (hoff hz1) hz').trans_eq ?_
      ring
    rw [hA, hA₁]
    have h2 : (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
        ballMean μ cl U B c v' (fun _ ↦ 1) y) ∂μ) z₀' * A ≤
        (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
          (ballMean μ cl U B c v' φ y + p * ballMean μ cl U B c v' (fun _ ↦ 1) y)) ∂μ) z₀' *
            A₁ := by
      have m2 : Measurable fun y ↦ flag (allClean cl (Y \ B)) y *
          ballMean μ cl U B c v' (fun _ ↦ 1) y := he.mul m1'
      have m3 : Measurable fun y ↦ flag (allClean cl (Y \ B)) y *
          (ballMean μ cl U B c v' φ y + p * ballMean μ cl U B c v' (fun _ ↦ 1) y) :=
        he.mul (mv'.add (measurable_const.mul m1'))
      rw [← lmarginal_mul_const_on μ (g := fun _ ↦ A) (a := A) m2 fun _ _ ↦ rfl,
        ← lmarginal_mul_const_on μ (g := fun _ ↦ A₁) (a := A₁) m3 fun _ _ ↦ rfl]
      refine lmarginal_mono_on μ fun z' hz' ↦ ?_
      calc flag (allClean cl (Y \ B)) z' * ballMean μ cl U B c v' (fun _ ↦ 1) z' * A
          = flag (allClean cl (Y \ B)) z' * (A * ballMean μ cl U B c v' (fun _ ↦ 1) z') := by ring
        _ ≤ flag (allClean cl (Y \ B)) z' * (A₁ * ballMean μ cl U B c v' φ z' +
              p * (A₁ * ballMean μ cl U B c v' (fun _ ↦ 1) z')) :=
            mul_le_mul' le_rfl (h1 z' (hoff hz'))
        _ = _ := by ring
    have h3 : (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
          (ballMean μ cl U B c v' φ y + p * ballMean μ cl U B c v' (fun _ ↦ 1) y)) ∂μ) z₀' =
        (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
          ballMean μ cl U B c v' φ y) ∂μ) z₀' +
        (∫⋯∫⁻_(Rᶜ \ U), (fun y ↦ flag (allClean cl (Y \ B)) y *
          ballMean μ cl U B c v' (fun _ ↦ 1) y) ∂μ) z₀' * p := by
      have m2 : Measurable fun y ↦ flag (allClean cl (Y \ B)) y *
          ballMean μ cl U B c v' (fun _ ↦ 1) y := he.mul m1'
      have m4 : Measurable fun y ↦ flag (allClean cl (Y \ B)) y *
          ballMean μ cl U B c v' φ y := he.mul mv'
      rw [← lmarginal_mul_const_on μ (g := fun _ ↦ p) (a := p) m2 fun _ _ ↦ rfl,
        ← lmarginal_add_on μ m4]
      refine lmarginal_congr_on μ fun z _ ↦ ?_
      ring
    rw [h3] at h2
    calc A * _ = _ * A := mul_comm _ _
      _ ≤ _ := h2
      _ = _ := by ring
  have hr := measurable_rate μ hcl hw.measurable R Y B c x
  have hr' := measurable_rate μ hcl hw'.measurable R Y B c x'
  have hfin : ∀ φ : X c → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
      ((∫⁻ u, φ u * rate μ cl w R Y B c x u ∂μ c) * ∫⁻ u, rate μ cl w' R Y B c x' u ∂μ c ≤
        (∫⁻ u, φ u * rate μ cl w' R Y B c x' u ∂μ c) * ∫⁻ u, rate μ cl w R Y B c x u ∂μ c +
          p * ((∫⁻ u, rate μ cl w R Y B c x u ∂μ c) *
            ∫⁻ u, rate μ cl w' R Y B c x' u ∂μ c)) ∧
      ((∫⁻ u, φ u * rate μ cl w' R Y B c x' u ∂μ c) * ∫⁻ u, rate μ cl w R Y B c x u ∂μ c ≤
        (∫⁻ u, φ u * rate μ cl w R Y B c x u ∂μ c) * ∫⁻ u, rate μ cl w' R Y B c x' u ∂μ c +
          p * ((∫⁻ u, rate μ cl w' R Y B c x' u ∂μ c) *
            ∫⁻ u, rate μ cl w R Y B c x u ∂μ c)) := by
    intro φ hφ hφ1
    have k1 := hN w w' hw.measurable hw'.measurable x x' φ hφ
      fun z z' hz hz' ↦ (h z z' hz hz' φ hφ hφ1).1
    have k2 := hN w' w hw'.measurable hw.measurable x' x φ hφ
      fun z' z hz' hz ↦ (h z z' hz hz' φ hφ hφ1).2
    rw [hrate w hw.measurable x hD φ hφ, hrate w' hw'.measurable x' hD' φ hφ,
      hrate1 w hw.measurable x hD, hrate1 w' hw'.measurable x' hD']
    constructor
    · refine le_trans (le_of_eq ?_) ((mul_le_mul' k1 (le_refl
        ((mass μ cl w R Y x)⁻¹ * (mass μ cl w' R Y x')⁻¹))).trans_eq ?_)
      · ring
      · ring
    · refine le_trans (le_of_eq ?_) ((mul_le_mul' k2 (le_refl
        ((mass μ cl w R Y x)⁻¹ * (mass μ cl w' R Y x')⁻¹))).trans_eq ?_)
      · ring
      · ring
  have hmain := min_le_min_add hr hr' (hle1 w hw x hD) (hle1 w' hw' x' hD')
    (fun φ hφ hφ1 ↦ (hfin φ hφ hφ1).1) fun φ hφ hφ1 ↦ (hfin φ hφ hφ1).2
  rw [hrate1 w hw.measurable x hD, hrate1 w' hw'.measurable x' hD', ← div_eq_mul_inv,
    ← div_eq_mul_inv] at hmain
  exact hmain

end Mixture

/-! ## 4. Where the draws stop: the two sides are independent -/

section Split

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {cl : δ → Set (∀ i, X i)}

omit [Fintype δ] in
/-- Two functions, each of which reads one of two sets of cells, are integrated separately. -/
theorem lmarginal_union_mul {s t : Finset δ} (hst : Disjoint s t) {g h : (∀ i, X i) → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h)
    (hgt : ∀ y z : ∀ i, X i, (∀ i ∉ t, y i = z i) → g y = g z)
    (hhs : ∀ y z : ∀ i, X i, (∀ i ∉ s, y i = z i) → h y = h z) (x : ∀ i, X i) :
    (∫⋯∫⁻_(s ∪ t), (fun y ↦ g y * h y) ∂μ) x = (∫⋯∫⁻_s, g ∂μ) x * (∫⋯∫⁻_t, h ∂μ) x := by
  have h1 : (∫⋯∫⁻_t, (fun y ↦ g y * h y) ∂μ) = fun y ↦ g y * (∫⋯∫⁻_t, h ∂μ) y := by
    ext y
    rw [mul_comm]
    refine Eq.trans (lmarginal_congr_on μ fun z hz ↦ ?_)
      (lmarginal_mul_const_on μ (g := fun _ ↦ g y) (a := g y) hh fun _ _ ↦ rfl)
    rw [hgt z y hz, mul_comm]
  rw [lmarginal_union μ (fun y ↦ g y * h y) (hg.mul hh) hst, h1]
  refine lmarginal_mul_const_on μ hg fun y hy ↦ ?_
  refine lintegral_congr fun z ↦ hhs _ _ fun i hi ↦ ?_
  by_cases hit : i ∈ t
  · simp [updateFinset, hit]
  · rw [updateFinset_off y z hit, updateFinset_off x z hit, hy i hi]

omit [Fintype δ] [∀ i, IsProbabilityMeasure (μ i)] in
/-- An integral reads only the cells that its function reads. -/
theorem lmarginal_congr_read {s : Finset δ} {g : (∀ i, X i) → ℝ≥0∞} {T : Finset δ}
    (hg : ∀ y z : ∀ i, X i, (∀ i ∈ T, y i = z i) → g y = g z) {x x' : ∀ i, X i}
    (h : ∀ i ∈ T, i ∉ s → x i = x' i) : (∫⋯∫⁻_s, g ∂μ) x = (∫⋯∫⁻_s, g ∂μ) x' := by
  refine lintegral_congr fun z ↦ hg _ _ fun i hi ↦ ?_
  by_cases his : i ∈ s
  · simp [updateFinset, his]
  · rw [updateFinset_off x z his, updateFinset_off x' z his, h i hi his]

/-- WHERE THE DRAWS STOP. The cells that are not known form two sets `s` and `t`; no factor
and no clean set reads both. A factor that reads `s` is the same in the two weights, and the
known values it reads are equal. Then a function that reads no cell of `t` has the same
conditional mean in both laws. -/
theorem given_eq_of_split {A : Type*} [Fintype A] {φ φ' : A → (∀ i, X i) → ℝ≥0∞}
    {rd : A → Finset δ} {nr : δ → Finset δ} (hφm : ∀ a, Measurable (φ a))
    (hφm' : ∀ a, Measurable (φ' a))
    (hφ : ∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → φ a y = φ a z)
    (hφ' : ∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → φ' a y = φ' a z)
    (hcl : ∀ j, MeasurableSet (cl j)) (hnr : ∀ j, ReadOff (nr j) (cl j)) {k : Known δ}
    {s t : Finset δ} (hst : Disjoint s t) (hu : k.seenᶜ = s ∪ t) {x x' : ∀ i, X i}
    (h1 : ∀ a, (∃ i ∈ rd a, i ∈ s) →
      φ a = φ' a ∧ ∀ i ∈ rd a, i ∉ t ∧ (i ∈ k.seen → x i = x' i))
    (h2 : ∀ j ∈ k.noted, (∃ i ∈ nr j, i ∈ s) → ∀ i ∈ nr j, i ∉ t ∧ (i ∈ k.seen → x i = x' i))
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (h3 : ∀ i ∈ rf, i ∉ t ∧ (i ∈ k.seen → x i = x' i))
    (hfin : mass μ cl (fun y ↦ ∏ a, φ a y) k.seen k.noted x ≠ ∞)
    (hfin' : mass μ cl (fun y ↦ ∏ a, φ' a y) k.seen k.noted x' ≠ ∞)
    (hL : Live μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) k x x') :
    given μ cl (fun y ↦ f y * ∏ a, φ a y) (fun y ↦ ∏ a, φ a y) k x =
      given μ cl (fun y ↦ f y * ∏ a, φ' a y) (fun y ↦ ∏ a, φ' a y) k x' := by
  classical
  -- the factors and the clean sets that read `s`
  obtain ⟨P, hP⟩ : ∃ P : A → Prop, P = fun a ↦ ∃ i ∈ rd a, i ∈ s := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : δ → Prop, Q = fun j ↦ ∃ i ∈ nr j, i ∈ s := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (∀ i, X i) → ℝ≥0∞, g = fun y ↦ flag (allClean cl (k.noted.filter Q)) y *
    ∏ a ∈ Finset.univ.filter P, φ a y := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (measurable_flag (measurableSet_allClean hcl _)).mul
      (Finset.measurable_prod _ fun a _ ↦ hφm a)
  have hhm : ∀ ψ : A → (∀ i, X i) → ℝ≥0∞, (∀ a, Measurable (ψ a)) →
      Measurable fun y ↦ flag (allClean cl (k.noted.filter fun j ↦ ¬ Q j)) y *
        ∏ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), ψ a y := fun ψ hψ ↦
    (measurable_flag (measurableSet_allClean hcl _)).mul
      (Finset.measurable_prod _ fun a _ ↦ hψ a)
  -- the cells that `g` reads
  obtain ⟨T, hT⟩ : ∃ T : Finset δ, T = Finset.univ.filter fun i ↦
    i ∉ t ∧ (i ∈ k.seen → x i = x' i) := ⟨_, rfl⟩
  have hTmem : ∀ i, i ∈ T ↔ i ∉ t ∧ (i ∈ k.seen → x i = x' i) := fun i ↦ by
    rw [hT]
    simp
  have hallc : ∀ (Z : Finset δ) (y z : ∀ i, X i), (∀ j ∈ Z, ∀ i ∈ nr j, y i = z i) →
      flag (allClean cl Z) y = flag (allClean cl Z) z := by
    intro Z y z h
    have h' : ∀ (y z : ∀ i, X i), (∀ j ∈ Z, ∀ i ∈ nr j, y i = z i) →
        y ∈ allClean cl Z → z ∈ allClean cl Z :=
      fun y z h hy j hj ↦ hnr j y z (h j hj) (hy j hj)
    by_cases hy : y ∈ allClean cl Z
    · rw [flag_of_mem hy, flag_of_mem (h' y z h hy)]
    · rw [flag_of_notMem hy, flag_of_notMem fun hz ↦
        hy (h' z y (fun j hj i hi ↦ (h j hj i hi).symm) hz)]
  have hgT : ∀ y z : ∀ i, X i, (∀ i ∈ T, y i = z i) → g y = g z := by
    intro y z h
    rw [hg]
    refine congrArg₂ (· * ·) (hallc _ y z fun j hj i hi ↦ ?_)
      (Finset.prod_congr rfl fun a ha ↦ hφ a y z fun i hi ↦ ?_)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      rw [hQ] at hj2
      exact h i ((hTmem i).2 (h2 j hj1 hj2 i hi))
    · have ha2 := (Finset.mem_filter.1 ha).2
      rw [hP] at ha2
      exact h i ((hTmem i).2 ((h1 a ha2).2 i hi))
  have hfT : ∀ y z : ∀ i, X i, (∀ i ∈ T, y i = z i) → f y = f z := fun y z h ↦
    hfr y z fun i hi ↦ h i ((hTmem i).2 (h3 i hi))
  have hTt : ∀ i ∈ T, i ∉ t := fun i hi ↦ ((hTmem i).1 hi).1
  have hgs : ∀ i ∈ T, i ∉ s → x i = x' i := by
    intro i hi his
    refine ((hTmem i).1 hi).2 ?_
    by_contra h
    have h4 : i ∈ k.seenᶜ := Finset.mem_compl.2 h
    rw [hu] at h4
    rcases Finset.mem_union.1 h4 with h5 | h5
    · exact his h5
    · exact hTt i hi h5
  -- the other factors do not read `s`
  have hhs : ∀ ψ : A → (∀ i, X i) → ℝ≥0∞,
      (∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → ψ a y = ψ a z) →
      ∀ y z : ∀ i, X i, (∀ i ∉ s, y i = z i) →
        flag (allClean cl (k.noted.filter fun j ↦ ¬ Q j)) y *
          ∏ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), ψ a y =
        flag (allClean cl (k.noted.filter fun j ↦ ¬ Q j)) z *
          ∏ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), ψ a z := by
    intro ψ hψ y z h
    refine congrArg₂ (· * ·) (hallc _ y z fun j hj i hi ↦ ?_)
      (Finset.prod_congr rfl fun a ha ↦ hψ a y z fun i hi ↦ ?_)
    · refine h i fun his ↦ (Finset.mem_filter.1 hj).2 ?_
      rw [hQ]
      exact ⟨i, hi, his⟩
    · refine h i fun his ↦ (Finset.mem_filter.1 ha).2 ?_
      rw [hP]
      exact ⟨i, hi, his⟩
  -- the two masses are products
  have hprod : ∀ (ψ : A → (∀ i, X i) → ℝ≥0∞), (∀ a, Measurable (ψ a)) →
      (∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → ψ a y = ψ a z) →
      (∀ a, P a → φ a = ψ a) → ∀ (e : (∀ i, X i) → ℝ≥0∞), Measurable e →
      (∀ y z : ∀ i, X i, (∀ i ∈ T, y i = z i) → e y = e z) → ∀ z : ∀ i, X i,
      mass μ cl (fun y ↦ e y * ∏ a, ψ a y) k.seen k.noted z =
        (∫⋯∫⁻_s, (fun y ↦ e y * g y) ∂μ) z *
          (∫⋯∫⁻_t, (fun y ↦ flag (allClean cl (k.noted.filter fun j ↦ ¬ Q j)) y *
            ∏ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), ψ a y) ∂μ) z := by
    intro ψ hψm hψ hPψ e hem he z
    refine Eq.trans ?_ (lmarginal_union_mul (μ := μ) (g := fun y ↦ e y * g y) hst (hem.mul hgm)
      (hhm ψ hψm) (fun y z h ↦ congrArg₂ (· * ·) (he y z fun i hi ↦ h i (hTt i hi))
        (hgT y z fun i hi ↦ h i (hTt i hi))) (hhs ψ hψ) z)
    rw [← hu]
    refine lmarginal_congr_on μ fun y _ ↦ ?_
    have e1 : ∏ a, ψ a y = (∏ a ∈ Finset.univ.filter P, φ a y) *
        ∏ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), ψ a y := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P fun a ↦ ψ a y]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a ha ↦ ?_) rfl
      rw [hPψ a (Finset.mem_filter.1 ha).2]
    have e2 : (allClean cl k.noted).indicator (fun y ↦ e y * ∏ a, ψ a y) y =
        flag (allClean cl (k.noted.filter Q)) y *
          flag (allClean cl (k.noted.filter fun j ↦ ¬ Q j)) y * (e y * ∏ a, ψ a y) := by
      by_cases hy : y ∈ allClean cl k.noted
      · rw [Set.indicator_of_mem hy, flag_of_mem (show y ∈ allClean cl (k.noted.filter Q) from
          fun j hj ↦ hy j (Finset.mem_filter.1 hj).1), flag_of_mem
          (show y ∈ allClean cl (k.noted.filter fun j ↦ ¬ Q j) from
          fun j hj ↦ hy j (Finset.mem_filter.1 hj).1), one_mul, one_mul]
      · rw [Set.indicator_of_notMem hy]
        by_cases hq : y ∈ allClean cl (k.noted.filter Q)
        · have hq' : y ∉ allClean cl (k.noted.filter fun j ↦ ¬ Q j) := fun hq' ↦
            hy fun j hj ↦ by
              by_cases hQj : Q j
              · exact hq j (Finset.mem_filter.2 ⟨hj, hQj⟩)
              · exact hq' j (Finset.mem_filter.2 ⟨hj, hQj⟩)
          rw [flag_of_notMem hq', mul_zero, zero_mul]
        · rw [flag_of_notMem hq, zero_mul, zero_mul]
    rw [e2, e1, hg]
    ring
  have hPφ' : ∀ a, P a → φ a = φ' a := fun a ha ↦ by
    rw [hP] at ha
    exact (h1 a ha).1
  have hone : ∀ v : (∀ i, X i) → ℝ≥0∞, (fun y ↦ (1 : ℝ≥0∞) * v y) = v := fun v ↦ by
    ext y
    exact one_mul _
  -- the ratio does not read the second factor
  have hratio : ∀ (ψ : A → (∀ i, X i) → ℝ≥0∞), (∀ a, Measurable (ψ a)) →
      (∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → ψ a y = ψ a z) →
      (∀ a, P a → φ a = ψ a) → ∀ z : ∀ i, X i,
      mass μ cl (fun y ↦ ∏ a, ψ a y) k.seen k.noted z ≠ 0 →
      mass μ cl (fun y ↦ ∏ a, ψ a y) k.seen k.noted z ≠ ∞ →
      given μ cl (fun y ↦ f y * ∏ a, ψ a y) (fun y ↦ ∏ a, ψ a y) k z =
        (∫⋯∫⁻_s, (fun y ↦ f y * g y) ∂μ) z / (∫⋯∫⁻_s, (fun y ↦ 1 * g y) ∂μ) z := by
    intro ψ hψm hψ hPψ z hz0 hzt
    have k1 := hprod ψ hψm hψ hPψ f hf hfT z
    have k2 := hprod ψ hψm hψ hPψ (fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl) z
    rw [hone fun y ↦ ∏ a, ψ a y] at k2
    rw [given, k1, k2]
    rw [k2] at hz0 hzt
    refine ENNReal.mul_div_mul_right _ _ (fun h ↦ hz0 (by rw [h, mul_zero])) fun h ↦ hzt ?_
    rw [h]
    exact ENNReal.mul_top fun h0 ↦ hz0 (by rw [h0, zero_mul])
  rw [hratio φ hφm hφ (fun _ _ ↦ rfl) x hL.1 hfin, hratio φ' hφm' hφ' hPφ' x' hL.2 hfin']
  have r1 : (∫⋯∫⁻_s, (fun y ↦ f y * g y) ∂μ) x = (∫⋯∫⁻_s, (fun y ↦ f y * g y) ∂μ) x' :=
    lmarginal_congr_read (T := T)
      (fun y z h ↦ congrArg₂ (· * ·) (hfT y z h) (hgT y z h)) hgs
  have r2 : (∫⋯∫⁻_s, (fun y ↦ 1 * g y) ∂μ) x = (∫⋯∫⁻_s, (fun y ↦ 1 * g y) ∂μ) x' :=
    lmarginal_congr_read (T := T) (fun y z h ↦ congrArg (1 * ·) (hgT y z h)) hgs
  rw [r1, r2]

end Split

end

end Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
