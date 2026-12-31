/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D

/-!
# The exchange across a clean layer with numbers of each level

Namespace `Aperanton.ExchangeWithNumbersOfEachLevel4D`.

## What it binds

The cells of many levels of root 2948, two laws over two fields that differ only far away (`Pair`),
and the two inputs of root 2950 in one ball of a cell: rough places are rare at every outside, and
the far field is forgotten. In root 2950 one number `θ`, one count `K` of the finer cells in a cell
and one count `N` of the cells within one step serve for all levels. Here the chance `q i` of a
rough ball, the loss `p i` of one ball, the counts `K i`, `N i` and the bound `θ i` belong to the
level `i` (`RareAt`, `ForgetsAt`).

## What it proves

1. ROUGH BALLS WITH A NUMBER FOR EACH CELL (`rough_le_prod`, `rough_family_prod`): all balls of a
   set of cells that lie apart are rough with a chance of at most the product of the numbers of the
   cells.
2. A CERTIFICATE WITH A NUMBER FOR EACH CELL (`certOf`, `step_certOf_le`, `one_le_certOf`,
   `certOf_start_le`): a number that no draw raises, that is at least one where all cells of a set
   have failed, and that is at most the product of the numbers `θ a` of the set at the start.
3. THE EXCHANGE FROM A PLAN (`mean_le_of_plan_prod`): the two means of a function with values
   between zero and one differ by at most the sum over a family of sets of the products of `4 θ a`.
4. THE NUMBER OF LEVELS IS GONE, AND EACH LEVEL HAS ITS OWN NUMBERS (`sum_trees_prod_le`,
   `sum_chains_prod_le`, `sum_family_prod_le`): if `4 K i N (i + 1) t (i + 1) ^ 2 ≤ t i` at every
   level, the sum over the trees of a mark of the level `i` is at most `2 t i`, whatever the number
   of finer levels.
5. THE EXCHANGE (`exchange_levels`, `exchange_levels_both`): if `p i` and `q i` are at most
   `θ i ^ 3`, `θ i ≤ 1`, and `16 K i N (i + 1) θ (i + 1) ^ 2 ≤ θ i` at every level, the means of a
   function that reads cells next to `A` differ by at most `J (8 θ 0) (8 N 0 θ 0) ^ n`: only the
   numbers of the coarsest level enter.

## The use

Along the continuum limit the coupling of the finest level grows without a bound while that of the
coarsest one stays. A ball in which the far field is forgotten up to a power of the coupling has a
radius that grows with the logarithm of this coupling, and so do the counts. With one set of
numbers for all levels the condition then fails for a long ladder; with the numbers of each level
it is a condition between two neighbouring levels.

## The proof

The cells are revealed level by level as in root 2950. A mark of a finer level appears on a coarser
surface only by two marks of the finer level, so its weight is a square: this gains more than the
counts of the finer level cost, and the sum closes at each level with the numbers of this level.
The three parts of a certificate (the draws that failed, the rough balls of the one law and those
of the other) cover the set, so the cube of the smallest of the three is at most the product of the
three, which is a cube.

## The row

Root 2950 is the case of constant functions (`rareAt_const`, `forgetsAt_const`). The geometry of
root 2948 is used as it stands: its spacing `ell i` may hold the radius of the level `i`.

## The constants at the values the hypotheses force

With `θ i = 1 / κ i`, the coupling of the level `i`, the condition is
`16 K i N (i + 1) κ i ≤ κ (i + 1) ^ 2`: for couplings that change by less than a factor two from
level to level, `32 K i N (i + 1) ≤ κ (i + 1)`, a power of a logarithm against the coupling itself.

## The controls

`K i N (i + 1) θ (i + 1) ^ 2` far above `θ i`: the marks of a finer level multiply faster than they
are paid, and the statement on the trees fails. The forged claim leaves this condition out and the
kernel refuses it.

## The field it works towards

The class of every level of a ladder of block steps of any depth: the exchange with a rate that
reads the level itself.

## The names it supplies

`rough_le_prod`; `slots`; `certOf`; `costs`; `measurable_certOf`; `NearAt`; `step_slots_le`;
`step_certOf_le`; `step_costs_le`; `one_le_certOf`; `certOf_start_le`; `mean_le_of_plan_prod`;
`sum_joins_prod_le`; `sum_insert_prod_le`; `sum_trees_prod_le`; `sum_chains_prod_le`;
`sum_family_prod_le`; `RareAt`; `ForgetsAt`; `rareAt_const`; `forgetsAt_const`; `forgets_top`;
`RareAt.mono`; `ForgetsAt.mono`; `nearAt_next`; `rough_family_prod`; `exchange_levels`;
`exchange_levels_both`.

## The domain of the statements

Any finite set of cells with the geometry `Sits` of root 2948, any probability measures as free
laws, any number of levels, all functions `p`, `q`, `θ` with values in `[0, ∞]`.
-/

set_option autoImplicit false

namespace Aperanton.ExchangeWithNumbersOfEachLevel4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D

noncomputable section

/-! ## 1. Rough balls with a number for each cell -/

section Rough

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {cl : δ → Set (∀ i, X i)}

/-- If the ball of `c` is rough, given all cells off `Z c`, with a chance of at most `q c`, and
the events of the other cells are read off these cells, all cells of `F` are rough with a chance
of at most the product of the numbers `q c`. The cell with the largest `lev` is taken first. -/
theorem rough_le_prod (hcl : ∀ j, MeasurableSet (cl j)) {w : (∀ i, X i) → ℝ≥0∞} (hw : Weight w)
    {ball low : δ → Finset δ} (Z : δ → Finset δ) (lev : δ → ℕ) {q : δ → ℝ≥0∞} :
    ∀ (n : ℕ) (F : Finset δ), F.card = n →
      (∀ c ∈ F, ∀ x, x ∈ allClean cl (low c) →
        (∫⋯∫⁻_(Z c), (allClean cl (ball c))ᶜ.indicator w ∂μ) x ≤
          q c * (∫⋯∫⁻_(Z c), w ∂μ) x) →
      (∀ c ∈ F, ReadOff (Z c)ᶜ (allClean cl (low c))) →
      (∀ c ∈ F, ∀ a ∈ F, a ≠ c → lev a ≤ lev c →
        ReadOff (Z c)ᶜ (allClean cl (ball a)) ∧ ReadOff (Z c)ᶜ (allClean cl (low a))) →
      ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
        (∏ c ∈ F, q c) * ∫⁻ y, w y ∂Measure.pi μ := by
  intro n
  induction n with
  | zero =>
    intro F hF _ _ _
    rw [Finset.card_eq_zero.1 hF, Finset.prod_empty, one_mul]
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
        ∫⁻ y, (roughOn cl ball low (F.erase c)).indicator w y * q c ∂Measure.pi μ := by
      refine lintegral_le_of_lmarginal_le (Z c) (hm F) ((hm (F.erase c)).mul_const (q c))
        fun x ↦ ?_
      by_cases hx : x ∈ roughOn cl ball low (F.erase c) ∧ x ∈ allClean cl (low c)
      · calc (∫⋯∫⁻_(Z c), (roughOn cl ball low F).indicator w ∂μ) x
            ≤ (∫⋯∫⁻_(Z c), (allClean cl (ball c))ᶜ.indicator w ∂μ) x :=
              lmarginal_mono_on μ fun y _ ↦ by
                by_cases hy : y ∈ roughOn cl ball low F
                · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
                    (show y ∈ (allClean cl (ball c))ᶜ from (hy c hc).1)]
                · rw [Set.indicator_of_notMem hy]
                  simp
          _ ≤ q c * (∫⋯∫⁻_(Z c), w ∂μ) x := hA c hc x hx.2
          _ = (∫⋯∫⁻_(Z c), (fun y ↦ w y * q c) ∂μ) x := by
              rw [mul_comm]
              exact (lmarginal_mul_const_on μ (g := fun _ ↦ q c) (a := q c) hw.measurable
                fun _ _ ↦ rfl).symm
          _ = (∫⋯∫⁻_(Z c), (fun y ↦ (roughOn cl ball low (F.erase c)).indicator w y * q c) ∂μ)
                x := lmarginal_congr_on μ fun y hy ↦ by
              rw [Set.indicator_of_mem (hread x y (fun i hi ↦
                (hy i (Finset.mem_compl.1 hi)).symm) hx.1)]
      · refine le_trans (le_of_eq ?_) (show (0 : ℝ≥0∞) ≤ _ by simp)
        refine (lmarginal_congr_on μ (g := fun _ ↦ 0) fun y hy ↦
          Set.indicator_of_notMem (fun h ↦ hx ⟨?_, ?_⟩) _).trans (lmarginal_const_prob μ (Z c) 0 x)
        · exact hread y x (fun i hi ↦ hy i (Finset.mem_compl.1 hi)) fun a ha ↦ h a (hsub a ha)
        · exact hlow c hc y x (fun i hi ↦ hy i (Finset.mem_compl.1 hi)) (h c hc).2
    calc ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ
        ≤ ∫⁻ y, (roughOn cl ball low (F.erase c)).indicator w y * q c ∂Measure.pi μ := h2
      _ = (∫⁻ y, (roughOn cl ball low (F.erase c)).indicator w y ∂Measure.pi μ) * q c :=
          lintegral_mul_const (q c) (hm _)
      _ ≤ ((∏ a ∈ F.erase c, q a) * ∫⁻ y, w y ∂Measure.pi μ) * q c := mul_le_mul' h1 le_rfl
      _ = (∏ a ∈ F, q a) * ∫⁻ y, w y ∂Measure.pi μ := by
          rw [← Finset.mul_prod_erase F q hc]
          ring

end Rough

/-! ## 2. The certificates with a number for each cell -/

section Certificates

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))

/-- The certificate that the cells `S` all fail with clean balls in both fields, with the number
`p a` for a cell `a` that is not seen. -/
def slots (ball : δ → Finset δ) (p : δ → ℝ≥0∞) (S : Finset δ) (k : Known δ) (x x' : ∀ i, X i) :
    ℝ≥0∞ :=
  ∏ a ∈ S, slot cl ball (p a) k x x' a

/-- The certificate that the cells `S` fail with clean balls, that the first field is not clean
on the balls of `F` and the second not on those of `F'`: the smallest of three numbers. -/
def certOf (w w' : (∀ i, X i) → ℝ≥0∞) (ball low : δ → Finset δ) (p : δ → ℝ≥0∞)
    (S F F' : Finset δ) (k : Known δ) (x x' : ∀ i, X i) : ℝ≥0∞ :=
  min (slots cl ball p S k x x') (min (given μ cl ((roughOn cl ball low F).indicator w) w k x)
    (given μ cl ((roughOn cl ball low F').indicator w') w' k x'))

/-- The sum of the certificates over a family of sets and over the kinds of their failures. -/
def costs (w w' : (∀ i, X i) → ℝ≥0∞) (ball low : δ → Finset δ) (p : δ → ℝ≥0∞)
    (Fam : Finset (Finset δ)) (k : Known δ) (x x' : ∀ i, X i) : ℝ≥0∞ :=
  ∑ S ∈ Fam, ∑ q ∈ S.powerset ×ˢ S.powerset,
    certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x'

variable {μ cl} {w w' : (∀ i, X i) → ℝ≥0∞} {ball low : δ → Finset δ} {p : δ → ℝ≥0∞}
  [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_certOf (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    (S F F' : Finset δ) (k : Known δ) :
    Measurable (uncurry (certOf μ cl w w' ball low p S F F' k)) := by
  have h1 : Measurable fun q : (∀ i, X i) × (∀ i, X i) ↦ slots cl ball p S k q.1 q.2 :=
    Finset.measurable_prod S fun a _ ↦ measurable_slot hcl k a
  have h2 : Measurable (given μ cl ((roughOn cl ball low F).indicator w) w k) :=
    measurable_given hcl (hw.measurable.indicator (measurableSet_roughOn hcl F)) hw k
  have h3 : Measurable (given μ cl ((roughOn cl ball low F').indicator w') w' k) :=
    measurable_given hcl (hw'.measurable.indicator (measurableSet_roughOn hcl F')) hw' k
  exact h1.min ((h2.comp measurable_fst).min (h3.comp measurable_snd))

variable {next : Known δ → Option δ} {I : Known δ → (∀ i, X i) → (∀ i, X i) → Prop}

/-- THE RULE FOR ONE DRAW: the common part of the densities at the cell `c` misses at most `p c`. -/
def NearAt (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i)) (w w' : (∀ i, X i) → ℝ≥0∞)
    (ball : δ → Finset δ) (p : δ → ℝ≥0∞) (k : Known δ) (x x' : ∀ i, X i) (c : δ) : Prop :=
  min (mass μ cl w k.seen (k.noted ∪ ball c) x / mass μ cl w k.seen k.noted x)
    (mass μ cl w' k.seen (k.noted ∪ ball c) x' / mass μ cl w' k.seen k.noted x') ≤
      (∫⁻ u, common μ cl w w' k.seen k.noted (ball c) c x x' u ∂μ c) + p c

/-- The factors of the cells of `S` are not raised by a draw at `c`, which costs `p c` if `c`
belongs to `S`. -/
theorem step_slots_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    {p₀ : ℝ≥0∞} (H : Plan μ cl w w' ball next I p₀) (S : Finset δ) {k : Known δ}
    {x x' : ∀ i, X i} {c : δ} (hI : I k x x') (hL : Live μ cl w w' k x x')
    (hk : next k = some c) (hn : NearAt μ cl w w' ball p k x x' c) :
    step μ cl w w' k.seen k.noted (ball c) c (slots cl ball p S (k.same (ball c) c))
      (slots cl ball p S (k.fail (ball c) c)) x x' ≤ slots cl ball p S k x x' := by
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
  · obtain ⟨b, hb⟩ : ∃ b, ∏ a ∈ S.erase c, slot cl ball (p a) k x x' a = b := ⟨_, rfl⟩
    have hslot : slot cl ball (p c) k x x' c = p c := by
      unfold slot
      rw [ite_eq_right hcf, ite_eq_right hP.fresh]
    have hk0 : slots cl ball p S k x x' = p c * b := by
      rw [slots, ← Finset.mul_prod_erase S _ hc, hslot, hb]
    rw [hk0]
    refine (step_mono_on μ (Φ' := fun _ _ ↦ 0)
      (Ψ' := fun y y' ↦ flag (allClean cl (ball c)) y * (flag (allClean cl (ball c)) y' * b))
      (fun u _ _ ↦ ?_) (fun y y' hy hy' _ _ ↦ ?_)).trans
      (step_clean_le μ hcl hw hw' hP hL.1 hL.2 hn b)
    · have h0 : slot cl ball (p c) (k.same (ball c) c) (update x c u) (update x' c u) c = 0 := by
        have h1 : c ∉ (k.same (ball c) c).failed := hcf
        have h2 : c ∈ (k.same (ball c) c).seen := Finset.mem_insert_self _ _
        unfold slot
        rw [ite_eq_right h1, ite_eq_left h2]
      unfold slots
      exact le_of_eq (Finset.prod_eq_zero (f := fun a ↦ slot cl ball (p a) (k.same (ball c) c)
        (update x c u) (update x' c u) a) hc h0)
    · have h1 : c ∈ (k.fail (ball c) c).failed := List.mem_cons_self
      have h2 : slot cl ball (p c) (k.fail (ball c) c) y y' c =
          flag (allClean cl (ball c)) y * flag (allClean cl (ball c)) y' := by
        unfold slot
        rw [ite_eq_left h1]
      rw [slots, ← Finset.mul_prod_erase S _ hc, h2, ← mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [← hb]
      refine Finset.prod_le_prod fun a ha ↦ slot_le Finset.subset_union_left
        (List.mem_cons_of_mem _) (fun h ↦ ?_) (hr a) (hoff hy) (hoff hy')
      exact (List.mem_cons.1 h).resolve_left (Finset.ne_of_mem_erase ha)
  · refine (step_mono_on μ (Φ' := fun _ _ ↦ slots cl ball p S k x x')
      (Ψ' := fun _ _ ↦ slots cl ball p S k x x') (fun u _ _ ↦ ?_)
      (fun y y' hy hy' _ _ ↦ ?_)).trans (step_const_le μ hcl hw hw' hP hL.1 hL.2 _)
    · exact Finset.prod_le_prod fun a _ ↦ slot_le (Finset.subset_insert _ _) id id (hr a)
        (hup x u) (hup x' u)
    · refine Finset.prod_le_prod fun a ha ↦ slot_le Finset.subset_union_left
        (List.mem_cons_of_mem _) (fun h ↦ ?_) (hr a) (hoff hy) (hoff hy')
      refine (List.mem_cons.1 h).resolve_left fun h2 ↦ hc ?_
      rw [← h2]
      exact ha

/-- A certificate is not raised by a draw. -/
theorem step_certOf_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    {p₀ : ℝ≥0∞} (H : Plan μ cl w w' ball next I p₀) (S F F' : Finset δ) {k : Known δ}
    {x x' : ∀ i, X i} {c : δ} (hI : I k x x') (hL : Live μ cl w w' k x x')
    (hk : next k = some c) (hn : NearAt μ cl w w' ball p k x x' c) :
    step μ cl w w' k.seen k.noted (ball c) c
      (certOf μ cl w w' ball low p S F F' (k.same (ball c) c))
      (certOf μ cl w w' ball low p S F F' (k.fail (ball c) c)) x x' ≤
    certOf μ cl w w' ball low p S F F' k x x' := by
  have hP := H.place k x x' c hI hk
  have hv : ∀ (F : Finset δ) {w : (∀ i, X i) → ℝ≥0∞}, Weight w →
      Measurable ((roughOn cl ball low F).indicator w) :=
    fun F _ h ↦ h.measurable.indicator (measurableSet_roughOn hcl F)
  have hvw : ∀ (F : Finset δ) (w : (∀ i, X i) → ℝ≥0∞) (y : ∀ i, X i),
      (roughOn cl ball low F).indicator w y ≤ w y :=
    fun F w y ↦ Set.indicator_le_self _ _ y
  refine le_min ?_ (le_min ?_ ?_)
  · exact (step_mono_on μ (fun _ _ _ ↦ min_le_left _ _) fun _ _ _ _ _ _ ↦
      min_le_left _ _).trans (step_slots_le hcl hw hw' H S hI hL hk hn)
  · exact (step_mono_on μ (fun _ _ _ ↦ (min_le_right _ _).trans (min_le_left _ _))
      fun _ _ _ _ _ _ ↦ (min_le_right _ _).trans (min_le_left _ _)).trans
      (step_first μ hcl hw hw' (hv F hw) (hvw F w) hP hL.1 hL.2).le
  · exact (step_mono_on μ (fun _ _ _ ↦ (min_le_right _ _).trans (min_le_right _ _))
      fun _ _ _ _ _ _ ↦ (min_le_right _ _).trans (min_le_right _ _)).trans
      (step_second μ hcl hw hw' (hv F' hw') (hvw F' w') hP hL.1 hL.2).le

theorem step_costs_le (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    {p₀ : ℝ≥0∞} (H : Plan μ cl w w' ball next I p₀) (Fam : Finset (Finset δ)) {k : Known δ}
    {x x' : ∀ i, X i} {c : δ} (hI : I k x x') (hL : Live μ cl w w' k x x')
    (hk : next k = some c) (hn : NearAt μ cl w w' ball p k x x' c) :
    step μ cl w w' k.seen k.noted (ball c) c
      (costs μ cl w w' ball low p Fam (k.same (ball c) c))
      (costs μ cl w w' ball low p Fam (k.fail (ball c) c)) x x' ≤
    costs μ cl w w' ball low p Fam k x x' := by
  have hP := H.place k x x' c hI hk
  have hm1 : ∀ (K : Known δ) (S : Finset δ), Measurable (uncurry fun (y y' : ∀ i, X i) ↦
      ∑ q ∈ S.powerset ×ˢ S.powerset,
        certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 K y y') := by
    intro K S
    have h := Finset.measurable_sum (S.powerset ×ˢ S.powerset)
      fun q (_ : q ∈ S.powerset ×ˢ S.powerset) ↦
        measurable_certOf (μ := μ) (ball := ball) (low := low) (p := p) hcl hw hw'
          (S \ (q.1 ∪ q.2)) q.1 q.2 K
    exact h
  refine step_sum_le hcl hw hw' hP hL.1 hL.2 Fam (fun S ↦ hm1 _ S) (fun S ↦ hm1 _ S) fun S ↦ ?_
  exact step_sum_le hcl hw hw' hP hL.1 hL.2 (S.powerset ×ˢ S.powerset)
    (fun q ↦ measurable_certOf hcl hw hw' _ _ _ _) (fun q ↦ measurable_certOf hcl hw hw' _ _ _ _)
    fun q ↦ step_certOf_le hcl hw hw' H _ _ _ hI hL hk hn

/-- Where all cells of `S` have failed, one of the certificates of `S` is at least one. -/
theorem one_le_certOf (hw : Weight w) (hw' : Weight w')
    {k : Known δ} {x x' : ∀ i, X i} (hL : Live μ cl w w' k x x') {S : Finset δ}
    (hS : ∀ a ∈ S, a ∈ k.failed) (hball : ∀ a ∈ S, ReadOff k.seen (allClean cl (ball a)))
    (hlow : ∀ a ∈ S, x ∈ allClean cl (low a) ∧ x' ∈ allClean cl (low a) ∧
      ReadOff k.seen (allClean cl (low a))) :
    ∃ F ⊆ S, ∃ F' ⊆ S, 1 ≤ certOf μ cl w w' ball low p (S \ (F ∪ F')) F F' k x x' := by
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

/-- AT THE START a certificate of `S` is at most the product of the numbers `θ a` of its cells:
the cube of the smallest of three numbers is at most their product, and the three sets cover
`S`. -/
theorem certOf_start_le {q θ : δ → ℝ≥0∞} (hθ : ∀ a, θ a ≤ 1) (hp : ∀ a, p a ≤ θ a ^ 3)
    (hqθ : ∀ a, q a ≤ θ a ^ 3) {S F F' : Finset δ} (hF : F ⊆ S) (hF' : F' ⊆ S) (x x' : ∀ i, X i)
    (hq : ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
      (∏ a ∈ F, q a) * ∫⁻ y, w y ∂Measure.pi μ)
    (hq' : ∫⁻ y, (roughOn cl ball low F').indicator w' y ∂Measure.pi μ ≤
      (∏ a ∈ F', q a) * ∫⁻ y, w' y ∂Measure.pi μ) :
    certOf μ cl w w' ball low p (S \ (F ∪ F')) F F' ⟨∅, ∅, []⟩ x x' ≤ ∏ a ∈ S, θ a := by
  obtain ⟨m, hm⟩ : ∃ m, certOf μ cl w w' ball low p (S \ (F ∪ F')) F F' ⟨∅, ∅, []⟩ x x' = m :=
    ⟨_, rfl⟩
  have h1 : m ≤ ∏ a ∈ S \ (F ∪ F'), θ a ^ 3 := by
    rw [← hm]
    refine (min_le_left _ _).trans ?_
    refine Finset.prod_le_prod fun a _ ↦ ?_
    have h2 : slot cl ball (p a) ⟨∅, ∅, []⟩ x x' a = p a := by simp [slot]
    rw [h2]
    exact hp a
  have h2 : m ≤ ∏ a ∈ F, θ a ^ 3 := by
    rw [← hm]
    refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
    refine le_trans (ENNReal.div_le_of_le_mul ?_) (Finset.prod_le_prod fun a _ ↦ hqθ a)
    rw [mass_empty, mass_empty]
    exact hq
  have h3 : m ≤ ∏ a ∈ F', θ a ^ 3 := by
    rw [← hm]
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
    refine le_trans (ENNReal.div_le_of_le_mul ?_) (Finset.prod_le_prod fun a _ ↦ hqθ a)
    rw [mass_empty, mass_empty]
    exact hq'
  have h4 : ∀ a, θ a ^ 3 ≤ 1 := fun a ↦ pow_le_one' (hθ a) 3
  have h5 : (∏ a ∈ F, θ a ^ 3) * ∏ a ∈ F', θ a ^ 3 ≤ ∏ a ∈ F ∪ F', θ a ^ 3 := by
    rw [← Finset.prod_union_inter]
    calc (∏ a ∈ F ∪ F', θ a ^ 3) * ∏ a ∈ F ∩ F', θ a ^ 3
        ≤ (∏ a ∈ F ∪ F', θ a ^ 3) * 1 :=
          mul_le_mul' le_rfl (Finset.prod_le_one fun a _ ↦ h4 a)
      _ = ∏ a ∈ F ∪ F', θ a ^ 3 := mul_one _
  have h6 : m ^ 3 ≤ (∏ a ∈ S, θ a) ^ 3 := by
    calc m ^ 3 = m * (m * m) := by ring
      _ ≤ (∏ a ∈ S \ (F ∪ F'), θ a ^ 3) * ((∏ a ∈ F, θ a ^ 3) * ∏ a ∈ F', θ a ^ 3) :=
          mul_le_mul' h1 (mul_le_mul' h2 h3)
      _ ≤ (∏ a ∈ S \ (F ∪ F'), θ a ^ 3) * ∏ a ∈ F ∪ F', θ a ^ 3 := mul_le_mul' le_rfl h5
      _ = ∏ a ∈ S, θ a ^ 3 := Finset.prod_sdiff (Finset.union_subset hF hF')
      _ = (∏ a ∈ S, θ a) ^ 3 := Finset.prod_pow _ _ _
  rw [hm]
  exact (ENNReal.pow_le_pow_left_iff three_ne_zero).1 h6

/-- THE EXCHANGE FROM A PLAN, WITH A NUMBER FOR EACH CELL. If the draws of a plan stop only where
the conditional means of `f` agree or where all cells of a set of the family `Fam` have failed,
the two means of `f` differ by at most the sum over the family of the products of the numbers
`4 θ a`. -/
theorem mean_le_of_plan_prod (hcl : ∀ j, MeasurableSet (cl j)) (hw : Weight w) (hw' : Weight w')
    {p₀ : ℝ≥0∞} (H : Plan μ cl w w' ball next I p₀)
    (hnear : ∀ k x x' c, I k x x' → next k = some c → Live μ cl w w' k x x' →
      NearAt μ cl w w' ball p k x x' c)
    (hlow : ∀ k x x', I k x x' → ∀ a ∈ k.failed, x ∈ allClean cl (low a) ∧
      x' ∈ allClean cl (low a) ∧ ReadOff k.seen (allClean cl (low a)))
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1)
    {Fam : Finset (Finset δ)}
    (hstop : ∀ k x x', I k x x' → Live μ cl w w' k x x' → next k = none →
      given μ cl (fun y ↦ f y * w y) w k x ≤ given μ cl (fun y ↦ f y * w' y) w' k x' ∨
        ∃ S ∈ Fam, ∀ a ∈ S, a ∈ k.failed)
    {q θ : δ → ℝ≥0∞} (hθ : ∀ a, θ a ≤ 1) (hp : ∀ a, p a ≤ θ a ^ 3) (hqθ : ∀ a, q a ≤ θ a ^ 3)
    (hq : ∀ S ∈ Fam, ∀ F ⊆ S, ∫⁻ y, (roughOn cl ball low F).indicator w y ∂Measure.pi μ ≤
      (∏ a ∈ F, q a) * ∫⁻ y, w y ∂Measure.pi μ)
    (hq' : ∀ S ∈ Fam, ∀ F ⊆ S, ∫⁻ y, (roughOn cl ball low F).indicator w' y ∂Measure.pi μ ≤
      (∏ a ∈ F, q a) * ∫⁻ y, w' y ∂Measure.pi μ)
    {x x' : ∀ i, X i} (hI : I ⟨∅, ∅, []⟩ x x') (h0 : ∫⁻ y, w y ∂Measure.pi μ ≠ 0)
    (h0' : ∫⁻ y, w' y ∂Measure.pi μ ≠ 0) :
    (∫⁻ y, f y * w y ∂Measure.pi μ) / (∫⁻ y, w y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * w' y ∂Measure.pi μ) / (∫⁻ y, w' y ∂Measure.pi μ) +
        ∑ S ∈ Fam, ∏ a ∈ S, 4 * θ a := by
  have hvw : ∀ y, f y * w y ≤ w y := fun y ↦
    (mul_le_mul' (hf1 y) le_rfl).trans_eq (one_mul _)
  have hstop' : ∀ k x x', I k x x' → Live μ cl w w' k x x' → next k = none →
      given μ cl (fun y ↦ f y * w y) w k x ≤ given μ cl (fun y ↦ f y * w' y) w' k x' +
        costs μ cl w w' ball low p Fam k x x' := by
    intro k x x' hI hL hk
    rcases hstop k x x' hI hL hk with h | ⟨S, hS, hSf⟩
    · exact h.trans le_self_add
    · obtain ⟨F, hF, F', hF', h1⟩ := one_le_certOf (p := p) (ball := ball) (low := low) hw hw' hL
        hSf (fun a ha ↦ (H.old k x x' hI a (hSf a ha)).2) fun a ha ↦ hlow k x x' hI a (hSf a ha)
      have h2 : certOf μ cl w w' ball low p (S \ (F ∪ F')) F F' k x x' ≤
          ∑ q ∈ S.powerset ×ˢ S.powerset,
            certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x' :=
        Finset.single_le_sum
          (f := fun q : Finset δ × Finset δ ↦
            certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x')
          (fun _ _ ↦ by simp) (a := (F, F'))
          (Finset.mem_product.2 ⟨Finset.mem_powerset.2 hF, Finset.mem_powerset.2 hF'⟩)
      have h3 : ∑ q ∈ S.powerset ×ˢ S.powerset,
            certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x' ≤
          costs μ cl w w' ball low p Fam k x x' :=
        Finset.single_le_sum
          (f := fun S : Finset δ ↦ ∑ q ∈ S.powerset ×ˢ S.powerset,
            certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 k x x')
          (fun _ _ ↦ by simp) hS
      exact (((ratio_le_one μ hvw _ _ x).trans h1).trans (h2.trans h3)).trans le_add_self
  have h := given_le_add hcl hw hw' H hf hf1 hstop'
    (fun k x x' c hI hL hk ↦ step_costs_le hcl hw hw' H Fam hI hL hk (hnear k x x' c hI hk hL)) _
    ⟨∅, ∅, []⟩ x x' le_rfl hI
    ⟨by rw [mass_empty]; exact h0, by rw [mass_empty]; exact h0'⟩
  rw [given, given, mass_empty, mass_empty, mass_empty, mass_empty] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun S hS ↦ ?_))
  calc ∑ q ∈ S.powerset ×ˢ S.powerset,
        certOf μ cl w w' ball low p (S \ (q.1 ∪ q.2)) q.1 q.2 ⟨∅, ∅, []⟩ x x'
      ≤ ∑ _q ∈ S.powerset ×ˢ S.powerset, ∏ a ∈ S, θ a :=
        Finset.sum_le_sum fun r hr ↦ by
          have h1 := Finset.mem_product.1 hr
          exact certOf_start_le hθ hp hqθ (Finset.mem_powerset.1 h1.1) (Finset.mem_powerset.1 h1.2)
            x x' (hq S hS _ (Finset.mem_powerset.1 h1.1))
            (hq' S hS _ (Finset.mem_powerset.1 h1.2))
    _ = ∏ a ∈ S, 4 * θ a := by
        have h1 : (((2 ^ S.card * 2 ^ S.card : ℕ)) : ℝ≥0∞) = 4 ^ S.card := by
          rw [← mul_pow]
          push_cast
          norm_num
        rw [Finset.sum_const, Finset.card_product, Finset.card_powerset, nsmul_eq_mul, h1,
          Finset.prod_mul_distrib, Finset.prod_const]

end Certificates

/-! ## 3. Trees and chains with a number for each level -/

section Trees

variable {δ : Type*} [DecidableEq δ]

theorem sum_joins_prod_le (P P' : Finset (Finset δ)) (t : δ → ℝ≥0∞) :
    ∑ U ∈ joins P P', ∏ a ∈ U, t a ≤ (∑ S ∈ P, ∏ a ∈ S, t a) * ∑ S ∈ P', ∏ a ∈ S, t a := by
  rw [Finset.sum_mul]
  refine (sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (sum_biUnion_le _ _ _).trans ?_
  calc ∑ S' ∈ P'.filter fun S' ↦ Disjoint S S', ∑ U ∈ {S ∪ S'}, ∏ a ∈ U, t a
      = ∑ S' ∈ P'.filter fun S' ↦ Disjoint S S', (∏ a ∈ S, t a) * ∏ a ∈ S', t a :=
        Finset.sum_congr rfl fun S' hS' ↦ by
          rw [Finset.sum_singleton, Finset.prod_union (Finset.mem_filter.1 hS').2]
    _ ≤ ∑ S' ∈ P', (∏ a ∈ S, t a) * ∏ a ∈ S', t a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by simp

theorem sum_insert_prod_le (S : Finset δ) (F : Finset (Finset δ)) (t : δ → ℝ≥0∞) :
    ∑ U ∈ insert S F, ∏ a ∈ U, t a ≤ (∏ a ∈ S, t a) + ∑ U ∈ F, ∏ a ∈ U, t a := by
  by_cases h : S ∈ F
  · rw [Finset.insert_eq_of_mem h]
    exact le_add_self
  · rw [Finset.sum_insert h]

variable [Fintype δ] [PseudoMetricSpace δ] {C : Cells δ}

/-- THE NUMBER OF LEVELS IS GONE, AND EACH LEVEL HAS ITS OWN NUMBERS: a cell of the level `i` has at
most `K i` cells of the next level within one spacing and at most `N i` cells of its own level
within one step. If `4 K i N (i + 1) t (i + 1) ^ 2 ≤ t i`, the sum over the trees of a mark of the
level `i` is at most `2 t i`, whatever the number `n` of finer levels. -/
theorem sum_trees_prod_le {K N : ℕ → ℕ} (hK : ∀ m, (C.kids m).card ≤ K (C.lev m))
    (hN : ∀ x, (C.mates x).card ≤ N (C.lev x)) {t : ℕ → ℝ≥0∞}
    (ht : ∀ i, 4 * K i * N (i + 1) * t (i + 1) ^ 2 ≤ t i) :
    ∀ (n : ℕ) (m : δ), ∑ U ∈ C.trees n m, ∏ a ∈ U, t (C.lev a) ≤ 2 * t (C.lev m) := by
  have h0 : ∀ i, t i ≤ 2 * t i := fun i ↦ by
    rw [two_mul]
    exact le_self_add
  intro n
  induction n with
  | zero =>
    intro m
    have h1 : ∑ U ∈ C.trees 0 m, ∏ a ∈ U, t (C.lev a) = t (C.lev m) := by simp [trees]
    rw [h1]
    exact h0 _
  | succ n ih =>
    intro m
    obtain ⟨i, hi⟩ : ∃ i, C.lev m = i := ⟨_, rfl⟩
    have hx : ∀ x ∈ C.kids m, C.lev x = i + 1 := fun x hx ↦ by
      rw [(mem_kids.1 hx).1, hi]
    have h1 : ∑ U ∈ (C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
        joins (C.trees n x) (C.trees n y), ∏ a ∈ U, t (C.lev a) ≤ t i := by
      calc ∑ U ∈ (C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
            joins (C.trees n x) (C.trees n y), ∏ a ∈ U, t (C.lev a)
          ≤ ∑ x ∈ C.kids m, ∑ y ∈ C.mates x,
              ∑ U ∈ joins (C.trees n x) (C.trees n y), ∏ a ∈ U, t (C.lev a) :=
            (sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun x _ ↦ sum_biUnion_le _ _ _)
        _ ≤ ∑ x ∈ C.kids m, ∑ _y ∈ C.mates x, 2 * t (i + 1) * (2 * t (i + 1)) :=
            Finset.sum_le_sum fun x h2 ↦ Finset.sum_le_sum fun y h3 ↦ by
              have h4 := ih x
              have h5 := ih y
              rw [hx x h2] at h4
              rw [(mem_mates.1 h3).1, hx x h2] at h5
              exact (sum_joins_prod_le _ _ fun a ↦ t (C.lev a)).trans (mul_le_mul' h4 h5)
        _ ≤ ∑ _x ∈ C.kids m, N (i + 1) * (2 * t (i + 1) * (2 * t (i + 1))) := by
            refine Finset.sum_le_sum fun x h2 ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have h3 := hN x
            rw [hx x h2] at h3
            exact mul_le_mul' (Nat.cast_le.2 h3) le_rfl
        _ ≤ K i * (N (i + 1) * (2 * t (i + 1) * (2 * t (i + 1)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have h3 := hK m
            rw [hi] at h3
            exact mul_le_mul' (Nat.cast_le.2 h3) le_rfl
        _ = 4 * K i * N (i + 1) * t (i + 1) ^ 2 := by ring
        _ ≤ t i := ht i
    have h2 := sum_insert_prod_le {m} ((C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
      joins (C.trees n x) (C.trees n y)) fun a ↦ t (C.lev a)
    rw [Finset.prod_singleton] at h2
    rw [hi] at h2 ⊢
    calc ∑ U ∈ C.trees (n + 1) m, ∏ a ∈ U, t (C.lev a) ≤ t i + t i :=
          h2.trans (add_le_add le_rfl h1)
      _ = 2 * t i := (two_mul _).symm

/-- The sum over the chains of `n + 1` marks of the coarsest level reads the numbers of this level
alone. -/
theorem sum_chains_prod_le {K N : ℕ → ℕ} (hK : ∀ m, (C.kids m).card ≤ K (C.lev m))
    (hN : ∀ x, (C.mates x).card ≤ N (C.lev x)) {t : ℕ → ℝ≥0∞}
    (ht : ∀ i, 4 * K i * N (i + 1) * t (i + 1) ^ 2 ≤ t i) (T : ℕ) :
    ∀ (n : ℕ) (m : δ), ∑ U ∈ C.chains T n m, ∏ a ∈ U, t (C.lev a) ≤
      2 * t (C.lev m) * (N (C.lev m) * (2 * t (C.lev m))) ^ n := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [pow_zero, mul_one]
    exact sum_trees_prod_le hK hN ht T m
  | succ n ih =>
    intro m
    obtain ⟨i, hi⟩ : ∃ i, C.lev m = i := ⟨_, rfl⟩
    have h1 := sum_trees_prod_le hK hN ht T m
    have h2 := hN m
    rw [hi] at h1 h2 ⊢
    calc ∑ U ∈ C.chains T (n + 1) m, ∏ a ∈ U, t (C.lev a)
        ≤ ∑ y ∈ C.mates m, ∑ U ∈ joins (C.trees T m) (C.chains T n y), ∏ a ∈ U, t (C.lev a) :=
          sum_biUnion_le _ _ _
      _ ≤ ∑ _y ∈ C.mates m, 2 * t i * (2 * t i * (N i * (2 * t i)) ^ n) :=
          Finset.sum_le_sum fun y hy ↦ by
            have h3 := ih y
            rw [(mem_mates.1 hy).1, hi] at h3
            exact (sum_joins_prod_le _ _ fun a ↦ t (C.lev a)).trans (mul_le_mul' h1 h3)
      _ ≤ N i * (2 * t i * (2 * t i * (N i * (2 * t i)) ^ n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul' (Nat.cast_le.2 h2) le_rfl
      _ = 2 * t i * (N i * (2 * t i)) ^ (n + 1) := by ring

theorem sum_family_prod_le {K N : ℕ → ℕ} {J : ℕ} (hK : ∀ m, (C.kids m).card ≤ K (C.lev m))
    (hN : ∀ x, (C.mates x).card ≤ N (C.lev x))
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    {t : ℕ → ℝ≥0∞} (ht : ∀ i, 4 * K i * N (i + 1) * t (i + 1) ^ 2 ≤ t i) (T n : ℕ) :
    ∑ U ∈ C.family T n, ∏ a ∈ U, t (C.lev a) ≤ J * (2 * t 0 * (N 0 * (2 * t 0)) ^ n) := by
  calc ∑ U ∈ C.family T n, ∏ a ∈ U, t (C.lev a)
      ≤ ∑ m ∈ Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close,
          ∑ U ∈ C.chains T n m, ∏ a ∈ U, t (C.lev a) := sum_biUnion_le _ _ _
    _ ≤ ∑ _m ∈ Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close,
          2 * t 0 * (N 0 * (2 * t 0)) ^ n :=
        Finset.sum_le_sum fun m hm ↦ by
          have h1 := sum_chains_prod_le hK hN ht T n m
          rwa [(Finset.mem_filter.1 hm).2.1] at h1
    _ ≤ J * (2 * t 0 * (N 0 * (2 * t 0)) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (Nat.cast_le.2 hJ) le_rfl

end Trees

/-! ## 4. The two inputs with a number for each level -/

section Inputs

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- THE FIRST INPUT, WITH A NUMBER FOR EACH LEVEL. As in `RoughRare`; the ball of a cell of the
level `i` is not clean with a chance of at most `q i`. -/
def RareAt (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w : (∀ i, X i) → ℝ≥0∞) (q : ℕ → ℝ≥0∞) : Prop :=
  ∀ c, C.Free c → ∀ x ∈ allClean cl (C.low c),
    (∫⋯∫⁻_(C.zone c), (allClean cl (C.ball c))ᶜ.indicator w ∂μ) x ≤
      q (C.lev c) * (∫⋯∫⁻_(C.zone c), w ∂μ) x

/-- THE SECOND INPUT, WITH A NUMBER FOR EACH LEVEL. As in `Forgets`; the means at a cell of the
level `i` differ by at most `p i`. -/
def ForgetsAt (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w w' : (∀ i, X i) → ℝ≥0∞) (p : ℕ → ℝ≥0∞) : Prop :=
  ∀ c, C.Free c → ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x x' : ∀ i, X i,
    (∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i) →
      ∀ φ : X c → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
        ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w (fun _ ↦ 1) x ≠ 0 →
        ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' (fun _ ↦ 1) x' ≠ 0 →
          ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w φ x /
              ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w (fun _ ↦ 1) x ≤
            ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' φ x' /
              ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' (fun _ ↦ 1) x' +
                p (C.lev c)

variable {C : Cells δ} {T : ℕ} {μ : ∀ i, Measure (X i)} {cl : δ → Set (∀ i, X i)}
  {w w' : (∀ i, X i) → ℝ≥0∞}

/-- One number for all levels is the case of a constant function. -/
theorem rareAt_const {q : ℝ≥0∞} : RareAt C μ cl w (fun _ ↦ q) ↔ RoughRare C μ cl w q := Iff.rfl

theorem forgetsAt_const {p : ℝ≥0∞} :
    ForgetsAt C μ cl w w' (fun _ ↦ p) ↔ Forgets C μ cl w w' p := Iff.rfl

/-- With the number `∞` nothing is asked. -/
theorem forgets_top : Forgets C μ cl w w' ∞ := by
  intro c _ Q _ _ x x' _ φ _ _ _ _
  rw [add_top]
  exact le_top

theorem RareAt.mono {q q' : ℕ → ℝ≥0∞} (h : RareAt C μ cl w q) (hq : ∀ i, q i ≤ q' i) :
    RareAt C μ cl w q' := fun c hc x hx ↦
  (h c hc x hx).trans (mul_le_mul' (hq _) le_rfl)

theorem ForgetsAt.mono {p p' : ℕ → ℝ≥0∞} (h : ForgetsAt C μ cl w w' p) (hp : ∀ i, p i ≤ p' i) :
    ForgetsAt C μ cl w w' p' := fun c hc Q hQ hcQ x x' hx φ hφ hφ1 h0 h0' ↦
  (h c hc Q hQ hcQ x x' hx φ hφ hφ1 h0 h0').trans (add_le_add le_rfl (hp _))

variable [∀ i, IsProbabilityMeasure (μ i)] {p : ℕ → ℝ≥0∞}

/-- The rule of a draw at the next cell, from the second input at the level of this cell. -/
theorem nearAt_next (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) (hw' : Weight w')
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) (h2 : ForgetsAt C μ cl w w' p)
    (h2' : ForgetsAt C μ cl w' w p) {k : Known δ} {x x' : ∀ i, X i} {c : δ}
    (hI : Inv C cl k x x') (hN : IsNext C k c) (hL : Live μ cl w w' k x x') :
    NearAt μ cl w w' C.ball (fun a ↦ p (C.lev a)) k x x' c := by
  have hF := hN.free hC hAB
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.ball c ∩ k.seen := ⟨_, rfl⟩
  have hQm : ∀ i, i ∈ Q ↔ i ∈ C.ball c ∧ i ∈ k.seen := fun i ↦ by rw [hQ, Finset.mem_inter]
  have hU : C.ball c \ Q ∪ C.fine c ⊆ k.seenᶜ := by
    intro y hy
    rw [Finset.mem_compl]
    intro hs
    rcases Finset.mem_union.1 hy with h1 | h1
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
      exact h4 ((hQm y).2 ⟨h3, hs⟩)
    · obtain ⟨h3, h4⟩ := mem_fine.1 h1
      have h5 := hN.nothing_finer hI (Or.inl hs) h3
      linarith
  refine near_of_ball μ hcl hw hw' hN.fresh hU (fun y z hyz hy j hj ↦ hread j y z
    (fun i hi ↦ hyz i ?_) (hy j hj)) hL.1 hL.2 fun z z' hz hz' φ hφ hφ1 ↦ ?_
  · rw [Finset.mem_compl]
    intro hiU
    obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
    rcases mem_reads.1 hi with h1 | ⟨h1, h3⟩
    · rw [h1] at hiU
      rcases Finset.mem_union.1 hiU with h4 | h4
      · exact hj2 (Finset.mem_sdiff.1 h4).1
      · obtain ⟨h5, h6⟩ := mem_fine.1 h4
        have h7 := hN.nothing_finer hI (Or.inr hj1) h5
        linarith
    · have h4 : C.lev c ≤ C.lev i ∧ dist i c ≤ C.S * C.ell (C.lev c) := by
        rcases Finset.mem_union.1 hiU with h5 | h5
        · obtain ⟨h6, h7⟩ := mem_ball.1 (Finset.mem_sdiff.1 h5).1
          refine ⟨h6.ge, h7.trans ?_⟩
          exact mul_le_mul_of_nonneg_right hC.s_le b1.le
        · obtain ⟨h6, h7⟩ := mem_fine.1 h5
          exact ⟨h6.le, h7⟩
      have h5 : C.lev c < C.lev j := by omega
      have h6 := hN.nothing_finer hI (Or.inr hj1) h5
      obtain ⟨-, -, h7⟩ := hC.anti h5.le
      have h8 := dist_triangle j i c
      rw [dist_comm j i] at h8
      linarith
  · have h3 : ∀ i ∈ Q ∪ C.low c, z i = z' i ∧ z ∈ cl i ∧ z' ∈ cl i := by
      intro i hi
      have h4 : i ∈ k.seen ∧ x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i := by
        rcases Finset.mem_union.1 hi with h5 | h5
        · obtain ⟨h6, h7⟩ := (hQm i).1 h5
          exact ⟨h7, hN.ball_seen hC hT hI h6 h7⟩
        · exact hN.low_seen hC hT hI h5
      exact hI.stays hread h4.1 hz hz' h4.2
    have hQb : Q ⊆ C.ball c := fun i hi ↦ ((hQm i).1 hi).1
    have hcQ : c ∉ Q := fun h ↦ hN.fresh ((hQm c).1 h).2
    constructor
    · exact mul_le_of_div_le (ballMean_le_one μ _ _ c w hφ1 z) (ballMean_ne_top μ _ _ c hw z)
        (ballMean_ne_top μ _ _ c hw' z') (h2 c hF Q hQb hcQ z z' h3 φ hφ hφ1)
    · exact mul_le_of_div_le (ballMean_le_one μ _ _ c w' hφ1 z') (ballMean_ne_top μ _ _ c hw' z')
        (ballMean_ne_top μ _ _ c hw z) (h2' c hF Q hQb hcQ z' z
          (fun i hi ↦ ⟨(h3 i hi).1.symm, (h3 i hi).2.2, (h3 i hi).2.1⟩) φ hφ hφ1)

/-- ALL CELLS OF A SET ARE ROUGH with a chance of at most the product of the numbers of their
levels, by the first input. -/
theorem rough_family_prod (hC : C.Sits) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) {q : ℕ → ℝ≥0∞}
    (hr : RareAt C μ cl w q) {S F : Finset δ} (hS : C.Apart S) (hF : F ⊆ S) :
    ∫⁻ y, (roughOn cl C.ball C.low F).indicator w y ∂Measure.pi μ ≤
      (∏ a ∈ F, q (C.lev a)) * ∫⁻ y, w y ∂Measure.pi μ := by
  refine rough_le_prod (q := fun a ↦ q (C.lev a)) hcl hw C.zone C.lev F.card F rfl
    (fun c hc ↦ hr c (hS.1 c (hF hc)))
    (fun c hc y z hyz hy j hj ↦ ?_) (fun c hc a ha hne hl ↦ ⟨fun y z hyz hy j hj ↦ ?_,
      fun y z hyz hy j hj ↦ ?_⟩)
  · refine hread j y z (fun i hi ↦ hyz i (Finset.mem_compl.2 (not_mem_zone ?_ hi))) (hy j hj)
    have h1 := (mem_low.1 hj).1
    omega
  · refine hread j y z (fun i hi ↦ hyz i (Finset.mem_compl.2 ?_)) (hy j hj)
    obtain ⟨h1, h2⟩ := mem_ball.1 hj
    rcases Nat.eq_or_lt_of_le hl with h3 | h3
    · intro h4
      obtain ⟨h5, h6⟩ := mem_zone.1 h4
      rcases mem_reads.1 hi with h7 | ⟨h7, -⟩
      · have h8 := hS.2 a (hF ha) c (hF hc) hne h3
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c)
        have h9 : C.s * C.ell (C.lev c) ≤ C.S * C.ell (C.lev c) :=
          mul_le_mul_of_nonneg_right hC.s_le b1.le
        have h10 := dist_triangle a j c
        rw [dist_comm a j] at h10
        rw [h3] at h2 h8
        rw [h7] at h6
        linarith
      · omega
    · exact not_mem_zone (by omega) hi
  · refine hread j y z (fun i hi ↦ hyz i (Finset.mem_compl.2 (not_mem_zone ?_ hi))) (hy j hj)
    have h1 := (mem_low.1 hj).1
    omega

end Inputs

/-! ## 5. The exchange with numbers of each level -/

section Exchange

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)] {C : Cells δ} {T : ℕ} {μ : ∀ i, Measure (X i)}
  {cl : δ → Set (∀ i, X i)} {A : Type*} [Fintype A] {φ φ' : A → (∀ i, X i) → ℝ≥0∞}
  {rd : A → Finset δ} [∀ i, IsProbabilityMeasure (μ i)]

/-- THE EXCHANGE ACROSS A CLEAN LAYER, WITH NUMBERS OF EACH LEVEL. The two laws and the two inputs
are those of `exchange`; here the chance `q i` of a rough ball, the loss `p i` of one ball, the
counts `K i` and `N i` and the bound `θ i` may change from level to level. It is enough that
`16 K i N (i + 1) θ (i + 1) ^ 2 ≤ θ i` at every level. The bound for the difference of the means
reads the numbers of the coarsest level alone: `J * (8 θ 0) * (8 N 0 θ 0) ^ n`. -/
theorem exchange_levels (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd)
    {p q θ : ℕ → ℝ≥0∞} (h1 : RareAt C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RareAt C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : ForgetsAt C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : ForgetsAt C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : ∀ i, p i ≤ θ i ^ 3) (hq : ∀ i, q i ≤ θ i ^ 3) (hθ : ∀ i, θ i ≤ 1) {K N : ℕ → ℕ}
    {J n : ℕ} (hK : ∀ m, (C.kids m).card ≤ K (C.lev m))
    (hN : ∀ x, (C.mates x).card ≤ N (C.lev x))
    (hKN : ∀ i, 16 * K i * N (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    (hAB : ∀ x, C.tow x ≤ C.close → (n + 1) * C.reach 0 < C.far x)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    (∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) +
        J * (8 * θ 0 * (8 * N 0 * θ 0) ^ n) := by
  classical
  have hr : 0 < C.reach 0 := by
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    unfold reach
    linarith
  have hAB' : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x := fun x hx ↦ by
    have h3 := hAB x hx
    have h4 : 0 ≤ (n : ℝ) * C.reach 0 := mul_nonneg (Nat.cast_nonneg n) hr.le
    linarith
  obtain ⟨Fam, hFam⟩ : ∃ Fam : Finset (Finset δ),
    Fam = (C.family T n).filter fun U ↦ C.Apart U := ⟨_, rfl⟩
  have hFamA : ∀ S ∈ Fam, C.Apart S := fun S hS ↦ by
    rw [hFam] at hS
    exact (Finset.mem_filter.1 hS).2
  obtain ⟨x₀⟩ : Nonempty (∀ i, X i) :=
    ⟨fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some⟩
  have hI0 : Inv C cl ⟨∅, ∅, []⟩ x₀ x₀ := by
    refine ⟨Drawn.nil, fun j hj ↦ ?_, fun j hj ↦ ?_, fun a ha ↦ ?_, fun y hy ↦ ?_⟩
    · exact absurd hj (Finset.notMem_empty j)
    · exact absurd hj (Finset.notMem_empty j)
    · exact absurd ha List.not_mem_nil
    · rcases hy with h3 | h3
      · exact absurd h3 (Finset.notMem_empty y)
      · exact absurd h3 (Finset.notMem_empty y)
  have hlow : ∀ (k : Known δ) (x x' : ∀ i, X i), Inv C cl k x x' → ∀ a ∈ k.failed,
      x ∈ allClean cl (C.low a) ∧ x' ∈ allClean cl (C.low a) ∧
        ReadOff k.seen (allClean cl (C.low a)) := by
    intro k x x' hI a ha
    obtain ⟨-, h3, h4, h5⟩ := hI.low a ha
    exact ⟨h4, h5, fun y z hyz hy j hj ↦ hP.clean_read j y z
      (fun i hi ↦ hyz i (hI.reads j (h3 hj) hi)) (hy j hj)⟩
  have hstop : ∀ (k : Known δ) (x x' : ∀ i, X i), Inv C cl k x x' →
      Live μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) k x x' → next C k = none →
      given μ cl (fun y ↦ f y * ∏ a, φ a y) (fun y ↦ ∏ a, φ a y) k x ≤
        given μ cl (fun y ↦ f y * ∏ a, φ' a y) (fun y ↦ ∏ a, φ' a y) k x' ∨
          ∃ S ∈ Fam, ∀ a ∈ S, a ∈ k.failed := by
    intro k x x' hI hL hk
    rcases stop_cases hk with ⟨m, hm, hm0, hmt⟩ | ⟨hsafe, hall⟩
    · right
      obtain ⟨hS, hLM⟩ := hI.drawn.sound hC hT
      rcases hS.chain m hm hm0 n with h3 | ⟨U, hU, hUL⟩
      · exact absurd (hAB m hmt) (not_lt.2 h3)
      · refine ⟨U, ?_, fun a ha ↦ (hUL a ha).1⟩
        rw [hFam, Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0, hmt⟩,
          hU⟩, fun a ha ↦ ?_, fun a ha b hb hne hl ↦ hS.apart a (hLM a (hUL a ha).1) b
            (hLM b (hUL b hb).1) hne hl⟩
        obtain ⟨h4, h5⟩ := hI.drawn.off hC a (hUL a ha).1
        obtain ⟨b1, b2, -⟩ := hC.facts 0
        exact ⟨by linarith, h5⟩
    · exact Or.inl (hP.stop_eq hC hT hI hL hsafe hall hAB' hf hfr hrf).le
  have h := mean_le_of_plan_prod (p := fun a ↦ p (C.lev a)) (q := fun a ↦ q (C.lev a))
    (θ := fun a ↦ θ (C.lev a)) hP.clean_meas hP.weight hP.weight'
    (plan_next hC hT hP.clean_meas hP.clean_read hP.weight hP.weight' hAB' forgets_top
      forgets_top)
    (fun k x x' c hI hk hL ↦ nearAt_next hC hT hP.clean_meas hP.clean_read hP.weight hP.weight'
      hAB' h2 h2' hI (isNext_of_eq hk) hL)
    hlow hf hf1 hstop (fun a ↦ hθ _) (fun a ↦ hp _) (fun a ↦ hq _)
    (fun S hS F hF ↦ rough_family_prod hC hP.clean_meas hP.clean_read hP.weight h1
      (hFamA S hS) hF)
    (fun S hS F hF ↦ rough_family_prod hC hP.clean_meas hP.clean_read hP.weight' h1'
      (hFamA S hS) hF)
    hI0 h0 h0'
  refine h.trans (add_le_add le_rfl ?_)
  have h4 : ∀ i, 4 * K i * N (i + 1) * (4 * θ (i + 1)) ^ 2 ≤ 4 * θ i := fun i ↦ by
    calc 4 * K i * N (i + 1) * (4 * θ (i + 1)) ^ 2
        = 4 * (16 * K i * N (i + 1) * θ (i + 1) ^ 2) := by ring
      _ ≤ 4 * θ i := mul_le_mul' le_rfl (hKN i)
  calc ∑ S ∈ Fam, ∏ a ∈ S, 4 * θ (C.lev a)
      ≤ ∑ S ∈ C.family T n, ∏ a ∈ S, 4 * θ (C.lev a) := by
        rw [hFam]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by simp
    _ ≤ J * (2 * (4 * θ 0) * (N 0 * (2 * (4 * θ 0))) ^ n) :=
        sum_family_prod_le (t := fun i ↦ 4 * θ i) hK hN hJ h4 T n
    _ = J * (8 * θ 0 * (8 * N 0 * θ 0) ^ n) := by
        have e1 : 2 * (4 * θ 0) = 8 * θ 0 := by ring
        have e2 : (N 0 : ℝ≥0∞) * (8 * θ 0) = 8 * N 0 * θ 0 := by ring
        rw [e1, e2]

/-- The same in both directions. -/
theorem exchange_levels_both (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd)
    {p q θ : ℕ → ℝ≥0∞} (h1 : RareAt C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RareAt C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : ForgetsAt C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : ForgetsAt C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : ∀ i, p i ≤ θ i ^ 3) (hq : ∀ i, q i ≤ θ i ^ 3) (hθ : ∀ i, θ i ≤ 1) {K N : ℕ → ℕ}
    {J n : ℕ} (hK : ∀ m, (C.kids m).card ≤ K (C.lev m))
    (hN : ∀ x, (C.mates x).card ≤ N (C.lev x))
    (hKN : ∀ i, 16 * K i * N (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    (hAB : ∀ x, C.tow x ≤ C.close → (n + 1) * C.reach 0 < C.far x)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    ((∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) +
        J * (8 * θ 0 * (8 * N 0 * θ 0) ^ n)) ∧
    ((∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) +
        J * (8 * θ 0 * (8 * N 0 * θ 0) ^ n)) :=
  ⟨exchange_levels hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN hJ hAB hf hf1 hfr hrf h0 h0',
    exchange_levels hC hT hP.symm h1' h1 h2' h2 hp hq hθ hK hN hKN hJ hAB hf hf1 hfr hrf h0' h0⟩

end Exchange

end

end Aperanton.ExchangeWithNumbersOfEachLevel4D
