/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TransferMatrixOfAnySliceForAWeightWithAFeatureKernel4D

/-!
# The doubling law with the bar one tenth, for every weight with a feature kernel
(`Aperanton.DoublingLawWithTheBarOneTenthForEveryWeightWithAFeatureKernel4D`)

Namespace `Aperanton.FeatDoubling4D`.

The module `FifteenDoublesOfABoxAndTheBarOneTenth4D` proves the doubling law with all the half
turns of a box for Wilson's wave of a representation. Its proof reads the wave through the
levels of the slices with their signs (`box_levels`) and through the lattices of the walks that
come home (`tot_eq_of_ways`), and through nothing else. Here the same proof is run for every
weight of a square with a finite feature kernel (`FeatWeight`): a weight that is a class function,
at least one, and a finite sum of products of features of the two links that meet. The weights
of the levels of a hierarchy are limits of such weights, and their logarithms are not sums of
characters with coefficients of one sign: the law of the earlier module does not read them.

## What it proves

1. `wtot`, `wtot_eq_of_ways`, `wtot_eq_boxMv`, `wbox_levels`: the total of a box over a straight
   slice, turned by a shift as it closes, for a weight with a feature kernel; it depends only on
   the lattice of the walks that come home; over a slice of even sides one list of levels, none
   negative, each with its pattern of signs, gives the total of every box with every half turn.
2. `wstraight_swap`, `wturned_swap`, `wslice_swap`, `wturned_down`: a box read along another axis.
3. `wtot_law`, `wdefect`, `wdefect_double_le`, `wdefect_double_le_ten_sq`: THE LAW. With
   `wdefect w N` twice the logarithm of the total of the box with the sides `N, 2N, 2N, 2N` less
   the logarithm of the total of the box with all sides `2N`: a comparison at most `21/200` is at
   most `19/2` times its square after one doubling in every direction, and a comparison at most
   `1/10` is at most ten times its square.
4. `wdefect_nonneg`, `wdefect_double_le_of_le`: the comparison is not negative, and from `1/19` one
   doubling in every direction brings it under `1/38`: the room that a chain has at each of its
   steps. `wdefect_wilsonFeat`: for Wilson's wave cut off at a degree the comparison is
   `polyAxis0Defect` of the library.
5. `chain_with_a_fixed_loss`, `wdefect0`, `wdefect0_eq`, `wdefect0_double_le_of_le`,
   `wdefect0_chain`: A CHAIN THAT LOSES A FIXED AMOUNT AT EVERY STEP. For weights `w k` of the
   levels `k ≤ n`, each with a feature kernel: if the passage from the level `k + 1` on a side
   `s` to the level `k` on the side `2 s` adds at most `1/38` to the comparison, on the `n`
   boxes of the chain, then from `1/38` at the level `n` on the side `N` the comparison of the
   level `0` is at most `1/38` on the side `4ⁿ N`. The doubling law of every level is a theorem
   of this module, so the chain asks one bound at each step and no sum of the bounds.

THE CONSTANTS AT THE VALUES THE HYPOTHESES FORCE: `19/2 · (21/200)² = 0.1047 < 21/200`, so the bar
keeps itself; `10 · (1/10)² = 1/10`; `19/2 · (1/19)² = 1/38`, and `1/38 + 1/38 = 1/19`: a step of
the chain may lose as much as it holds.

THE FIELD IT WORKS TOWARDS: the passage of Section 9.5 of the preprint from the levels of the
hierarchy to the boxes of the lattice. The chain of the library
(`ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D`) multiplies the
comparison by a factor at each zoom and asks the sum of the squares of its numbers to be bounded.
With the doubling law at every level the loss of a zoom is given back by one doubling, and the
chain asks each zoom to lose at most `1/38`, on sides that grow by four at each zoom.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.FeatDoubling4D

open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D Aperanton.SliceTransfer4D

noncomputable section

section Turned

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the total of a box over a straight slice, turned by the shift `s` as it closes, for a weight
with a feature kernel -/
def wtot (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (s : Fin 3 → ℤ) : ℝ :=
  wtotal w (turned L M (turn M s))

omit [SecondCountableTopology G] in
/-- Two turned boxes have the same total when the walks that come home in the one are, with the
axes renamed by `σ`, the walks that come home in the other. -/
theorem wtot_eq_of_ways (w : FeatWeight G) {L L' : ℕ} [NeZero L] [NeZero L']
    {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (s s' : Fin 3 → ℤ)
    (σ : Equiv.Perm (Fin 4))
    (h : ∀ d : Fin 4 → ℤ, (∃ q : ℤ, d 0 = L * q ∧ ∀ a : Fin 3, (M a : ℤ) ∣ d a.succ + s a * q) ↔
      ∃ q : ℤ, d (σ.symm 0) = L' * q ∧ ∀ a : Fin 3, (M' a : ℤ) ∣ d (σ.symm a.succ) + s' a * q) :
    wtot w L M s = wtot w L' M' s' := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
  refine wtotal_eq_of_reach w _ _ (reachSite L M s) (reachSite L' M' s')
    (reachSite_surjective L M s) (reachSite_surjective L' M' s') (reachSite_step hL M s)
    (reachSite_step hL' M' s') σ fun d d' => ?_
  rw [reachSite_eq_iff hL, reachSite_eq_iff hL']
  exact h (d - d')

lemma wtot_pos (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (s : Fin 3 → ℤ) : 0 < wtot w L M s :=
  lt_of_lt_of_le zero_lt_one (one_le_wtotal w _)

/-- the places of the box over a straight slice, as times and places of the slice -/
def siteSplit (L : ℕ) (M : Fin 3 → ℕ) : Site4D (cons4 L M) ≃ ZMod L × Site3D M where
  toFun z := (z 0, fun a => z a.succ)
  invFun p := consSite4D p.1 p.2
  left_inv z := consSite4D_self_tail z
  right_inv p := by rcases p with ⟨t, x⟩; rfl

omit [SecondCountableTopology G] in
/-- The turned box of the library is the box over its slice, closed with the shift. -/
lemma wtot_eq_boxMv (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (s : Site3D M) :
    wtotal w (turned L M s)
      = wtotal w (boxMv L (fun a (x : Site3D M) => shiftSite3D x a) (Equiv.addRight s)) := by
  refine wtotal_relabel w _ _ (siteSplit L M) (Equiv.refl _) fun μ z => ?_
  obtain ⟨t, x, rfl⟩ : ∃ t x, z = consSite4D t x :=
    ⟨z 0, Fin.tail z, (consSite4D_self_tail z).symm⟩
  refine Fin.cases ?_ (fun a => ?_) μ
  · rw [turned_zero_cons]
    rfl
  · rw [turned_succ_cons]
    exact (boxMv_succ L (fun a (x : Site3D M) => shiftSite3D x a) (Equiv.addRight s) a t x).symm

lemma shifts_comm {M : Fin 3 → ℕ} (a b : Fin 3) (x : Site3D M) :
    shiftSite3D (shiftSite3D x b) a = shiftSite3D (shiftSite3D x a) b := by
  by_cases h : a = b
  · subst h; rfl
  · exact shiftSite3D_comm x (fun e => h e.symm)

/-- **THE LEVELS OF A SLICE WITH EVEN SIDES.** One list of levels, none negative, each with its
pattern of signs, gives the total of every box over the slice with every half turn. -/
theorem wbox_levels (w : FeatWeight G) (m : Fin 3 → ℕ) [∀ a, NeZero (2 * m a)] :
    ∃ lam : (Fin 3 → ZMod 2) × (Site3D (fun a => 2 * m a) × Fin 3 → w.ι) → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        wtot w L (fun a => 2 * m a) (half m h) = ∑ j, ch j.1 h * lam j ^ L := by
  classical
  obtain ⟨lam, h1, h2⟩ := slice_levels w
    (fun a (x : Site3D (fun a => 2 * m a)) => shiftSite3D x a) shifts_comm
    (fun h : Fin 3 → ZMod 2 => Equiv.addRight (turn (fun a => 2 * m a) (half m h)))
    (by rw [turn_half_zero]; exact Equiv.ext fun x => add_zero x)
    (fun h k => by rw [turn_half_add]; exact Equiv.ext fun x => (add_assoc x _ _).symm)
    (fun h a x => (shiftSite3D_add _ x a).symm)
  refine ⟨lam, h1, fun L _ h => ?_⟩
  unfold wtot
  rw [wtot_eq_boxMv]
  exact h2 L h

/-- A straight box of twice the length has at most the square of the total. -/
lemma wtot_double_le_sq (w : FeatWeight G) (L L2 : ℕ) [NeZero L] [NeZero L2] (h2 : L2 = 2 * L)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : wtot w L2 M 0 ≤ wtot w L M 0 ^ 2 := by
  classical
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  have hσ : (⇑(Equiv.addRight (0 : Site3D M)) : Site3D M → Site3D M)
      = ⇑(Equiv.refl (Site3D M)) := by
    funext x; exact add_zero x
  obtain ⟨lam, h1, h3⟩ := slice_levels w (fun a (x : Site3D M) => shiftSite3D x a) shifts_comm
    (fun _ : Fin 0 → ZMod 2 => Equiv.refl (Site3D M)) rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hch : ∀ j : (Fin 0 → ZMod 2) × (Site3D M × Fin 3 → w.ι), ch j.1 (0 : Fin 0 → ZMod 2) = 1 :=
    fun j => ch_zero_right _
  have key : ∀ (L' : ℕ) [NeZero L'], wtot w L' M 0 = ∑ j, lam j ^ L' := by
    intro L' _
    unfold wtot
    rw [ht, wtot_eq_boxMv, hσ, h3 L' 0]
    exact Finset.sum_congr rfl fun j _ => by rw [hch, one_mul]
  rw [key L2, key L, h2]
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => pow_nonneg (h1 i) L)
  exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]

omit [SecondCountableTopology G] in
/-- A straight box, with the time and one side of the slice exchanged. -/
lemma wstraight_swap (w : FeatWeight G) {L L' : ℕ} [NeZero L] [NeZero L'] {M M' : Fin 3 → ℕ}
    [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (k : Fin 3)
    (h1 : M' k = L) (h2 : L' = M k) (h3 : ∀ a, a ≠ k → M' a = M a) :
    wtot w L M 0 = wtot w L' M' 0 := by
  refine wtot_eq_of_ways w 0 0 (Equiv.swap 0 k.succ) fun d => ?_
  rw [swap_symm_zero]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨c, hc⟩ := ha k
    refine ⟨c, by rw [h2]; exact hc, fun a => ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [swap_symm_self, h1]; exact ⟨q, hq⟩
    · rw [swap_symm_ne k a hak, h3 a hak]; exact ha a
  · rintro ⟨q, hq, ha⟩
    have hk := ha k
    rw [swap_symm_self, h1] at hk
    obtain ⟨c, hc⟩ := hk
    refine ⟨c, hc, fun a => ?_⟩
    by_cases hak : a = k
    · subst hak
      exact ⟨q, by rw [← h2]; exact hq⟩
    · have := ha a
      rw [swap_symm_ne k a hak, h3 a hak] at this; exact this

omit [SecondCountableTopology G] in
/-- **A TURNED BOX, READ ALONG ANOTHER AXIS.** The box of the length `N`, turned by half a side
`4N` as it closes, is the box of the length `2N` along that side, turned by `N` along the old
time. -/
lemma wturned_swap (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (s s' : Fin 3 → ℤ) (k : Fin 3)
    (h1 : M k = 4 * N) (h2 : M' k = 2 * N) (h3 : ∀ a, a ≠ k → M' a = M a)
    (h4 : s k = 2 * N) (h5 : s' k = N) (h6 : ∀ a, a ≠ k → s' a = s a)
    (h7 : ∀ a, (M a : ℤ) ∣ 2 * s a) :
    wtot w N M s = wtot w (2 * N) M' s' := by
  refine wtot_eq_of_ways w s s' (Equiv.swap 0 k.succ) fun d => ?_
  rw [swap_symm_zero]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨r, hr⟩ := ha k
    rw [h1, h4] at hr
    push_cast at hr
    refine ⟨2 * r - q, by push_cast; linear_combination hr, fun a => ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [swap_symm_self, h2, h5, hq]
      exact ⟨r, by push_cast; ring⟩
    · rw [swap_symm_ne k a hak, h3 a hak, h6 a hak]
      obtain ⟨c, hc⟩ := ha a
      obtain ⟨c', hc'⟩ := h7 a
      exact ⟨c + c' * (r - q), by linear_combination hc + (r - q) * hc'⟩
  · rintro ⟨q, hq, ha⟩
    have hk := ha k
    rw [swap_symm_self, h2, h5] at hk
    obtain ⟨r, hr⟩ := hk
    push_cast at hr hq
    refine ⟨2 * r - q, by linear_combination hr, fun a => ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [h1, h4, hq]
      exact ⟨r, by push_cast; ring⟩
    · have hb := ha a
      rw [swap_symm_ne k a hak, h3 a hak, h6 a hak] at hb
      obtain ⟨c, hc⟩ := hb
      obtain ⟨c', hc'⟩ := h7 a
      exact ⟨c + c' * (r - q), by linear_combination hc + (r - q) * hc'⟩

omit [SecondCountableTopology G] in
/-- Two equal sides of the slice may be exchanged. -/
lemma wslice_swap (w : FeatWeight G) (L : ℕ) [NeZero L] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (s : Fin 3 → ℤ) (i k : Fin 3) (h : ∀ a, M (Equiv.swap i k a) = M a) :
    wtot w L M s = wtot w L M (s ∘ Equiv.swap i k) := by
  have hz : (Equiv.swap i.succ k.succ).symm (0 : Fin 4) = 0 := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero k).symm
  have hs : ∀ a : Fin 3, (Equiv.swap i.succ k.succ).symm a.succ = (Equiv.swap i k a).succ := by
    intro a
    rw [Equiv.symm_swap]
    by_cases h1 : a = i
    · subst h1; simp
    by_cases h2 : a = k
    · subst h2; simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
      (fun h3 => h1 (Fin.succ_inj.mp h3)) (fun h3 => h2 (Fin.succ_inj.mp h3))]
  refine wtot_eq_of_ways w s _ (Equiv.swap i.succ k.succ) fun d => ?_
  rw [hz]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · intro ha a
    rw [hs, ← h a]; exact ha _
  · intro ha a
    have := ha (Equiv.swap i k a)
    rw [hs, Function.comp_apply, Equiv.swap_apply_self, h] at this
    exact this

omit [SecondCountableTopology G] in
/-- **EVERY HALF TURN LEADS BACK TO THE SMALLER SLICE.** -/
lemma wturned_down (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (k : ℕ) (hk : k < 3) (h : Fin (k + 1) → ZMod 2) (hh : h ≠ 0) :
    ∃ g : Fin 3 → ZMod 2,
      wtot w N (fun a => 2 * hs (k + 1) N a) (half (hs (k + 1) N) (ext h))
        = wtot w (2 * N) (fun a => 2 * hs k N a) (half (hs k N) g) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  have hi3 : i.val < 3 := lt_of_lt_of_le i.isLt hk
  set i' : Fin 3 := ⟨i.val, hi3⟩ with hi'
  set k' : Fin 3 := ⟨k, hk⟩ with hk'
  have e1 : ext h i' = 1 := by
    have h1 : ext h i' = h i := by simp [FifteenDoubles4D.ext, hi', i.isLt]
    rw [h1]
    rcases zmod2_cases (h i) with h2 | h2
    · exact absurd h2 hi
    · exact h2
  have hsw : ∀ a, hs (k + 1) N (Equiv.swap i' k' a) = hs (k + 1) N a := by
    intro a
    have hi1 : hs (k + 1) N i' = 2 * N := by simp [hs, hi', i.isLt]
    have hk1 : hs (k + 1) N k' = 2 * N := hs_succ_self k N hk
    by_cases h1 : a = i'
    · rw [h1, Equiv.swap_apply_left, hi1, hk1]
    by_cases h2 : a = k'
    · rw [h2, Equiv.swap_apply_right, hi1, hk1]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨ext h ∘ Equiv.swap i' k', ?_⟩
  rw [wslice_swap w N (M := fun a => 2 * hs (k + 1) N a) _ i' k' (fun a => by rw [hsw])]
  have gk : (ext h ∘ Equiv.swap i' k') k' = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_right, e1]
  have hhalf : half (hs (k + 1) N) (ext h) ∘ Equiv.swap i' k'
      = half (hs (k + 1) N) (ext h ∘ Equiv.swap i' k') := by
    funext a
    simp only [half, Function.comp_apply, hsw]
  rw [hhalf]
  set g := ext h ∘ Equiv.swap i' k' with hg
  refine wturned_swap w N _ _ k' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs_succ_self k N hk]; ring
  · rw [hs_self k N hk]
  · intro a ha; rw [hs_succ_ne k N hk a ha]
  · simp only [half, gk, one_ne_zero, ite_false]
    rw [hs_succ_self k N hk]; push_cast; ring
  · simp only [half, gk, one_ne_zero, ite_false]
    rw [hs_self k N hk]
  · intro a ha
    simp only [half]
    rw [hs_succ_ne k N hk a ha]
  · intro a
    simp only [half]
    split_ifs
    · simp
    · push_cast; exact dvd_refl _

end Turned

/-! ## The law -/

section Law

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- A side of the slice and the time, exchanged: the box with one more long side. -/
lemma wtot_slice_sq (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (k : ℕ) (hk : k < 3) :
    wtot w (2 * N) (fun a => 2 * hs (k + 1) N a) 0
      = wtot w (2 * (2 * N)) (fun a => 2 * hs k N a) 0 :=
  wstraight_swap w ⟨k, hk⟩ (by rw [hs_self k N hk]) (by rw [hs_succ_self k N hk])
    (fun a ha => by rw [hs_succ_ne k N hk a ha])

/-- Doubling a side of the slice at most squares the total. -/
lemma wtot_slice_lin (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (k : ℕ) (hk : k < 3) :
    wtot w N (fun a => 2 * hs (k + 1) N a) 0 ≤ wtot w N (fun a => 2 * hs k N a) 0 ^ 2 := by
  have h1 : wtot w N (fun a => 2 * hs (k + 1) N a) 0 = wtot w (2 * (2 * N))
      (fun a => if a = ⟨k, hk⟩ then N else 2 * hs k N a) 0 :=
    wstraight_swap w ⟨k, hk⟩ (by simp) (by rw [hs_succ_self k N hk])
      (fun a ha => by rw [ite_eq_right ha, hs_succ_ne k N hk a ha])
  have h2 : wtot w N (fun a => 2 * hs k N a) 0 = wtot w (2 * N)
      (fun a => if a = ⟨k, hk⟩ then N else 2 * hs k N a) 0 :=
    wstraight_swap w ⟨k, hk⟩ (by simp) (by rw [hs_self k N hk])
      (fun a ha => by rw [ite_eq_right ha])
  rw [h1, h2]
  exact wtot_double_le_sq w (2 * N) (2 * (2 * N)) rfl _

/-- **THE LAW FOR A WEIGHT WITH A FEATURE KERNEL**, on the boxes over the slices with none and
with three sides doubled. -/
theorem wtot_law (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))]
    (hA : 2 * Real.log (wtot w N (fun a => 2 * hs 0 N a) 0)
      - Real.log (wtot w (2 * N) (fun a => 2 * hs 0 N a) 0) ≤ 21 / 200) :
    2 * Real.log (wtot w (2 * N) (fun a => 2 * hs 3 N a) 0)
      - Real.log (wtot w (2 * (2 * N)) (fun a => 2 * hs 3 N a) 0)
      ≤ 19 / 2 * (2 * Real.log (wtot w N (fun a => 2 * hs 0 N a) 0)
        - Real.log (wtot w (2 * N) (fun a => 2 * hs 0 N a) 0)) ^ 2 := by
  classical
  have key : ∀ k : ℕ,
      ∃ lam : (Fin 3 → ZMod 2) × (Site3D (fun a => 2 * hs k N a) × Fin 3 → w.ι) → ℝ,
        (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
          wtot w L (fun a => 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k => wbox_levels w (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = wtot w N (fun a => 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ => by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = wtot w (2 * N) (fun a => 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ => by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4
      = wtot w (2 * (2 * N)) (fun a => 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ => by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × (Site3D (fun a => 2 * hs k N a) × Fin 3 → w.ι) → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := wturned_down w N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = wtot w (2 * N) (fun a => 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i => ch i.1 g, fun i => ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact wtot_pos w _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (ext h)]
      exact Finset.sum_congr rfl fun j _ => by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j => pow_nonneg (h0 k j) N
  have main := law_of_levels (fun j => lam 0 j ^ N) (fun j => lam 1 j ^ N) (fun j => lam 2 j ^ N)
    (fun j => lam 3 j ^ N) (p 0) (p 1) (p 2) (p 3)
    (fun j => first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j => first (by norm_num : 1 + 1 ≤ 3) j.1)
    (fun j => first (by norm_num : 2 + 1 ≤ 3) j.1)
    (by rw [s1]; exact wtot_pos w _ _ _)
    (by rw [s2, s4]; exact wtot_slice_sq w N 0 (by norm_num))
    (by rw [s2, s4]; exact wtot_slice_sq w N 1 (by norm_num))
    (by rw [s2, s4]; exact wtot_slice_sq w N 2 (by norm_num))
    (by rw [s1, s1]; exact wtot_slice_lin w N 0 (by norm_num))
    (by rw [s1, s1]; exact wtot_slice_lin w N 1 (by norm_num))
    (by rw [s1, s1]; exact wtot_slice_lin w N 2 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (sk 2 (by norm_num) (by norm_num))
    (by rw [s1, s2]; exact hA)
  rw [s1, s2, s2, s4] at main
  exact main

omit [SecondCountableTopology G] in
lemma wtot_congr (w : FeatWeight G) (L : ℕ) [NeZero L] {M₁ M₂ : Fin 3 → ℕ}
    [h1 : ∀ a, NeZero (M₁ a)] [h2 : ∀ a, NeZero (M₂ a)] (h : M₁ = M₂) :
    wtot w L M₁ 0 = wtot w L M₂ 0 := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- **THE COMPARISON OF A BOX**, for a weight with a feature kernel: twice the logarithm of the
total of the box with the sides `N, 2N, 2N, 2N` less the logarithm of the total of the box with
all sides `2N`. For Wilson's wave cut off at a degree it is `polyAxis0Defect`. -/
def wdefect (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)] : ℝ :=
  2 * Real.log (wtot w N (fun _ => 2 * N) 0) - Real.log (wtot w (2 * N) (fun _ => 2 * N) 0)

/-- The comparison is not negative. -/
lemma wdefect_nonneg (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    0 ≤ wdefect w N := by
  unfold wdefect
  have h1 := wtot_double_le_sq w N (2 * N) rfl (fun _ : Fin 3 => 2 * N)
  have h2 := wtot_pos w (2 * N) (fun _ : Fin 3 => 2 * N) 0
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_pow] at h3
  push_cast at h3
  linarith

/-- **THE DOUBLING LAW, WITH ALL THE HALF TURNS OF THE BOX, FOR EVERY WEIGHT WITH A FEATURE
KERNEL.** If the comparison of the box is at most `21/200`, the comparison of the box doubled in
every direction is at most `19/2` times its square. -/
theorem wdefect_double_le (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (hA : wdefect w N ≤ 21 / 200) :
    wdefect w (2 * N) ≤ 19 / 2 * wdefect w N ^ 2 := by
  have e0 : (fun a => 2 * hs 0 N a) = fun _ : Fin 3 => 2 * N := by funext a; simp [hs]
  have e3 : (fun a => 2 * hs 3 N a) = fun _ : Fin 3 => 2 * (2 * N) := by funext a; simp [hs]
  have h := wtot_law w N
  rw [wtot_congr w N e0, wtot_congr w (2 * N) e0, wtot_congr w (2 * N) e3,
    wtot_congr w (2 * (2 * N)) e3] at h
  exact h hA

/-- **THE BAR ONE TENTH.** A comparison at most `1/10` is at most ten times its square after one
doubling in every direction. -/
theorem wdefect_double_le_ten_sq (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (hA : wdefect w N ≤ 1 / 10) :
    wdefect w (2 * N) ≤ 10 * wdefect w N ^ 2 :=
  (wdefect_double_le w N (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-- Under `1/19`, one doubling in every direction brings the comparison under `1/38`. -/
theorem wdefect_double_le_of_le (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (hA : wdefect w N ≤ 1 / 19) : wdefect w (2 * N) ≤ 1 / 38 := by
  have h0 := wdefect_nonneg w N
  have h1 := wdefect_double_le w N (by linarith)
  nlinarith

/-- For Wilson's wave cut off at a degree the comparison is the comparison of the library. -/
lemma wdefect_wilsonFeat [T2Space G] {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    wdefect (wilsonFeat G R hβ K) N = polyAxis0Defect G R β K N (fun _ => 2 * N) := by
  have h1 : wtot (wilsonFeat G R hβ K) N (fun _ : Fin 3 => 2 * N) 0
      = polyPartition4D G R β K (cons4 N (fun _ : Fin 3 => 2 * N)) :=
    tot_zero_eq_poly G K R hβ N (fun _ : Fin 3 => 2 * N)
  have h2 : wtot (wilsonFeat G R hβ K) (2 * N) (fun _ : Fin 3 => 2 * N) 0
      = polyPartition4D G R β K (cons4 (2 * N) (fun _ : Fin 3 => 2 * N)) :=
    tot_zero_eq_poly G K R hβ (2 * N) (fun _ : Fin 3 => 2 * N)
  unfold wdefect polyAxis0Defect
  rw [h1, h2]

/-- the comparison of the box of the side `N`, as a function of every `N`: zero at the side zero -/
def wdefect0 (w : FeatWeight G) (N : ℕ) : ℝ :=
  if h : 0 < N then
    haveI : NeZero N := ⟨h.ne'⟩
    haveI : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero h.ne'⟩
    wdefect w N
  else 0

omit [SecondCountableTopology G] in
lemma wdefect0_eq (w : FeatWeight G) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    wdefect0 w N = wdefect w N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold wdefect0
  simp only [hN, ↓reduceDIte]

/-- Under `1/19`, one doubling in every direction brings the comparison under `1/38`. -/
lemma wdefect0_double_le_of_le (w : FeatWeight G) (N : ℕ) (hN : 0 < N)
    (hA : wdefect0 w N ≤ 1 / 19) : wdefect0 w (2 * N) ≤ 1 / 38 := by
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (2 * N))⟩
  rw [wdefect0_eq w N] at hA
  rw [wdefect0_eq w (2 * N)]
  exact wdefect_double_le_of_le w N hA

end Law

/-! ## A chain that loses a fixed amount at every step -/

section Chain

/-- **A CHAIN THAT LOSES A FIXED AMOUNT AT EVERY STEP.** Numbers `A k N` for the levels `k` and the
sides `N`. On the boxes of the chain: if a comparison under `1/19` falls under `1/38` on the
double side (the doubling law of the level), and the passage from the level `k + 1` on the side
`4 ^ j * N` to the level `k` on the side `2 * (4 ^ j * N)` adds at most `1/38`, then from
`1/38` at the level `n` on the side `N` the level `0` is under `1/38` on the side `4 ^ n * N`.
No sum of the losses is asked. -/
theorem chain_with_a_fixed_loss (A : ℕ → ℕ → ℝ) (n N : ℕ)
    (hlaw : ∀ j, j < n → A (n - 1 - j) (2 * (4 ^ j * N)) ≤ 1 / 19 →
      A (n - 1 - j) (2 * (2 * (4 ^ j * N))) ≤ 1 / 38)
    (hbridge : ∀ j, j < n →
      A (n - 1 - j) (2 * (4 ^ j * N)) ≤ A (n - j) (4 ^ j * N) + 1 / 38)
    (hstart : A n N ≤ 1 / 38) :
    A 0 (4 ^ n * N) ≤ 1 / 38 := by
  have key : ∀ j, j ≤ n → A (n - j) (4 ^ j * N) ≤ 1 / 38 := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hstart
    | succ j ih =>
      intro hj
      have hj' : j < n := hj
      have h1 := ih (le_of_lt hj')
      have h2 := hbridge j hj'
      have h3 := hlaw j hj' (by linarith)
      have e1 : n - (j + 1) = n - 1 - j := by omega
      have e2 : 4 ^ (j + 1) * N = 2 * (2 * (4 ^ j * N)) := by ring
      rw [e1, e2]
      exact h3
  have h := key n le_rfl
  rwa [Nat.sub_self] at h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CHAIN FOR WEIGHTS WITH FEATURE KERNELS.** Weights `w k` of the levels `k ≤ n` and a side
`N > 0`. If the passage from the level `n - j` on the side `4 ^ j * N` to the level `n - 1 - j`
on the side `2 * (4 ^ j * N)` adds at most `1/38` to the comparison, for every `j < n`, then from
`1/38` at the level `n` on the side `N` the comparison of the level `0` is at most `1/38` on the
side `4 ^ n * N`. The doubling law of every level is `wdefect_double_le_of_le`. -/
theorem wdefect0_chain (w : ℕ → FeatWeight G) (n N : ℕ) (hN : 0 < N)
    (hbridge : ∀ j, j < n → wdefect0 (w (n - 1 - j)) (2 * (4 ^ j * N))
      ≤ wdefect0 (w (n - j)) (4 ^ j * N) + 1 / 38)
    (hstart : wdefect0 (w n) N ≤ 1 / 38) :
    wdefect0 (w 0) (4 ^ n * N) ≤ 1 / 38 :=
  chain_with_a_fixed_loss (fun k M => wdefect0 (w k) M) n N
    (fun j _ h => wdefect0_double_le_of_le (w (n - 1 - j)) (2 * (4 ^ j * N))
      (Nat.mul_pos two_pos (Nat.mul_pos (pow_pos (by norm_num) j) hN)) h)
    hbridge hstart

end Chain

end

end Aperanton.FeatDoubling4D
