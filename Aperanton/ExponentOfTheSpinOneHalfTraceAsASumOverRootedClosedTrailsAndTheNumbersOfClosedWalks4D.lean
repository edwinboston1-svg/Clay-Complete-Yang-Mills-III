/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOfTheLayerOfSU2UnderTheLawOfTheSlice4D
import Aperanton.ClosedTrailsOfALengthAreAtMostTheClosedWalksOverTwiceTheLength4D

/-!
# The exponent of the spin one half part of the trace as a sum over rooted closed trails, and
its bound by the numbers of closed walks

Namespace `Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D`.

The exponent `xL t m ℓ` of `halfLayer_le` is a number defined by a recursion on the links. Here
it is written as a sum over a finite set of lists, and that set is counted.

* `conts a n U c`: the walks of at most `n` steps from the site `c` to the site `a` through
  different links of `U`. `conts_spec`, `Lc_eq_sum`:
  `Lc t m a U c p = ∑ q ∈ conts a n U c, t ^ (q.length + 1) * m (p ++ q)` for `U.card ≤ n`.
* `rooted ℓ`: the closed trails of a list of links, each once: at its first link in the list,
  along that link. `rooted_spec`, `rooted_length_le`, and
  `xL_eq_sum : xL t m ℓ = ∑ g ∈ rooted ℓ, t ^ g.length * m g`.
* `rooted_orbit_disjoint`: the lists of two different members of `rooted ℓ` (their rotations
  and the rotations of the walks in the other direction, `orbit` of the module of the closed
  trails) are disjoint, also when the two members hold the same links.
* `two_mul_card_rooted_le`: `2 n` times the number of the members of `rooted ℓ` of the length
  `n` is at most the number of the closed walks with no backtracking of the length `n`.
* `xL_le_sum_of_counts`: the same bound with any ceilings `K n` of the numbers of the members
  of `rooted ℓ` of the length `n` in the place of the numbers of the closed walks.
* `xL_le_sum_closedWalks`: for `m g ≤ μ g.length` on the closed trails,
  `xL t m ℓ ≤ ∑ n ≤ ℓ.length, card (closedWalks M n) / (2 n) * (t ^ n * μ n)`.
* `momentCeiling_four`: four is a ceiling of the second moment of every walk.
* `halfLayer_le_closedWalks`: THE STATEMENT. On a slice of sides at least two, with ceilings
  `good` of the second moments of the closed trails and `good p ≤ μ p.length`: the integral of
  `halfLayer t V` against the weight of the slice is at most the exponential of
  `∑ n ≤ (number of links), card (closedWalks M n) / (2 n) * (t ^ n * μ n)` times the total of
  the weight of the slice.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The step along a link from a site -/

section Steps

variable {M : Fin 3 → ℕ}

theorem chained_cons_iff (a b : Site3D M) (x : Step M) (g : List (Step M)) :
    Chained a (x :: g) b ↔ stepSrc x = a ∧ Chained (stepDst x) g b := Iff.rfl

theorem stepSrc_stepB {U : Finset (Link3D M)} {c : Site3D M} {f : Link3D M}
    (hf : f ∈ atS U c) : stepSrc ((f, stB c f) : Step M) = c := by
  have h := (Finset.mem_filter.mp hf).2
  unfold stepSrc SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
  by_cases h1 : f.1 = c
  · simp [h1]
  · have h2 : far f = c := h.resolve_left h1
    unfold far at h2
    simp [h1, h2]

theorem stepDst_stepB (c : Site3D M) (f : Link3D M) :
    stepDst ((f, stB c f) : Step M) = oth c f := by
  unfold stepDst SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB oth far
  by_cases h1 : f.1 = c
  · simp [h1]
  · simp [h1]

theorem mem_ite_nil {c a : Site3D M} {q : List (Step M)} :
    q ∈ (if c = a then ({[]} : Finset (List (Step M))) else ∅) ↔ c = a ∧ q = [] := by
  by_cases h : c = a
  · simp [h]
  · simp [h]

end Steps

/-! ## Section 2. The walks from a site to a site through different links of a set -/

section Conts

variable {M : Fin 3 → ℕ}

/-- The walks of at most `n` steps from the site `c` to the site `a` through different links
of `U`. -/
def conts (a : Site3D M) : ℕ → Finset (Link3D M) → Site3D M → Finset (List (Step M))
  | 0, _, c => if c = a then {[]} else ∅
  | n + 1, U, c => (if c = a then {[]} else ∅) ∪
      (atS U c).biUnion fun f ↦
        (conts a n (U.erase f) (oth c f)).image fun q ↦ ((f, stB c f) : Step M) :: q

theorem conts_zero (a : Site3D M) (U : Finset (Link3D M)) (c : Site3D M) :
    conts a 0 U c = if c = a then {[]} else ∅ := rfl

theorem conts_succ (a : Site3D M) (n : ℕ) (U : Finset (Link3D M)) (c : Site3D M) :
    conts a (n + 1) U c = (if c = a then {[]} else ∅) ∪
      (atS U c).biUnion fun f ↦
        (conts a n (U.erase f) (oth c f)).image fun q ↦ ((f, stB c f) : Step M) :: q :=
  rfl

/-- A member of `conts a n U c` goes from `c` to `a`, its links are in `U`, and they are
different. -/
theorem conts_spec (a : Site3D M) : ∀ (n : ℕ) (U : Finset (Link3D M)) (c : Site3D M)
    (q : List (Step M)), q ∈ conts a n U c →
      Chained c q a ∧ (∀ x ∈ q, x.1 ∈ U) ∧ (q.map Prod.fst).Nodup := by
  intro n
  induction n with
  | zero =>
    intro U c q hq
    rw [conts_zero, mem_ite_nil] at hq
    obtain ⟨hca, rfl⟩ := hq
    exact ⟨hca, fun x hx ↦ absurd hx List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    intro U c q hq
    rw [conts_succ, Finset.mem_union, mem_ite_nil] at hq
    rcases hq with ⟨hca, rfl⟩ | hq
    · exact ⟨hca, fun x hx ↦ absurd hx List.not_mem_nil, List.nodup_nil⟩
    · obtain ⟨f, hf, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨q', hq'', rfl⟩ := Finset.mem_image.mp hq'
      obtain ⟨hch, hU, hnd⟩ := ih (U.erase f) (oth c f) q' hq''
      refine ⟨(chained_cons_iff c a _ q').mpr ⟨stepSrc_stepB hf, ?_⟩, ?_, ?_⟩
      · rw [stepDst_stepB]
        exact hch
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact mem_of_mem_atS hf
        · exact Finset.mem_of_mem_erase (hU x hx')
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hnd⟩
        obtain ⟨x, hx, hxf⟩ := List.mem_map.mp hmem
        have h1 := hU x hx
        rw [hxf] at h1
        exact Finset.notMem_erase f U h1

/-- **The weight of the closed trails that continue a walk, as a sum over the walks.** -/
theorem Lc_eq_sum (t : ℝ) (m : List (Step M) → ℝ) (a : Site3D M) :
    ∀ (n : ℕ) (U : Finset (Link3D M)), U.card ≤ n → ∀ (c : Site3D M) (p : List (Step M)),
      Lc t m a U c p = ∑ q ∈ conts a n U c, t ^ (q.length + 1) * m (p ++ q) := by
  intro n
  induction n with
  | zero =>
    intro U hU c p
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hU0
    have hat : atS (∅ : Finset (Link3D M)) c = ∅ := by
      unfold atS
      exact Finset.filter_empty _
    rw [Lc_eq, hat, Finset.sum_empty, add_zero, conts_zero]
    by_cases h : c = a
    · simp [h]
    · simp [h]
  | succ n ih =>
    intro U hU c p
    have hstep : ∀ f ∈ atS U c, Lc t m a (U.erase f) (oth c f) (p ++ [(f, stB c f)]) =
        ∑ q ∈ conts a n (U.erase f) (oth c f),
          t ^ (q.length + 1) * m (p ++ ((f, stB c f) : Step M) :: q) := by
      intro f hf
      have hc : (U.erase f).card ≤ n := by
        have h1 := Finset.card_erase_add_one (mem_of_mem_atS hf)
        omega
      rw [ih (U.erase f) hc (oth c f) (p ++ [(f, stB c f)])]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [List.append_assoc, List.singleton_append]
    have hdisj : Disjoint (if c = a then ({[]} : Finset (List (Step M))) else ∅)
        ((atS U c).biUnion fun f ↦
          (conts a n (U.erase f) (oth c f)).image fun q ↦ ((f, stB c f) : Step M) :: q) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨f, -, hxf⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hxf
      exact List.cons_ne_nil _ _ (mem_ite_nil.mp hx).2
    have hpd : ((atS U c : Finset (Link3D M)) : Set (Link3D M)).PairwiseDisjoint fun f ↦
        (conts a n (U.erase f) (oth c f)).image fun q ↦ ((f, stB c f) : Step M) :: q := by
      intro f _ f' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp hx'
      exact hne (congrArg Prod.fst (List.cons.inj hq').1).symm
    rw [Lc_eq, Finset.sum_congr rfl hstep, conts_succ, Finset.sum_union hdisj,
      Finset.sum_biUnion hpd, mul_add]
    congr 1
    · by_cases h : c = a
      · simp [h]
      · simp [h]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_image fun x _ y _ hxy ↦ (List.cons.inj hxy).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [List.length_cons]
      ring

end Conts

/-! ## Section 3. The closed trails of a list of links, each once -/

section Rooted

variable {M : Fin 3 → ℕ}

/-- The closed trails of a list of links, each once: at its first link in the list, along
that link. -/
def rooted : List (Link3D M) → Finset (List (Step M))
  | [] => ∅
  | e :: ℓ => ((conts e.1 ℓ.length ℓ.toFinset (far e)).image fun q ↦
      ((e, false) : Step M) :: q) ∪ rooted ℓ

theorem rooted_nil : rooted ([] : List (Link3D M)) = ∅ := rfl

theorem rooted_cons (e : Link3D M) (ℓ : List (Link3D M)) :
    rooted (e :: ℓ) = ((conts e.1 ℓ.length ℓ.toFinset (far e)).image fun q ↦
      ((e, false) : Step M) :: q) ∪ rooted ℓ := rfl

/-- A member of `rooted ℓ` is a closed trail of links of `ℓ`. -/
theorem rooted_spec : ∀ ℓ : List (Link3D M), ℓ.Nodup → ∀ g ∈ rooted ℓ,
    (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup ∧ (∀ x ∈ g, x.1 ∈ ℓ) ∧ g ≠ [] := by
  intro ℓ
  induction ℓ with
  | nil =>
    intro _ g hg
    rw [rooted_nil] at hg
    exact absurd hg (Finset.notMem_empty g)
  | cons e ℓ ih =>
    intro hnd g hg
    have hnd' : ℓ.Nodup := (List.nodup_cons.mp hnd).2
    have heℓ : e ∉ ℓ := (List.nodup_cons.mp hnd).1
    rw [rooted_cons, Finset.mem_union] at hg
    rcases hg with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hch, hU, hndq⟩ := conts_spec e.1 ℓ.length ℓ.toFinset (far e) q hq
      refine ⟨⟨e.1, (chained_cons_iff e.1 e.1 _ q).mpr ⟨by simp [stepSrc], ?_⟩⟩, ?_, ?_,
        List.cons_ne_nil _ _⟩
      · have hd : stepDst ((e, false) : Step M) = far e := by simp [stepDst, far]
        rw [hd]
        exact hch
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hndq⟩
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
        have h3 := List.mem_toFinset.mp (hU x hx)
        rw [hxe] at h3
        exact heℓ h3
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_toFinset.mp (hU x hx'))
    · obtain ⟨h3, h4, h5, h6⟩ := ih hnd' g h2
      exact ⟨h3, h4, fun x hx ↦ List.mem_cons_of_mem _ (h5 x hx), h6⟩

/-- A member of `rooted ℓ` has at most as many steps as `ℓ` has links. -/
theorem rooted_length_le (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) {g : List (Step M)}
    (hg : g ∈ rooted ℓ) : g.length ≤ ℓ.length := by
  obtain ⟨-, hndg, hlinks, -⟩ := rooted_spec ℓ hnd g hg
  have hsub : (g.map Prod.fst).toFinset ⊆ ℓ.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hlinks y hy
  calc g.length = (g.map Prod.fst).length := (List.length_map _).symm
    _ = (g.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hndg).symm
    _ ≤ ℓ.toFinset.card := Finset.card_le_card hsub
    _ ≤ ℓ.length := List.toFinset_card_le ℓ

/-- **The exponent as a sum over the closed trails of the list, each once.** -/
theorem xL_eq_sum (t : ℝ) (m : List (Step M) → ℝ) : ∀ ℓ : List (Link3D M), ℓ.Nodup →
    xL t m ℓ = ∑ g ∈ rooted ℓ, t ^ g.length * m g := by
  intro ℓ
  induction ℓ with
  | nil =>
    intro _
    rw [rooted_nil, Finset.sum_empty]
    rfl
  | cons e ℓ ih =>
    intro hnd
    have hnd' : ℓ.Nodup := (List.nodup_cons.mp hnd).2
    have heℓ : e ∉ ℓ := (List.nodup_cons.mp hnd).1
    have hx : xL t m (e :: ℓ) = Lc t m e.1 ℓ.toFinset (far e) [(e, false)] + xL t m ℓ := rfl
    have hdisj : Disjoint ((conts e.1 ℓ.length ℓ.toFinset (far e)).image fun q ↦
        ((e, false) : Step M) :: q) (rooted ℓ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx1
      exact heℓ ((rooted_spec ℓ hnd' _ hx2).2.2.1 ((e, false) : Step M) List.mem_cons_self)
    rw [hx, rooted_cons, Finset.sum_union hdisj,
      Finset.sum_image fun x _ y _ hxy ↦ (List.cons.inj hxy).2, ih hnd',
      Lc_eq_sum t m e.1 ℓ.length ℓ.toFinset (List.toFinset_card_le ℓ) (far e) [(e, false)]]
    congr 1

/-- **The exponent with ceilings of the numbers of the closed trails by their lengths.** For
ceilings `m` at most `μ` of the length on the closed trails, and numbers `K n` at least the
number of the members of `rooted ℓ` of the length `n`. -/
theorem xL_le_sum_of_counts {t : ℝ} (ht : 0 ≤ t) (m : List (Step M) → ℝ) (μ : ℕ → ℝ)
    (hμ0 : ∀ n, 0 ≤ μ n)
    (hmμ : ∀ g : List (Step M), (∃ a, Chained a g a) → (g.map Prod.fst).Nodup → g ≠ [] →
      m g ≤ μ g.length)
    (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) (K : ℕ → ℝ)
    (hK : ∀ n, (((rooted ℓ).filter fun g ↦ g.length = n).card : ℝ) ≤ K n) :
    xL t m ℓ ≤ ∑ n ∈ Finset.range (ℓ.length + 1), K n * (t ^ n * μ n) := by
  rw [xL_eq_sum t m ℓ hnd]
  have h1 : ∑ g ∈ rooted ℓ, t ^ g.length * m g ≤ ∑ g ∈ rooted ℓ, t ^ g.length * μ g.length :=
    Finset.sum_le_sum fun g hg ↦ by
      obtain ⟨hch, hndg, -, hne⟩ := rooted_spec ℓ hnd g hg
      exact mul_le_mul_of_nonneg_left (hmμ g hch hndg hne) (pow_nonneg ht _)
  have hmaps : ∀ g ∈ rooted ℓ, g.length ∈ Finset.range (ℓ.length + 1) := fun g hg ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (rooted_length_le ℓ hnd hg))
  have h2 : ∑ g ∈ rooted ℓ, t ^ g.length * μ g.length =
      ∑ n ∈ Finset.range (ℓ.length + 1),
        (((rooted ℓ).filter fun g ↦ g.length = n).card : ℝ) * (t ^ n * μ n) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hconst : ∀ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n),
        t ^ g.length * μ g.length = t ^ n * μ n := fun g hg ↦ by
      rw [(Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  exact h1.trans (h2.le.trans (Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_right (hK n) (mul_nonneg (pow_nonneg ht _) (hμ0 n))))

end Rooted

/-! ## Section 4. The lists of two different closed trails of the list are disjoint -/

section Orbits

variable {M : Fin 3 → ℕ}

theorem revWalk_revWalk (g : List (Step M)) : revWalk (revWalk g) = g := by
  have h : (revStep ∘ revStep : Step M → Step M) = id := funext revStep_revStep
  unfold revWalk
  rw [List.map_reverse, List.reverse_reverse, List.map_map, h, List.map_id]

theorem isRotated_or_of_mem_orbit {g x : List (Step M)} (hx : x ∈ orbit g) :
    List.IsRotated g x ∨ List.IsRotated (revWalk g) x := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨k, rfl⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨k, rfl⟩

/-- Two rotations of each other with no repeated member and the same first member are
equal. -/
theorem eq_of_isRotated_of_head {α : Type*} {s : α} {q q' : List α} (hnd : (s :: q).Nodup)
    (h : List.IsRotated (s :: q) (s :: q')) : q = q' := by
  obtain ⟨k, hk⟩ := h
  have hlen : 0 < (s :: q).length := by simp
  have hlt : k % (s :: q).length < (s :: q).length := Nat.mod_lt _ hlen
  have hk' : (s :: q).rotate (k % (s :: q).length) = s :: q' := by rw [List.rotate_mod, hk]
  have hhead : (s :: q').head? = (s :: q)[k % (s :: q).length]? := by
    rw [← hk']
    exact List.head?_rotate hlt
  rw [List.head?_cons, List.getElem?_eq_getElem hlt] at hhead
  have h1 : (s :: q)[k % (s :: q).length] = (s :: q)[0] := (Option.some.inj hhead).symm
  have hidx : k % (s :: q).length = 0 := hnd.getElem_inj_iff.mp h1
  rw [hidx, List.rotate_zero] at hk'
  exact (List.cons.inj hk').2

/-- A walk that holds a step is no rotation of the walk in the other direction of a walk with
different links that holds the same step. -/
theorem not_isRotated_revWalk {s : Step M} {g g' : List (Step M)} (hs : s ∈ g) (hs' : s ∈ g')
    (hnd' : (g'.map Prod.fst).Nodup) : ¬ List.IsRotated g (revWalk g') := by
  intro h
  have h1 : s ∈ revWalk g' := h.mem_iff.mp hs
  simp only [revWalk, List.mem_reverse, List.mem_map] at h1
  obtain ⟨u, hu, hus⟩ := h1
  have h2 : u = s := List.inj_on_of_nodup_map hnd' hu hs' (by rw [← hus]; rfl)
  rw [h2] at hus
  exact revStep_ne s hus

/-- Two different walks with different links and the same first step have disjoint lists. -/
theorem orbit_disjoint_of_head {s : Step M} {q q' : List (Step M)}
    (hnd : ((s :: q).map Prod.fst).Nodup) (hnd' : ((s :: q').map Prod.fst).Nodup)
    (hne : q ≠ q') : Disjoint (orbit (s :: q)) (orbit (s :: q')) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hs : s ∈ s :: q := List.mem_cons_self
  have hs' : s ∈ s :: q' := List.mem_cons_self
  rcases isRotated_or_of_mem_orbit hx with h1 | h1 <;>
    rcases isRotated_or_of_mem_orbit hx' with h2 | h2
  · exact hne (eq_of_isRotated_of_head (List.Nodup.of_map _ hnd) (h1.trans h2.symm))
  · exact not_isRotated_revWalk hs hs' hnd' (h1.trans h2.symm)
  · exact not_isRotated_revWalk hs' hs hnd (h2.trans h1.symm)
  · have h3 : List.IsRotated (revWalk (s :: q)) (revWalk (s :: q')) := h1.trans h2.symm
    have h4 : List.IsRotated (revWalk (revWalk (s :: q))) (revWalk (revWalk (s :: q'))) :=
      (h3.map revStep).reverse
    rw [revWalk_revWalk, revWalk_revWalk] at h4
    exact hne (eq_of_isRotated_of_head (List.Nodup.of_map _ hnd) h4)

/-- A walk that holds a link and a walk that does not have disjoint lists. -/
theorem orbit_disjoint_of_link {g g' : List (Step M)} {e : Link3D M}
    (he : e ∈ g.map Prod.fst) (he' : e ∉ g'.map Prod.fst) :
    Disjoint (orbit g) (orbit g') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hL : linkSet g = linkSet g' :=
    (linkSet_of_mem_orbit hx).symm.trans (linkSet_of_mem_orbit hx')
  have h1 : e ∈ linkSet g := List.mem_toFinset.mpr he
  rw [hL] at h1
  exact he' (List.mem_toFinset.mp h1)

/-- **The lists of two different closed trails of the list are disjoint.** -/
theorem rooted_orbit_disjoint : ∀ ℓ : List (Link3D M), ℓ.Nodup →
    ∀ g ∈ rooted ℓ, ∀ g' ∈ rooted ℓ, g ≠ g' → Disjoint (orbit g) (orbit g') := by
  intro ℓ
  induction ℓ with
  | nil =>
    intro _ g hg
    rw [rooted_nil] at hg
    exact absurd hg (Finset.notMem_empty g)
  | cons e ℓ ih =>
    intro hnd g hg g' hg' hne
    have hnd' : ℓ.Nodup := (List.nodup_cons.mp hnd).2
    have heℓ : e ∉ ℓ := (List.nodup_cons.mp hnd).1
    have hndg := (rooted_spec (e :: ℓ) hnd g hg).2.1
    have hndg' := (rooted_spec (e :: ℓ) hnd g' hg').2.1
    have hno : ∀ y ∈ rooted ℓ, e ∉ y.map Prod.fst := by
      intro y hy hmem
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
      have h3 := (rooted_spec ℓ hnd' y hy).2.2.1 x hx
      rw [hxe] at h3
      exact heℓ h3
    have hyes : ∀ q : List (Step M), e ∈ (((e, false) : Step M) :: q).map Prod.fst := fun q ↦
      List.mem_map.mpr ⟨(e, false), List.mem_cons_self, rfl⟩
    rw [rooted_cons, Finset.mem_union] at hg hg'
    rcases hg with h1 | h1 <;> rcases hg' with h2 | h2
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp h2
      exact orbit_disjoint_of_head hndg hndg' fun h ↦ hne (by rw [h])
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h1
      exact orbit_disjoint_of_link (hyes q) (hno g' h2)
    · obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp h2
      exact (orbit_disjoint_of_link (hyes q') (hno g h1)).symm
    · exact ih hnd' g h1 g' h2 hne

end Orbits

/-! ## Section 5. The numbers of the closed trails of the list by their lengths -/

section Count

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- For a finite set of closed walks with no backtracking of the length `n`, each with
different links and every two with disjoint lists, `2 n` times its number is at most the
number of the closed walks with no backtracking of the length `n`. -/
theorem two_mul_card_le_of_orbits {n : ℕ} (S : Finset (List (Step M)))
    (hS : ∀ g ∈ S, g.length = n ∧ ClosedNB g ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S, g ≠ g' → Disjoint (orbit g) (orbit g')) :
    2 * n * S.card ≤ (closedWalks M n).card := by
  have hdis : (S : Set (List (Step M))).PairwiseDisjoint orbit := by
    intro g hg g' hg' hne
    exact hd g (Finset.mem_coe.mp hg) g' (Finset.mem_coe.mp hg') hne
  have hsub : S.biUnion orbit ⊆ closedWalks M n := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.mp hx
    exact orbit_subset_closedWalks (hS g hg).1 (hS g hg).2.1 hxg
  have h2 : ∑ g ∈ S, (orbit g).card = ∑ _g ∈ S, 2 * n :=
    Finset.sum_congr rfl fun g hg ↦ by rw [card_orbit (hS g hg).2.2, (hS g hg).1]
  have hcard : (S.biUnion orbit).card = 2 * n * S.card := by
    rw [Finset.card_biUnion hdis, h2, Finset.sum_const, smul_eq_mul]
    exact mul_comm _ _
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **The closed trails of the list of a length.** `2 n` times the number of the members of
`rooted ℓ` of the length `n` is at most the number of the closed walks with no backtracking of
the length `n`. -/
theorem two_mul_card_rooted_le (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) (n : ℕ) :
    2 * n * ((rooted ℓ).filter fun g ↦ g.length = n).card ≤ (closedWalks M n).card := by
  refine two_mul_card_le_of_orbits _ (fun g hg ↦ ?_) fun g hg g' hg' hne ↦ ?_
  · obtain ⟨hgr, hlen⟩ := Finset.mem_filter.mp hg
    obtain ⟨⟨a, ha⟩, hndg, -, -⟩ := rooted_spec ℓ hnd g hgr
    exact ⟨hlen, closedNB_of_chained ha hndg, hndg⟩
  · exact rooted_orbit_disjoint ℓ hnd g (Finset.mem_filter.mp hg).1 g'
      (Finset.mem_filter.mp hg').1 hne

/-- The number of the members of `rooted ℓ` of the length `n` is at most the number of the
closed walks with no backtracking of the length `n` over `2 n`. -/
theorem card_rooted_le_div (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) (n : ℕ) :
    (((rooted ℓ).filter fun g ↦ g.length = n).card : ℝ) ≤
      ((closedWalks M n).card : ℝ) / (2 * n) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : ((rooted ℓ).filter fun g ↦ g.length = 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun g hg hlen ↦
        (rooted_spec ℓ hnd g hg).2.2.2 (List.length_eq_zero_iff.mp hlen)
    rw [h0]
    simp
  · have hc := two_mul_card_rooted_le ℓ hnd n
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpos : (0 : ℝ) < 2 * n := by linarith
    rw [le_div_iff₀ hpos]
    have hcast : ((2 * n * ((rooted ℓ).filter fun g ↦ g.length = n).card : ℕ) : ℝ) ≤
        ((closedWalks M n).card : ℝ) := Nat.cast_le.mpr hc
    push_cast at hcast
    linarith

/-- **The exponent is at most a sum over the lengths with the numbers of the closed walks.**
For ceilings `m` at most `μ` of the length on the closed trails. -/
theorem xL_le_sum_closedWalks {t : ℝ} (ht : 0 ≤ t) (m : List (Step M) → ℝ) (μ : ℕ → ℝ)
    (hμ0 : ∀ n, 0 ≤ μ n)
    (hmμ : ∀ g : List (Step M), (∃ a, Chained a g a) → (g.map Prod.fst).Nodup → g ≠ [] →
      m g ≤ μ g.length)
    (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) :
    xL t m ℓ ≤ ∑ n ∈ Finset.range (ℓ.length + 1),
      ((closedWalks M n).card : ℝ) / (2 * n) * (t ^ n * μ n) :=
  xL_le_sum_of_counts ht m μ hμ0 hmμ ℓ hnd _ (card_rooted_le_div ℓ hnd)

end Count

/-! ## Section 6. The statement with ceilings for the closed trails only -/

section Statement

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **Four is a ceiling of the second moment of every walk.** -/
theorem momentCeiling_four {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ q g, 0 ≤ w q g) (p : List (Step M)) : MomentCeiling w p 4 := by
  unfold MomentCeiling
  intro Ψ hΨc hΨ0 _
  have cχ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p)).pow 2
  rw [← integral_const_mul]
  refine integral_mono (wmean_integrable hw hΨc cχ)
    (integrable_of_continuous_slice
      (continuous_const.mul (hΨc.mul (continuous_spatW SU2Group hw)))) fun V ↦ ?_
  have h2 : χ (walkVal p V) ^ 2 ≤ 4 := by
    have h := abs_charPlaq_le_dim SU2Group su2FundRep (walkVal p V)
    have h' : |χ (walkVal p V)| ≤ 2 := by simpa using h
    obtain ⟨h3, h4⟩ := abs_le.mp h'
    nlinarith
  have h3 : 0 ≤ Ψ V * spatW SU2Group w V := mul_nonneg (hΨ0 V) (spatW_nonneg SU2Group hw0 V)
  calc χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V
      = χ (walkVal p V) ^ 2 * (Ψ V * spatW SU2Group w V) := by ring
    _ ≤ 4 * (Ψ V * spatW SU2Group w V) := mul_le_mul_of_nonneg_right h2 h3

/-- A closed trail: a walk from a site back to it with different links, not empty. -/
def IsClosedTrail (p : List (Step M)) : Prop :=
  (∃ a, Chained a p a) ∧ (p.map Prod.fst).Nodup ∧ p ≠ []

open Classical in
/-- A ceiling given on the closed trails, and four on every other walk. -/
def ceilOf (good : List (Step M) → ℝ) (p : List (Step M)) : ℝ :=
  if IsClosedTrail p then good p else 4

omit [∀ a, NeZero (M a)] in
theorem ceilOf_of_closedTrail (good : List (Step M) → ℝ) {p : List (Step M)}
    (h : IsClosedTrail p) : ceilOf good p = good p := by
  unfold ceilOf
  simp only [h, ↓reduceIte]

/-- **The spin one half part of the trace of one step, with the numbers of the closed
walks.** On a slice of sides at least two, with ceilings `good` of the second moments of the
closed trails and `good p ≤ μ p.length`. -/
theorem halfLayer_le_closedWalks (hM : ∀ a, 2 ≤ M a) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (good : List (Step M) → ℝ) (hgood0 : ∀ p, IsClosedTrail p → 0 ≤ good p)
    (hgood : ∀ p, IsClosedTrail p → MomentCeiling w p (good p))
    (μ : ℕ → ℝ) (hμ0 : ∀ n, 0 ≤ μ n) (hgμ : ∀ p, IsClosedTrail p → good p ≤ μ p.length) :
    ∫ V, halfLayer t V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      Real.exp (∑ n ∈ Finset.range (Fintype.card (Link3D M) + 1),
        ((closedWalks M n).card : ℝ) / (2 * n) * (t ^ n * μ n)) *
        ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
  have hnd : (Finset.univ : Finset (Link3D M)).toList.Nodup := Finset.nodup_toList _
  have hall : ∀ e : Link3D M, e ∈ (Finset.univ : Finset (Link3D M)).toList := fun e ↦
    Finset.mem_toList.mpr (Finset.mem_univ e)
  have hlen : (Finset.univ : Finset (Link3D M)).toList.length = Fintype.card (Link3D M) := by
    rw [Finset.length_toList, Finset.card_univ]
  have hc0 : ∀ p : List (Step M), 0 ≤ ceilOf good p := by
    intro p
    unfold ceilOf
    split_ifs with h
    · exact hgood0 p h
    · norm_num
  have hcm : ∀ p : List (Step M), (p.map Prod.fst).Nodup → MomentCeiling w p (ceilOf good p) := by
    intro p _
    unfold ceilOf
    split_ifs with h
    · exact hgood p h
    · exact momentCeiling_four hw hw0 p
  have hcμ : ∀ g : List (Step M), (∃ a, Chained a g a) → (g.map Prod.fst).Nodup → g ≠ [] →
      ceilOf good g ≤ μ g.length := by
    intro g h1 h2 h3
    rw [ceilOf_of_closedTrail good ⟨h1, h2, h3⟩]
    exact hgμ g ⟨h1, h2, h3⟩
  have h1 := halfLayer_le (far_ne_of_two_le hM) ht hw hw0 (ceilOf good) hc0 hcm
    (Finset.univ : Finset (Link3D M)).toList hnd hall
  have h2 := xL_le_sum_closedWalks ht (ceilOf good) μ hμ0 hcμ
    (Finset.univ : Finset (Link3D M)).toList hnd
  rw [hlen] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2)
    (integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V))

end Statement

end

end Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
