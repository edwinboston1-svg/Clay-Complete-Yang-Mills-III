/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExponentOfTheSpinOneHalfTraceWithAFamilyOfClosedTrailsAtTheCoveredLengths4D

/-!
# The exponent of the spin one half part of the trace with families that cover a part of a length

Namespace `Aperanton.ExponentOfTheTraceWithPartialFamilies4D`.

At a length `n` a finite set `S n` of closed walks with no backtracking, of the length `n`, with
different links along each and different sets of links for two of them, need not hold every
closed walk of the length among its lists (the rotations of a member and of its walk in the other
direction, `orbit`). The closed trails of the list that are among the lists of a member are
summed member by member, each member with its own ceiling; the others are counted: with the
members they have disjoint lists of `2 n` walks each inside the closed walks of the length, so
their number is at most `card (closedWalks M n) / (2 n) - card (S n)`.

* `mem_orbit_self`, `length_of_mem_orbit`, `ne_nil_of_mem_orbit`, `isRotated_revWalk`,
  `mem_orbit_trans`: the lists of a walk; a list of a list of `s` is a list of `s`.
* `orbit_disjoint_of_linkSet_ne`, `orbit_disjoint_of_not_mem`: two walks with different sets of
  links have disjoint lists; a walk that is not a list of `s` has lists disjoint from those of
  `s`.
* `sum_le_sum_partial_of_orbits`: for a finite set `R` of closed walks with no backtracking of
  the length `n > 0`, with different links along each and disjoint lists for two of them, and a
  set `S` of such walks with different sets of links:
  `∑ g ∈ R, m g ≤ ∑ s ∈ S, c s + (card (closedWalks M n) / (2 n) - card S) · μ`, when
  `m g ≤ c s` for `g` among the lists of `s`, `m g ≤ μ` for `g` among the lists of no member,
  `c ≥ 0` on `S` and `μ ≥ 0`.
* `sum_rooted_le_sum_partial`: the same for the members of `rooted ℓ` of the length `n`.
* `xL_le_sum_partial_families`: the exponent `xL t m ℓ` with such sets at the lengths of `cov`.
* `halfLayer_le_partial_families`: THE STATEMENT. On a slice of sides at least two, with such
  sets at the lengths of `cov`, a ceiling `c s` of the second moment of every list of a member
  `s`, and ceilings `gen p ≤ μ p.length` of the second moments of all the closed trails: the
  integral of `halfLayer t V` against the weight of the slice is at most the exponential of

      ∑_n t^n · (∑ s ∈ S n, c s + (card (closedWalks M n) / (2 n) - card (S n)) · μ n)

  (at a length that is not in `cov`: `card (closedWalks M n) / (2 n) · μ n`) times the total of
  the weight.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ExponentOfTheTraceWithPartialFamilies4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
open Aperanton.ExponentOfTheTraceWithFamilies4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)

noncomputable section

/-! ## Section 1. The lists of a walk -/

section Orbits

variable {M : Fin 3 → ℕ}

/-- A walk that is not empty is one of its own lists. -/
theorem mem_orbit_self {g : List (Step M)} (hg : g ≠ []) : g ∈ orbit g :=
  mem_orbit_of_isRotated hg (Or.inl (List.IsRotated.refl g))

/-- A list of a walk has the length of the walk. -/
theorem length_of_mem_orbit {g x : List (Step M)} (h : x ∈ orbit g) : x.length = g.length := by
  rcases isRotated_or_of_mem_orbit h with h1 | h1
  · exact h1.perm.length_eq.symm
  · rw [← h1.perm.length_eq, length_revWalk]

theorem ne_nil_of_mem_orbit {g x : List (Step M)} (hg : g ≠ []) (h : x ∈ orbit g) : x ≠ [] := by
  intro hx
  have h1 := length_of_mem_orbit h
  rw [hx, List.length_nil] at h1
  exact hg (List.eq_nil_of_length_eq_zero h1.symm)

/-- The walks in the other direction of two rotations of one another are rotations of one
another. -/
theorem isRotated_revWalk {g x : List (Step M)} (h : List.IsRotated g x) :
    List.IsRotated (revWalk g) (revWalk x) :=
  (h.map revStep).reverse

/-- A list of a list of `s` is a list of `s`. -/
theorem mem_orbit_trans {g x s : List (Step M)} (hs : s ≠ []) (hgx : g ∈ orbit x)
    (hxs : x ∈ orbit s) : g ∈ orbit s := by
  refine mem_orbit_of_isRotated hs ?_
  rcases isRotated_or_of_mem_orbit hxs with h1 | h1
  · rcases isRotated_or_of_mem_orbit hgx with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr ((isRotated_revWalk h1).trans h2)
  · rcases isRotated_or_of_mem_orbit hgx with h2 | h2
    · exact Or.inr (h1.trans h2)
    · have h3 := isRotated_revWalk h1
      rw [revWalk_revWalk] at h3
      exact Or.inl (h3.trans h2)

/-- Two walks with different sets of links have disjoint lists. -/
theorem orbit_disjoint_of_linkSet_ne {s s' : List (Step M)} (h : linkSet s ≠ linkSet s') :
    Disjoint (orbit s) (orbit s') :=
  Finset.disjoint_left.mpr fun _ hx hx' ↦
    h ((linkSet_of_mem_orbit hx).symm.trans (linkSet_of_mem_orbit hx'))

/-- A walk that is not one of the lists of `s` has lists disjoint from the lists of `s`. -/
theorem orbit_disjoint_of_not_mem {g s : List (Step M)} (hg : g ≠ []) (hs : s ≠ [])
    (h : g ∉ orbit s) : Disjoint (orbit g) (orbit s) :=
  Finset.disjoint_left.mpr fun _ hx hx' ↦
    h (mem_orbit_trans hs (mem_orbit_symm (ne_nil_of_mem_orbit hg hx) hx) hx')

end Orbits

/-! ## Section 2. The sum over the closed trails of a length, with a set that covers a part -/

section Partial

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- For a finite set `R` of closed walks with no backtracking of the length `n > 0`, with
different links along each and disjoint lists for two of them, and a finite set `S` of such
walks with different sets of links: the members of `R` among the lists of a member of `S` are
summed member by member of `S`, and the others are at most
`card (closedWalks M n) / (2 n) - card S`. -/
theorem sum_le_sum_partial_of_orbits {n : ℕ} (hn : 0 < n) (R S : Finset (List (Step M)))
    (hRc : ∀ g ∈ R, g.length = n ∧ ClosedNB g ∧ (g.map Prod.fst).Nodup)
    (hRne : ∀ g ∈ R, g ≠ [])
    (hRd : ∀ g ∈ R, ∀ g' ∈ R, g ≠ g' → Disjoint (orbit g) (orbit g'))
    (hS : ∀ s ∈ S, s.length = n ∧ ClosedNB s ∧ (s.map Prod.fst).Nodup)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, linkSet s = linkSet s' → s = s')
    (m c : List (Step M) → ℝ) (μ : ℝ) (hμ0 : 0 ≤ μ) (hc0 : ∀ s ∈ S, 0 ≤ c s)
    (hmc : ∀ g ∈ R, ∀ s ∈ S, g ∈ orbit s → m g ≤ c s)
    (hmμ : ∀ g ∈ R, (∀ s ∈ S, g ∉ orbit s) → m g ≤ μ) :
    ∑ g ∈ R, m g ≤
      ∑ s ∈ S, c s + (((closedWalks M n).card : ℝ) / (2 * n) - S.card) * μ := by
  classical
  have hsplit : ∑ g ∈ R, m g =
      ∑ g ∈ R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s), m g +
        ∑ g ∈ R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s), m g :=
    (Finset.sum_filter_add_sum_filter_not R _ m).symm
  have hS_ne : ∀ s ∈ S, s ≠ [] := fun s hs h0 ↦ by
    have h1 := (hS s hs).1
    rw [h0, List.length_nil] at h1
    omega
  -- the members among the lists of a member of `S`
  have h1 : ∑ g ∈ R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s), m g ≤ ∑ s ∈ S, c s := by
    have hex : ∀ g ∈ R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s), ∃ s ∈ S, g ∈ orbit s :=
      fun g hg ↦ (Finset.mem_filter.mp hg).2
    choose! σ hσS hσo using hex
    have hinj : Set.InjOn σ
        (R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s) : Set (List (Step M))) := by
      intro g hg g' hg' h
      have hg1 := Finset.mem_coe.mp hg
      have hg1' := Finset.mem_coe.mp hg'
      have hgR : g ∈ R := (Finset.mem_filter.mp hg1).1
      have hgR' : g' ∈ R := (Finset.mem_filter.mp hg1').1
      by_contra hne
      have h1 : σ g ∈ orbit g := mem_orbit_symm (hRne g hgR) (hσo g hg1)
      have h2 : σ g ∈ orbit g' := by
        rw [h]
        exact mem_orbit_symm (hRne g' hgR') (hσo g' hg1')
      exact Finset.disjoint_left.mp (hRd g hgR g' hgR' hne) h1 h2
    have himg : (R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s)).image σ ⊆ S := by
      intro s hs
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
      exact hσS g hg
    calc ∑ g ∈ R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s), m g
        ≤ ∑ g ∈ R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s), c (σ g) :=
          Finset.sum_le_sum fun g hg ↦
            hmc g (Finset.mem_filter.mp hg).1 (σ g) (hσS g hg) (hσo g hg)
      _ = ∑ s ∈ (R.filter (fun g ↦ ∃ s ∈ S, g ∈ orbit s)).image σ, c s :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ s ∈ S, c s :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun s hs _ ↦ hc0 s hs
  -- the number of the others
  have hdisj : Disjoint (R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s)) S :=
    Finset.disjoint_left.mpr fun g hg hgS ↦
      (Finset.mem_filter.mp hg).2 ⟨g, hgS, mem_orbit_self (hS_ne g hgS)⟩
  have hcount : 2 * n * ((R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s)) ∪ S).card ≤
      (closedWalks M n).card := by
    refine two_mul_card_le_of_orbits _ (fun g hg ↦ ?_) fun g hg g' hg' hne ↦ ?_
    · rcases Finset.mem_union.mp hg with h | h
      · exact hRc g (Finset.mem_filter.mp h).1
      · exact hS g h
    · rcases Finset.mem_union.mp hg with h | h
      · rcases Finset.mem_union.mp hg' with h' | h'
        · exact hRd g (Finset.mem_filter.mp h).1 g' (Finset.mem_filter.mp h').1 hne
        · exact orbit_disjoint_of_not_mem (hRne g (Finset.mem_filter.mp h).1) (hS_ne g' h')
            fun ho ↦ (Finset.mem_filter.mp h).2 ⟨g', h', ho⟩
      · rcases Finset.mem_union.mp hg' with h' | h'
        · exact (orbit_disjoint_of_not_mem (hRne g' (Finset.mem_filter.mp h').1)
            (hS_ne g h) fun ho ↦ (Finset.mem_filter.mp h').2 ⟨g, h, ho⟩).symm
        · exact orbit_disjoint_of_linkSet_ne fun hl ↦ hne (hSd g h g' h' hl)
  have hcard : ((R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s)).card : ℝ) ≤
      ((closedWalks M n).card : ℝ) / (2 * n) - S.card := by
    rw [Finset.card_union_of_disjoint hdisj] at hcount
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn' : (0 : ℝ) < 2 * n := by linarith
    have h : ((2 * n * ((R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s)).card + S.card) : ℕ) : ℝ) ≤
        ((closedWalks M n).card : ℝ) := Nat.cast_le.mpr hcount
    push_cast at h
    rw [le_sub_iff_add_le, le_div_iff₀ hn']
    linarith
  have h2 : ∑ g ∈ R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s), m g ≤
      ((R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s)).card : ℝ) * μ := by
    have h := Finset.sum_le_sum (s := R.filter (fun g ↦ ¬ ∃ s ∈ S, g ∈ orbit s)) (f := m)
      (g := fun _ ↦ μ) fun g hg ↦
        hmμ g (Finset.mem_filter.mp hg).1 fun s hs ho ↦
          (Finset.mem_filter.mp hg).2 ⟨s, hs, ho⟩
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  rw [hsplit]
  exact add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right hcard hμ0))

/-- **The closed trails of the list of a length, with a set that covers a part of the
length.** -/
theorem sum_rooted_le_sum_partial (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) {n : ℕ} (hn : 0 < n)
    (S : Finset (List (Step M)))
    (hS : ∀ s ∈ S, s.length = n ∧ ClosedNB s ∧ (s.map Prod.fst).Nodup)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, linkSet s = linkSet s' → s = s')
    (m c : List (Step M) → ℝ) (μ : ℝ) (hμ0 : 0 ≤ μ) (hc0 : ∀ s ∈ S, 0 ≤ c s)
    (hmc : ∀ g ∈ rooted ℓ, g.length = n → ∀ s ∈ S, g ∈ orbit s → m g ≤ c s)
    (hmμ : ∀ g ∈ rooted ℓ, g.length = n → (∀ s ∈ S, g ∉ orbit s) → m g ≤ μ) :
    ∑ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), m g ≤
      ∑ s ∈ S, c s + (((closedWalks M n).card : ℝ) / (2 * n) - S.card) * μ :=
  sum_le_sum_partial_of_orbits hn _ S
    (fun g hg ↦ by
      obtain ⟨hgr, hlen⟩ := Finset.mem_filter.mp hg
      obtain ⟨⟨a, ha⟩, hndg, -, -⟩ := rooted_spec ℓ hnd g hgr
      exact ⟨hlen, closedNB_of_chained ha hndg, hndg⟩)
    (fun g hg ↦ (rooted_spec ℓ hnd g (Finset.mem_filter.mp hg).1).2.2.2)
    (fun g hg g' hg' hne ↦ rooted_orbit_disjoint ℓ hnd g (Finset.mem_filter.mp hg).1 g'
      (Finset.mem_filter.mp hg').1 hne)
    hS hSd m c μ hμ0 hc0
    (fun g hg s hs ho ↦
      hmc g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2 s hs ho)
    (fun g hg hno ↦ hmμ g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2 hno)

/-- **The exponent with sets that cover a part of a length.** For `t ≥ 0`: at a length of `cov`
the closed trails of the list among the lists of a member of `S n` are summed member by member,
each with the ceiling `c s`, and the others are counted with the ceiling `μ n`; at another
length all are counted with the ceiling `μ n`. -/
theorem xL_le_sum_partial_families {t : ℝ} (ht : 0 ≤ t) (m : List (Step M) → ℝ)
    (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) (cov : Finset ℕ)
    (S : ℕ → Finset (List (Step M))) (c : List (Step M) → ℝ) (μ : ℕ → ℝ)
    (hμ0 : ∀ n, 0 ≤ μ n) (hcov0 : ∀ n ∈ cov, 0 < n)
    (hS : ∀ n ∈ cov, ∀ s ∈ S n, s.length = n ∧ ClosedNB s ∧ (s.map Prod.fst).Nodup)
    (hSd : ∀ n ∈ cov, ∀ s ∈ S n, ∀ s' ∈ S n, linkSet s = linkSet s' → s = s')
    (hc0 : ∀ n ∈ cov, ∀ s ∈ S n, 0 ≤ c s)
    (hmc : ∀ g ∈ rooted ℓ, g.length ∈ cov → ∀ s ∈ S g.length, g ∈ orbit s → m g ≤ c s)
    (hmμ : ∀ g ∈ rooted ℓ, (g.length ∈ cov → ∀ s ∈ S g.length, g ∉ orbit s) →
      m g ≤ μ g.length) :
    xL t m ℓ ≤ ∑ n ∈ Finset.range (ℓ.length + 1),
      t ^ n * (if n ∈ cov then
          ∑ s ∈ S n, c s + (((closedWalks M n).card : ℝ) / (2 * n) - (S n).card) * μ n
        else ((closedWalks M n).card : ℝ) / (2 * n) * μ n) := by
  have hmaps : ∀ g ∈ rooted ℓ, g.length ∈ Finset.range (ℓ.length + 1) := fun g hg ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (rooted_length_le ℓ hnd hg))
  rw [xL_eq_sum t m ℓ hnd, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hconst : ∑ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), t ^ g.length * m g =
      t ^ n * ∑ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), m g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hconst]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht n)
  by_cases hn : n ∈ cov
  · simp only [hn, ↓reduceIte]
    refine sum_rooted_le_sum_partial ℓ hnd (hcov0 n hn) (S n) (hS n hn) (hSd n hn) m c (μ n)
      (hμ0 n) (hc0 n hn) ?_ ?_
    · intro g hg hlen s hs ho
      subst hlen
      exact hmc g hg hn s hs ho
    · intro g hg hlen hno
      subst hlen
      exact hmμ g hg fun _ ↦ hno
  · simp only [hn, ↓reduceIte]
    have h1 : ∑ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), m g ≤
        ∑ _g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), μ n :=
      Finset.sum_le_sum fun g hg ↦ by
        obtain ⟨hgr, hlen⟩ := Finset.mem_filter.mp hg
        have h := hmμ g hgr fun hc ↦ absurd (hlen ▸ hc) hn
        rw [hlen] at h
        exact h
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (card_rooted_le_div ℓ hnd n) (hμ0 n))

/-- **The spin one half part of the trace of one step, with sets that cover a part of a
length.** On a slice of sides at least two. At every length `n` of `cov` the members of `S n`
are closed walks with no backtracking of the length `n > 0`, with different links along each and
different sets of links for two of them, and `c s` is a ceiling of the second moment of every
list of the member `s`; `gen p ≤ μ p.length` is a ceiling of the second moment of every closed
trail `p`. -/
theorem halfLayer_le_partial_families (hM : ∀ a, 2 ≤ M a) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (cov : Finset ℕ) (S : ℕ → Finset (List (Step M))) (c : List (Step M) → ℝ)
    (hcov0 : ∀ n ∈ cov, 0 < n)
    (hS : ∀ n ∈ cov, ∀ s ∈ S n, s.length = n ∧ ClosedNB s ∧ (s.map Prod.fst).Nodup)
    (hSd : ∀ n ∈ cov, ∀ s ∈ S n, ∀ s' ∈ S n, linkSet s = linkSet s' → s = s')
    (hc0 : ∀ n ∈ cov, ∀ s ∈ S n, 0 ≤ c s)
    (hc : ∀ n ∈ cov, ∀ s ∈ S n, ∀ x ∈ orbit s, MomentCeiling w x (c s))
    (gen : List (Step M) → ℝ) (hgen0 : ∀ p, IsClosedTrail p → 0 ≤ gen p)
    (hgen : ∀ p, IsClosedTrail p → MomentCeiling w p (gen p))
    (μ : ℕ → ℝ) (hμ0 : ∀ n, 0 ≤ μ n)
    (hgμ : ∀ p, IsClosedTrail p → gen p ≤ μ p.length) :
    ∫ V, halfLayer t V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      Real.exp (∑ n ∈ Finset.range (Fintype.card (Link3D M) + 1),
        t ^ n * (if n ∈ cov then
            ∑ s ∈ S n, c s + (((closedWalks M n).card : ℝ) / (2 * n) - (S n).card) * μ n
          else ((closedWalks M n).card : ℝ) / (2 * n) * μ n)) *
        ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
  classical
  -- the closed trails among the lists of a member, and a member for each
  obtain ⟨Fam, hFam⟩ : ∃ Fam : List (Step M) → Prop, ∀ p, Fam p ↔
      (p.length ∈ cov ∧ ∃ s ∈ S p.length, p ∈ orbit s) := ⟨_, fun _ ↦ Iff.rfl⟩
  have hex : ∀ p : List (Step M), Fam p → ∃ s, s ∈ S p.length ∧ p ∈ orbit s := by
    intro p hp
    obtain ⟨-, s, hs, ho⟩ := (hFam p).mp hp
    exact ⟨s, hs, ho⟩
  choose! σ hσS hσo using hex
  -- the ceiling of every walk
  obtain ⟨m, hm⟩ : ∃ m : List (Step M) → ℝ, ∀ p, m p =
      if IsClosedTrail p then (if Fam p then c (σ p) else gen p) else 4 :=
    ⟨_, fun _ ↦ rfl⟩
  have hm0 : ∀ p : List (Step M), 0 ≤ m p := by
    intro p
    rw [hm p]
    split_ifs with h1 h2
    · exact hc0 p.length ((hFam p).mp h2).1 (σ p) (hσS p h2)
    · exact hgen0 p h1
    · norm_num
  have hmc : ∀ p : List (Step M), (p.map Prod.fst).Nodup → MomentCeiling w p (m p) := by
    intro p _
    rw [hm p]
    split_ifs with h1 h2
    · exact hc p.length ((hFam p).mp h2).1 (σ p) (hσS p h2) p (hσo p h2)
    · exact hgen p h1
    · exact momentCeiling_four hw hw0 p
  -- the list of all links
  have hnd : (Finset.univ : Finset (Link3D M)).toList.Nodup := Finset.nodup_toList _
  have hall : ∀ e : Link3D M, e ∈ (Finset.univ : Finset (Link3D M)).toList := fun e ↦
    Finset.mem_toList.mpr (Finset.mem_univ e)
  have hlen : (Finset.univ : Finset (Link3D M)).toList.length = Fintype.card (Link3D M) := by
    rw [Finset.length_toList, Finset.card_univ]
  have hct : ∀ g ∈ rooted (Finset.univ : Finset (Link3D M)).toList, IsClosedTrail g :=
    fun g hg ↦ by
      obtain ⟨h1, h2, -, h4⟩ := rooted_spec _ hnd g hg
      exact ⟨h1, h2, h4⟩
  have h1 := halfLayer_le (far_ne_of_two_le hM) ht hw hw0 m hm0 hmc
    (Finset.univ : Finset (Link3D M)).toList hnd hall
  have h2 := xL_le_sum_partial_families ht m (Finset.univ : Finset (Link3D M)).toList hnd cov
    S c μ hμ0 hcov0 hS hSd hc0
    (fun g hg hl s hs ho ↦ by
      have hg' := hct g hg
      have hF : Fam g := (hFam g).mpr ⟨hl, s, hs, ho⟩
      have hσ : σ g = s := hSd g.length hl (σ g) (hσS g hF) s hs
        ((linkSet_of_mem_orbit (hσo g hF)).symm.trans (linkSet_of_mem_orbit ho))
      rw [hm g]
      simp only [hg', hF, ↓reduceIte]
      rw [hσ])
    (fun g hg hno ↦ by
      have hg' := hct g hg
      have hF : ¬ Fam g := fun hF ↦ by
        obtain ⟨hl, s, hs, ho⟩ := (hFam g).mp hF
        exact hno hl s hs ho
      rw [hm g]
      simp only [hg', hF, ↓reduceIte]
      exact hgμ g hg')
  rw [hlen] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2)
    (integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V))

end Partial

end

end Aperanton.ExponentOfTheTraceWithPartialFamilies4D
