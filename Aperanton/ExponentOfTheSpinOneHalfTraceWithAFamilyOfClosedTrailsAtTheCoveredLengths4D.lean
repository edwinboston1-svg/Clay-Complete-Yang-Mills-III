/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExponentOfTheSpinOneHalfTraceAsASumOverRootedClosedTrailsAndTheNumbersOfClosedWalks4D

/-!
# The exponent of the spin one half part of the trace with a family of closed trails at the
covered lengths

Namespace `Aperanton.ExponentOfTheTraceWithFamilies4D`.

At a length `n` a finite set `S n` of closed trails COVERS the length when every closed walk
with no backtracking of the length `n` is one of the lists of a member (a rotation of the
member or of its walk in the other direction, `orbit`). At a covered length the sum over the
closed trails of the list is taken member by member, each member of the family with its own
ceiling; at the other lengths it is taken with the number of the closed walks and one ceiling
for the length.

* `mem_orbit_of_isRotated`, `mem_orbit_symm`: a list of a walk has the walk among its lists.
* `sum_le_sum_family_of_orbits`: for a finite set `R` of closed walks with no backtracking of
  the length `n`, every two with disjoint lists, and a family `S` that covers the length:
  `∑ g ∈ R, m g ≤ ∑ s ∈ S, c s` when `m g ≤ c s` for `g` among the lists of `s` and `c ≥ 0`.
* `sum_rooted_le_sum_family`: the same for the members of `rooted ℓ` of the length `n`.
* `xL_le_sum_families`: the exponent `xL t m ℓ` is at most the sum over `n ≤ ℓ.length` of `t ^ n`
  times `∑ s ∈ S n, c s` at a covered length and `card (closedWalks M n) / (2 n) * μ n` at
  another length.
* `halfLayer_le_families`: THE STATEMENT. On a slice of sides at least two, with families that
  cover the lengths of `cov`, of members with different sets of links, a ceiling `c s` of the
  second moment of every list of a member `s`, and ceilings `gen p ≤ μ p.length` of the second
  moments of the closed trails of the other lengths: the integral of `halfLayer t V` against the
  weight of the slice is at most the exponential of that sum times the total of the weight.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ExponentOfTheTraceWithFamilies4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)

noncomputable section

/-! ## Section 1. A list of a walk has the walk among its lists -/

section Orbits

variable {M : Fin 3 → ℕ}

theorem mem_orbit_of_isRotated {g x : List (Step M)} (hg : g ≠ [])
    (h : List.IsRotated g x ∨ List.IsRotated (revWalk g) x) : x ∈ orbit g := by
  have hpos : 0 < g.length := List.length_pos_iff.mpr hg
  unfold orbit
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨k % g.length, Finset.mem_range.mpr (Nat.mod_lt _ hpos), List.rotate_mod g k⟩))
  · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨k % g.length, Finset.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩))
    have h := List.rotate_mod (revWalk g) k
    rw [length_revWalk] at h
    exact h

/-- A walk that is not empty and is one of the lists of a walk `s` has `s` among its lists. -/
theorem mem_orbit_symm {g s : List (Step M)} (hg : g ≠ []) (h : g ∈ orbit s) :
    s ∈ orbit g := by
  refine mem_orbit_of_isRotated hg ?_
  rcases isRotated_or_of_mem_orbit h with h1 | h1
  · exact Or.inl h1.symm
  · have h2 : List.IsRotated (revWalk (revWalk s)) (revWalk g) := (h1.map revStep).reverse
    rw [revWalk_revWalk] at h2
    exact Or.inr h2.symm

end Orbits

/-! ## Section 2. The sum over the closed trails of a covered length, member by member -/

section Covered

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- For a finite set `R` of closed walks with no backtracking of the length `n`, not empty and
every two with disjoint lists, and a finite set `S` such that every closed walk with no
backtracking of the length `n` is one of the lists of a member of `S`: the sum of `m` over `R` is
at most the sum of `c` over `S`, when `m g ≤ c s` for `g` among the lists of `s` and `c` is not
negative on `S`. -/
theorem sum_le_sum_family_of_orbits {n : ℕ} (R S : Finset (List (Step M)))
    (hRc : ∀ g ∈ R, g ∈ closedWalks M n) (hRne : ∀ g ∈ R, g ≠ [])
    (hRd : ∀ g ∈ R, ∀ g' ∈ R, g ≠ g' → Disjoint (orbit g) (orbit g'))
    (hcov : ∀ x ∈ closedWalks M n, ∃ s ∈ S, x ∈ orbit s)
    (m c : List (Step M) → ℝ) (hc0 : ∀ s ∈ S, 0 ≤ c s)
    (hmc : ∀ g ∈ R, ∀ s ∈ S, g ∈ orbit s → m g ≤ c s) :
    ∑ g ∈ R, m g ≤ ∑ s ∈ S, c s := by
  classical
  choose! σ hσS hσo using hcov
  have hinj : Set.InjOn σ (R : Set (List (Step M))) := by
    intro g hg g' hg' h
    have hgR : g ∈ R := Finset.mem_coe.mp hg
    have hgR' : g' ∈ R := Finset.mem_coe.mp hg'
    by_contra hne
    have h1 : σ g ∈ orbit g := mem_orbit_symm (hRne g hgR) (hσo g (hRc g hgR))
    have h2 : σ g ∈ orbit g' := by
      rw [h]
      exact mem_orbit_symm (hRne g' hgR') (hσo g' (hRc g' hgR'))
    exact Finset.disjoint_left.mp (hRd g hgR g' hgR' hne) h1 h2
  have himg : R.image σ ⊆ S := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    exact hσS g (hRc g hg)
  calc ∑ g ∈ R, m g ≤ ∑ g ∈ R, c (σ g) :=
        Finset.sum_le_sum fun g hg ↦
          hmc g hg (σ g) (hσS g (hRc g hg)) (hσo g (hRc g hg))
    _ = ∑ s ∈ R.image σ, c s := (Finset.sum_image hinj).symm
    _ ≤ ∑ s ∈ S, c s :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun s hs _ ↦ hc0 s hs

/-- **The closed trails of the list of a covered length, member by member.** -/
theorem sum_rooted_le_sum_family (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) {n : ℕ}
    (S : Finset (List (Step M)))
    (hcov : ∀ x ∈ closedWalks M n, ∃ s ∈ S, x ∈ orbit s)
    (m c : List (Step M) → ℝ) (hc0 : ∀ s ∈ S, 0 ≤ c s)
    (hmc : ∀ g ∈ rooted ℓ, g.length = n → ∀ s ∈ S, g ∈ orbit s → m g ≤ c s) :
    ∑ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), m g ≤ ∑ s ∈ S, c s :=
  sum_le_sum_family_of_orbits _ S
    (fun g hg ↦ by
      obtain ⟨hgr, hlen⟩ := Finset.mem_filter.mp hg
      obtain ⟨⟨a, ha⟩, hndg, -, -⟩ := rooted_spec ℓ hnd g hgr
      exact mem_closedWalks.mpr ⟨hlen, closedNB_of_chained ha hndg⟩)
    (fun g hg ↦ (rooted_spec ℓ hnd g (Finset.mem_filter.mp hg).1).2.2.2)
    (fun g hg g' hg' hne ↦ rooted_orbit_disjoint ℓ hnd g (Finset.mem_filter.mp hg).1 g'
      (Finset.mem_filter.mp hg').1 hne)
    hcov m c hc0
    (fun g hg s hs ho ↦
      hmc g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2 s hs ho)

/-- **The exponent with families at the covered lengths.** For `t ≥ 0`: at a length of `cov`
the closed trails of the list are summed member by member of the family `S n`, each with the
ceiling `c s`; at another length with the number of the closed walks and the ceiling `μ n`. -/
theorem xL_le_sum_families {t : ℝ} (ht : 0 ≤ t) (m : List (Step M) → ℝ)
    (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) (cov : Finset ℕ)
    (S : ℕ → Finset (List (Step M))) (c : List (Step M) → ℝ) (μ : ℕ → ℝ)
    (hμ0 : ∀ n, 0 ≤ μ n)
    (hcov : ∀ n ∈ cov, ∀ x ∈ closedWalks M n, ∃ s ∈ S n, x ∈ orbit s)
    (hc0 : ∀ n ∈ cov, ∀ s ∈ S n, 0 ≤ c s)
    (hmc : ∀ g ∈ rooted ℓ, g.length ∈ cov → ∀ s ∈ S g.length, g ∈ orbit s → m g ≤ c s)
    (hmμ : ∀ g ∈ rooted ℓ, g.length ∉ cov → m g ≤ μ g.length) :
    xL t m ℓ ≤ ∑ n ∈ Finset.range (ℓ.length + 1),
      t ^ n * (if n ∈ cov then ∑ s ∈ S n, c s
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
    refine sum_rooted_le_sum_family ℓ hnd (S n) (hcov n hn) m c (hc0 n hn) ?_
    intro g hg hlen s hs ho
    subst hlen
    exact hmc g hg hn s hs ho
  · simp only [hn, ↓reduceIte]
    have h1 : ∑ g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), m g ≤
        ∑ _g ∈ (rooted ℓ).filter (fun g ↦ g.length = n), μ n :=
      Finset.sum_le_sum fun g hg ↦ by
        obtain ⟨hgr, hlen⟩ := Finset.mem_filter.mp hg
        have h := hmμ g hgr (by rw [hlen]; exact hn)
        rw [hlen] at h
        exact h
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (card_rooted_le_div ℓ hnd n) (hμ0 n))

/-- **The spin one half part of the trace of one step, with families at the covered
lengths.** On a slice of sides at least two. At every length `n` of `cov` the family `S n`
covers the length, its members have different sets of links, and `c s` is a ceiling of the
second moment of every list of the member `s`; at the other lengths `gen p ≤ μ p.length` is a
ceiling of the second moment of the closed trail `p`. -/
theorem halfLayer_le_families (hM : ∀ a, 2 ≤ M a) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (cov : Finset ℕ) (S : ℕ → Finset (List (Step M))) (c : List (Step M) → ℝ)
    (hcov : ∀ n ∈ cov, ∀ x ∈ closedWalks M n, ∃ s ∈ S n, x ∈ orbit s)
    (hSd : ∀ n ∈ cov, ∀ s ∈ S n, ∀ s' ∈ S n, linkSet s = linkSet s' → s = s')
    (hc0 : ∀ n ∈ cov, ∀ s ∈ S n, 0 ≤ c s)
    (hc : ∀ n ∈ cov, ∀ s ∈ S n, ∀ x ∈ orbit s, MomentCeiling w x (c s))
    (gen : List (Step M) → ℝ) (hgen0 : ∀ p, IsClosedTrail p → 0 ≤ gen p)
    (hgen : ∀ p, IsClosedTrail p → p.length ∉ cov → MomentCeiling w p (gen p))
    (μ : ℕ → ℝ) (hμ0 : ∀ n, 0 ≤ μ n)
    (hgμ : ∀ p, IsClosedTrail p → p.length ∉ cov → gen p ≤ μ p.length) :
    ∫ V, halfLayer t V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      Real.exp (∑ n ∈ Finset.range (Fintype.card (Link3D M) + 1),
        t ^ n * (if n ∈ cov then ∑ s ∈ S n, c s
          else ((closedWalks M n).card : ℝ) / (2 * n) * μ n)) *
        ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
  classical
  -- a member of the family for every closed trail of a covered length
  have hex : ∀ p : List (Step M), IsClosedTrail p ∧ p.length ∈ cov →
      ∃ s, s ∈ S p.length ∧ p ∈ orbit s := by
    rintro p ⟨⟨⟨a, ha⟩, hndp, -⟩, hlen⟩
    obtain ⟨s, hs, ho⟩ := hcov p.length hlen p
      (mem_closedWalks.mpr ⟨rfl, closedNB_of_chained ha hndp⟩)
    exact ⟨s, hs, ho⟩
  choose! σ hσS hσo using hex
  -- the ceiling of every walk
  obtain ⟨m, hm⟩ : ∃ m : List (Step M) → ℝ, ∀ p, m p =
      if IsClosedTrail p then (if p.length ∈ cov then c (σ p) else gen p) else 4 :=
    ⟨_, fun _ ↦ rfl⟩
  have hm0 : ∀ p : List (Step M), 0 ≤ m p := by
    intro p
    rw [hm p]
    split_ifs with h1 h2
    · exact hc0 p.length h2 (σ p) (hσS p ⟨h1, h2⟩)
    · exact hgen0 p h1
    · norm_num
  have hmc : ∀ p : List (Step M), (p.map Prod.fst).Nodup → MomentCeiling w p (m p) := by
    intro p _
    rw [hm p]
    split_ifs with h1 h2
    · exact hc p.length h2 (σ p) (hσS p ⟨h1, h2⟩) p (hσo p ⟨h1, h2⟩)
    · exact hgen p h1 h2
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
  have h2 := xL_le_sum_families ht m (Finset.univ : Finset (Link3D M)).toList hnd cov S c μ
    hμ0 hcov hc0
    (fun g hg hl s hs ho ↦ by
      have hg' := hct g hg
      have hσ : σ g = s := hSd g.length hl (σ g) (hσS g ⟨hg', hl⟩) s hs
        ((linkSet_of_mem_orbit (hσo g ⟨hg', hl⟩)).symm.trans (linkSet_of_mem_orbit ho))
      rw [hm g]
      simp only [hg', hl, ↓reduceIte]
      rw [hσ])
    (fun g hg hl ↦ by
      have hg' := hct g hg
      rw [hm g]
      simp only [hg', hl, ↓reduceIte]
      exact hgμ g hg' hl)
  rw [hlen] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2)
    (integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V))

end Covered

end

end Aperanton.ExponentOfTheTraceWithFamilies4D
