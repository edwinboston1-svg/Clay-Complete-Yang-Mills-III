/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundOfAProductOfTracesOfWordsOfSU2OverAFamilyOfTrails4D

/-!
# The line or the level at every link of a word of SU(2), and a factor for every finite set of links

## What it binds
`WordBound`, `wordBound_step`, `wordBound_two`, `wordBound_mono`, `wordBound_of_goodOff`,
`GoodOff`, `incid`, `nbhd`, `plaqLinkSet`, `prod_le_prod_of_subset_of_one_le_real` of root
1998; `su2Level_re_eq`, `su2Level_norm_eq`, `su2Level_four_norm_le`, `su2_wordBound_step` of
root 2007; `norm_integral_family_le` of root 2010; `spinLevel_one_mono`,
`spinLevel_one_nonneg` of root 1999; `MutuallyFree`, `exists_mutuallyFree_subset` of root
1972; `spatW`, `sliceHaar3D` (the law of the slice) and `wilsonP` of
`Aperanton.LayerBlockSplit4D` at `charPlaq SU2Group su2FundRep` (Wilson's weight of SU(2), the
weight of the hypothesis `h` of `su2_first_rung_from_tenth_of_centred`, root 1976).

## The statement it supplies
The chain of root 2007 gives the factor `27/40` for every link of a set of links in which
every link has at most one later link on its squares. This module gives a factor for every
finite set of links, with no hypothesis on its shape, and a rule that takes, at every link,
the better of two steps: the line of root 2007, which keeps the factors of the links on the
other squares, or the level at four couplings, which gives up the links on the squares at the
link.

## What it proves
* `su2Level_re_abs_le`: for `0 ≤ β ≤ 32957/100000` and `0 ≤ r ≤ 4` the real part of the level
  at `β r` is at most `5251/10000` in size.
* `su2_wordBound_level_step`: for a link `e` of `T`, a bound `K` of the words over `T` less
  the links of the squares at `e` gives the bound `(5251/10000) K` of the words over `T`.
* `goodOff_mono`, `wordBound_of_subset`: a bound of the words over a subset of `T` is a bound
  of the words over `T`.
* `sdiff_nbhd_of_mutuallyFree`, `su2_wordBound_free`: for a set of which no square holds two
  links, the bound `2 (5251/10000) ^ card T`.
* `su2_wordBound_quarter`: for every finite set `T` of links, the bound `2 (5251/10000) ^ n`
  with `card T ≤ 4 n`.
* `su2_wordBound_peel_two`, `su2_wordBound_ranked_two`: with a number `lam x` of `(0, 1]` for
  every link, if every link takes the line or the level, the bound `2` times the product of
  the `lam x` over `T`.
* `su2_norm_integral_family_free_le`, `su2_norm_integral_family_quarter_le`: the same bounds
  for the product of the traces of a family of walks.

## From which hypotheses
`0 ≤ β ≤ 32957/100000` for the level, `32956/100000 ≤ β ≤ 32957/100000` for the line; the
sides of the slice are even; the function `Φ` is continuous and does not see the links of `T`.

## The domain of the theorems
SU(2) with the defining representation at Wilson's weight; every slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.LineOrLevelOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree exists_mutuallyFree_subset)
open Aperanton.LinkOfSU2OnTheSlice4D (su2Level)
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_mono spinLevel_one_nonneg)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D
open Aperanton.LevelOfSU2NearALine4D (su2Level_re_eq su2Level_norm_eq su2Level_four_norm_le
  su2_wordBound_step)
open Aperanton.FamilyOfTrailsOfSU2OnTheSlice4D (norm_integral_family_le)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The level on the whole interval -/

section Level

/-- For `0 ≤ β ≤ 32957/100000` and `0 ≤ r ≤ 4` the real part of the level at `β r` is at most
`5251/10000` in size: the level rises with the tilt, and `β r ≤ 4 β`. -/
theorem su2Level_re_abs_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    |(su2Level (β * r)).re - 0 * r| ≤ 5251 / 10000 := by
  have h0 : 0 ≤ β * r := mul_nonneg hβ0 hr0
  have h4 : β * r ≤ β * 4 := mul_le_mul_of_nonneg_left hr4 hβ0
  have h1 : β * r ≤ 4 * β := by linarith
  have h2 := su2Level_four_norm_le hβ0 hβ2
  rw [su2Level_norm_eq (by linarith : (0 : ℝ) ≤ 4 * β)] at h2
  rw [zero_mul, sub_zero, su2Level_re_eq, abs_of_nonneg (spinLevel_one_nonneg h0)]
  exact (spinLevel_one_mono h1).trans h2

end Level

/-! ## Section 2. The level step, and the bound of a subset -/

section Steps

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- **The level step.** For `0 ≤ β ≤ 32957/100000` and a link `e` of `T`: a bound `K0` of the
words over `T` less the links of the squares at `e` gives the bound `(5251/10000) K0` of the
words over `T`. It is the step of one more link of root 1998 with the line of slope zero. -/
theorem su2_wordBound_level_step (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)} {e : Link3D M} (he : e ∈ T) {K0 : ℝ}
    (hK0 : WordBound β (T \ nbhd e) K0) : WordBound β T (5251 / 10000 * K0) := by
  have h := wordBound_step hM (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 5251 / 10000)
    (su2Level_re_abs_le hβ0 hβ2) he (K := fun _ ↦ 2)
    (fun q _ ↦ wordBound_two β (T \ plaqLinkSet q.1)) hK0
  rw [zero_mul, zero_add] at h
  exact h

end Steps

section Subsets

variable {M : Fin 3 → ℕ}

/-- A good word is good off every set. -/
theorem goodOff_mono {S : Finset (Link3D M)} {l : List (Letter M)} (h : GoodOff ∅ l) :
    GoodOff S l :=
  ⟨h.1, fun F hF ↦ ⟨(h.2 F hF).1, fun e he _ V x ↦
    (h.2 F hF).2 e he (Finset.notMem_empty e) V x⟩⟩

end Subsets

section Free

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- **The bound of a subset.** A bound of the words over a subset `T'` of `T` is a bound of
the words over `T`: the slots of the links of `T` off `T'` are turned into matrix
functions. -/
theorem wordBound_of_subset {β K : ℝ} {T' T : Finset (Link3D M)} (hsub : T' ⊆ T)
    (h : WordBound β T' K) : WordBound β T K := by
  intro l hl hT Φ hΦc hΦ
  exact wordBound_of_goodOff h (goodOff_mono (S := T \ T') hl)
    (fun e ↦ by
      rw [hT e, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        exact h2 ⟨h1, h3⟩
      · intro h3
        exact ⟨hsub h3, fun h4 ↦ h4.2 h3⟩) hΦc fun e he ↦ hΦ e (hsub he)

open Classical in
/-- In a set of which no square holds two links, the squares at a link of the set hold no
other link of the set. -/
theorem sdiff_nbhd_of_mutuallyFree {T : Finset (Link3D M)} (hT : MutuallyFree T)
    {e : Link3D M} (he : e ∈ T) : T \ nbhd e = T.erase e := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨fun h ↦ hn (by rw [h]; exact mem_nbhd_self e), hx⟩
  · rintro ⟨hne, hx⟩
    refine ⟨hx, fun hn ↦ ?_⟩
    unfold nbhd at hn
    rcases Finset.mem_insert.mp hn with h | h
    · exact hne h
    · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨j, hj⟩ := mem_plaqLinkSet.mp hxq
      have hi := mem_incid.mp hq
      have hij : q.2 = j := hT q.1 q.2 j (by rw [hi]; exact he) (by rw [hj]; exact hx)
      exact hne (by rw [← hj, ← hij, hi])

open Classical in
/-- **A set of which no square holds two links.** For `0 ≤ β ≤ 32957/100000` the words over
such a set `T` are bounded by `2 (5251/10000) ^ card T`: the level at four couplings for every
link. -/
theorem su2_wordBound_free (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∀ T : Finset (Link3D M), MutuallyFree T →
      WordBound β T (2 * (5251 / 10000 : ℝ) ^ T.card) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
      intro hT
      rcases T.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · rw [Finset.card_empty, pow_zero, mul_one]
        exact wordBound_two β ∅
      · have h1 := ih (T.erase e) (Finset.erase_ssubset he) fun p i j hi hj ↦
          hT p i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
        have h2 : WordBound β (T \ nbhd e) (2 * (5251 / 10000 : ℝ) ^ (T.erase e).card) := by
          rw [sdiff_nbhd_of_mutuallyFree hT he]
          exact h1
        have h3 := su2_wordBound_level_step hM hβ0 hβ2 he h2
        have hc : (T.erase e).card + 1 = T.card := Finset.card_erase_add_one he
        have e3 : (5251 / 10000 : ℝ) * (2 * (5251 / 10000 : ℝ) ^ (T.erase e).card) =
            2 * (5251 / 10000 : ℝ) ^ T.card := by
          rw [← hc, pow_succ]
          ring
        rw [e3] at h3
        exact h3

open Classical in
/-- **Every finite set of links.** For `0 ≤ β ≤ 32957/100000` and every finite set `T` of
links of a slice of even sides, the words over `T` are bounded by `2 (5251/10000) ^ n` for an
`n` with `card T ≤ 4 n`: a quarter of the links of `T` lie two on no square. -/
theorem su2_wordBound_quarter (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (T : Finset (Link3D M)) :
    ∃ n : ℕ, T.card ≤ 4 * n ∧ WordBound β T (2 * (5251 / 10000 : ℝ) ^ n) := by
  obtain ⟨T', hsub, hfree, hcard⟩ := exists_mutuallyFree_subset hM T
  exact ⟨T'.card, hcard, wordBound_of_subset hsub (su2_wordBound_free hM hβ0 hβ2 T' hfree)⟩

end Free

/-! ## Section 3. The line or the level at every link -/

section Rule

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- **The line or the level at every link.** Let `lam x > 0` be a number for every link, and
`U` a set of links such that every nonempty subset `T` of `U` holds a link `e` at which one of
two conditions holds. The line: `139/1000` times the sum over the squares `q` at `e` of the
product of the `(lam x)⁻¹` over the links of `T` on `q`, plus `33/1000` times the product of
the `(lam x)⁻¹` over the links of `T` on the squares at `e`, is at most one. The level:
`5251/10000` times the product of the `(lam x)⁻¹` over the links of `T` on the squares at `e`
is at most one. Then for `32956/100000 ≤ β ≤ 32957/100000` the words over every subset `T` of
`U` are bounded by `2` times the product of the `lam x` over `T`. -/
theorem su2_wordBound_peel_two (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (lam : Link3D M → ℝ) (hlam : ∀ x, 0 < lam x)
    (U : Finset (Link3D M))
    (hpeel : ∀ T : Finset (Link3D M), T ⊆ U → T.Nonempty → ∃ e ∈ T,
      139 / 1000 * ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ +
          33 / 1000 * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹ ≤ 1 ∨
        5251 / 10000 * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹ ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * ∏ x ∈ T, lam x) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
      intro hTU
      rcases T.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.prod_empty, mul_one]
        exact wordBound_two β ∅
      · obtain ⟨e, he, hineq⟩ := hpeel T hTU hne
        have hsplit : ∀ S : Finset (Link3D M), ∏ x ∈ T \ S, lam x =
            (∏ x ∈ T, lam x) * ∏ x ∈ T ∩ S, (lam x)⁻¹ := fun S ↦ by
          have h1 : (∏ x ∈ T \ (T ∩ S), lam x) * ∏ x ∈ T ∩ S, lam x = ∏ x ∈ T, lam x :=
            Finset.prod_sdiff Finset.inter_subset_left
          rw [Finset.sdiff_inter_self_left] at h1
          have h2 : (∏ x ∈ T ∩ S, lam x) * ∏ x ∈ T ∩ S, (lam x)⁻¹ = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun x _ ↦ mul_inv_cancel₀ (hlam x).ne'
          rw [← h1, mul_assoc, h2, mul_one]
        have hss : ∀ S : Finset (Link3D M), e ∈ S → T \ S ⊂ T := fun S heS ↦
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
            have h1 : e ∈ T \ S := by
              rw [h]
              exact he
            exact (Finset.mem_sdiff.mp h1).2 heS⟩
        have hP : 0 ≤ 2 * ∏ x ∈ T, lam x :=
          mul_nonneg zero_le_two (Finset.prod_nonneg fun x _ ↦ (hlam x).le)
        have h0 := ih (T \ nbhd e) (hss _ (mem_nbhd_self e)) (Finset.sdiff_subset.trans hTU)
        rcases hineq with hline | hlevel
        · have hstep := su2_wordBound_step hM hβ1 hβ2 he
            (K := fun q ↦ 2 * ∏ x ∈ T \ plaqLinkSet q.1, lam x)
            (K0 := 2 * ∏ x ∈ T \ nbhd e, lam x)
            (fun q hq ↦ ih (T \ plaqLinkSet q.1) (hss _ (self_mem_plaqLinkSet hq))
              (Finset.sdiff_subset.trans hTU)) h0
          refine wordBound_mono hstep ?_
          simp only [hsplit]
          have e1 : ∑ q ∈ incid e,
              2 * ((∏ x ∈ T, lam x) * ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹) =
              2 * (∏ x ∈ T, lam x) *
                ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
          rw [e1]
          calc 139 / 1000 * (2 * (∏ x ∈ T, lam x) *
                  ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹) +
                33 / 1000 * (2 * ((∏ x ∈ T, lam x) * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹))
              = 2 * (∏ x ∈ T, lam x) *
                  (139 / 1000 * ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ +
                    33 / 1000 * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹) := by ring
            _ ≤ 2 * (∏ x ∈ T, lam x) * 1 := mul_le_mul_of_nonneg_left hline hP
            _ = 2 * ∏ x ∈ T, lam x := mul_one _
        · have hstep := su2_wordBound_level_step hM (by linarith) hβ2 he h0
          refine wordBound_mono hstep ?_
          rw [hsplit]
          calc 5251 / 10000 * (2 * ((∏ x ∈ T, lam x) * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹))
              = 2 * (∏ x ∈ T, lam x) *
                  (5251 / 10000 * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹) := by ring
            _ ≤ 2 * (∏ x ∈ T, lam x) * 1 := mul_le_mul_of_nonneg_left hlevel hP
            _ = 2 * ∏ x ∈ T, lam x := mul_one _

open Classical in
/-- **The line or the level at every link, along an order.** Let `rank` order the links,
`lam x` be a number of `(0, 1]` for every link, and `U` a set of links such that at every link
`e` of `U` the line or the level holds over the links of `U` not before `e`. Then for
`32956/100000 ≤ β ≤ 32957/100000` the words over every subset `T` of `U` are bounded by `2`
times the product of the `lam x` over `T`. -/
theorem su2_wordBound_ranked_two (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (lam : Link3D M → ℝ) (hlam : ∀ x, 0 < lam x)
    (hlam1 : ∀ x, lam x ≤ 1) (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hord : ∀ e ∈ U,
      139 / 1000 * ∑ q ∈ incid e,
            ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1, (lam x)⁻¹ +
          33 / 1000 * ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e, (lam x)⁻¹ ≤ 1 ∨
        5251 / 10000 * ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e, (lam x)⁻¹ ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * ∏ x ∈ T, lam x) := by
  refine su2_wordBound_peel_two hM hβ1 hβ2 lam hlam U fun T hTU hne ↦ ?_
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image T rank hne
  have hsub : T ⊆ U.filter fun x ↦ rank e ≤ rank x := fun x hx ↦
    Finset.mem_filter.mpr ⟨hTU hx, hmin x hx⟩
  have hmono : ∀ S : Finset (Link3D M), ∏ x ∈ T ∩ S, (lam x)⁻¹ ≤
      ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ S, (lam x)⁻¹ := fun S ↦
    prod_le_prod_of_subset_of_one_le_real (Finset.inter_subset_inter hsub (Finset.Subset.refl S))
      fun x _ ↦ (one_le_inv₀ (hlam x)).mpr (hlam1 x)
  refine ⟨e, he, ?_⟩
  rcases hord e (hTU he) with h | h
  · exact Or.inl (le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hmono _) (by norm_num))
      (mul_le_mul_of_nonneg_left (hmono _) (by norm_num))) h)
  · exact Or.inr (le_trans (mul_le_mul_of_nonneg_left (hmono _) (by norm_num)) h)

end Rule

/-! ## Section 4. Families of walks -/

section Families

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- **A family of walks and a set of which no square holds two links.** For
`0 ≤ β ≤ 32957/100000`: for such a set `T` whose links occur once in a family of walks `g`,
`G`, and a continuous `Φ` that does not see the links of `T`, the integral of the product of
the traces of the walks times `Φ`, against the weight of the slice, is at most
`2 ^ (length G + 1) (5251/10000) ^ card T` times the integral of `‖Φ‖`. -/
theorem su2_norm_integral_family_free_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)} (hfree : MutuallyFree T)
    (g : List (Link3D M × Bool)) (G : List (List (Link3D M × Bool)))
    (hnd : (((g ++ G.flatten).map Prod.fst).filter fun e ↦ e ∈ T).Nodup)
    (hT : ∀ e ∈ T, e ∈ (g ++ G.flatten).map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace *
        (G.map fun g' ↦ ((g'.map fun x ↦ slotRho x.2 (V x.1)).prod).trace).prod * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      2 ^ (G.length + 1) * (5251 / 10000 : ℝ) ^ T.card *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := norm_integral_family_le (su2_wordBound_free hM hβ0 hβ2 T hfree) g G hnd hT hΦc hΦ
  have e : (2 : ℝ) ^ G.length * (2 * (5251 / 10000 : ℝ) ^ T.card) =
      2 ^ (G.length + 1) * (5251 / 10000 : ℝ) ^ T.card := by
    rw [pow_succ]
    ring
  rw [e] at h
  exact h

open Classical in
/-- **A family of walks and any finite set of its links.** For `0 ≤ β ≤ 32957/100000`: for
every finite set `T` of links that occur once in a family of walks `g`, `G`, and a continuous
`Φ` that does not see the links of `T`, the integral of the product of the traces of the walks
times `Φ`, against the weight of the slice, is at most `2 ^ (length G + 1) (5251/10000) ^ n`
times the integral of `‖Φ‖`, for an `n` with `card T ≤ 4 n`. -/
theorem su2_norm_integral_family_quarter_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) (G : List (List (Link3D M × Bool)))
    (hnd : (((g ++ G.flatten).map Prod.fst).filter fun e ↦ e ∈ T).Nodup)
    (hT : ∀ e ∈ T, e ∈ (g ++ G.flatten).map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ∃ n : ℕ, T.card ≤ 4 * n ∧
      ‖∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace *
          (G.map fun g' ↦ ((g'.map fun x ↦ slotRho x.2 (V x.1)).prod).trace).prod * Φ V *
          ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
        2 ^ (G.length + 1) * (5251 / 10000 : ℝ) ^ n *
          ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  obtain ⟨n, hn, hw⟩ := su2_wordBound_quarter hM hβ0 hβ2 T
  refine ⟨n, hn, ?_⟩
  have h := norm_integral_family_le hw g G hnd hT hΦc hΦ
  have e : (2 : ℝ) ^ G.length * (2 * (5251 / 10000 : ℝ) ^ n) =
      2 ^ (G.length + 1) * (5251 / 10000 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  rw [e] at h
  exact h

end Families

end

end Aperanton.LineOrLevelOfSU2OnTheSlice4D
