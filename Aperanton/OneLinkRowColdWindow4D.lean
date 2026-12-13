/-
  Aperanton/OneLinkRowColdWindow4D.lean -- THE ROW GATEWAY: ANY PROVED ONE-LINK ROW OF WILSON'S
  WEIGHT GIVES A COLD BOX.

  Serves: step 3 of the operator's plan of 2026-11-20 21:1x (staked before this file on
  `DOCS/III-EXOTHEN-II-THE-ALPOGE-CLAIMS-OF-2026-11-20-READ-AGAINST-THE-FOUR-ROADS.md`, section 24).
  The rungs the desk holds (the Crossing page 69.43) are ROWS: bounds of the total variation between
  the one-link conditional laws of the weight.  `OneLinkDobrushinColdWindow4D` (landed today) proves
  Theorem S' welded to ONE row, the tilt lemma's `b β` for each common plaquette, and stops at
  `18 b β = 1`.  Here the row is the HYPOTHESIS, so that every sharper row that is proved (SU(2)'s
  sharp one-link lemma first) reaches the swap defect by one application.

    RW1 `abs_plaquette_shift_le_of_row`: the local shift of a plaquette mean between the torus of
        time extent `2 k + 1` and the torus of twice that extent, from a row `oneLinkC c β`.
    RW2 `abs_defectSlope_cons_le_of_row`: the slope of the defect.
    RW3 `swapDefect4D_le_of_row`: for `|s| ≤ b`, `c ≥ 0`, a row `oneLinkC c t` at every `t ∈ [0, β]`
        on the box of time extent `2 k + 1`, and `18 c β < 1`:
          `swapDefect4D G s β (2 k + 1) ≤ β * (24576 b (2k+1)^8 ((18 c β)^(k-1) / (1 - 18 c β)))`.
    RW4 `exists_rowBound_le`: that bound is at most `1/80` at some `k ≥ 1`.
    RW5 `exists_cold_side_of_row`: so a row with `18 c β₁ < 1` at every side gives a side that is
        cold at every coupling of `[0, β₁]`.

  The proofs are those of DW9 to DW14 of `OneLinkDobrushinColdWindow4D` with the row taken as given;
  every lemma they call is that module's.  W = 0 (Dobrushin 1968; the Crossing page's Theorem S').

  WHAT THIS IS NOT (LAW 51).  It proves no row.  With `c = b` and `wilson_interdep` it returns DW12
  and nothing more; a constant `c < b` for a group is a theorem about that group's one-link laws and
  is not here.  A bounded window is not (UNB).  No `sorry`, no added axiom, no `native_decide`.
-/
import Aperanton.OneLinkDobrushinColdWindow4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

open MeasureTheory

namespace Aperanton.OneLinkRowColdWindow4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.DefectSlopeLocalShift4D Aperanton.SwapDefectEnlargement
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.OneLinkDobrushinColdWindow4D

section Bound

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- Real arithmetic: from the unwrapping identity and a covariance bound to a bound of the
difference of two means. -/
private lemma abs_le_of_mul_cov_row {x y z B B' S : ℝ} (hS : 0 < S)
    (hUW : (x - y) * S = x * S - z) (hcov : |z - x * S| ≤ S * B') (hB : B' ≤ B) :
    |x - y| ≤ B := by
  have e1 : |x - y| * S = |(x - y) * S| := by rw [abs_mul, abs_of_pos hS]
  have h2 : |x - y| * S ≤ B * S := by
    rw [e1, hUW, abs_sub_comm]
    refine le_trans hcov ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB hS.le
  exact le_of_mul_le_mul_right h2 hS

/-- **RW1, THE LOCAL SHIFT FROM A ROW.** With a one-link row `oneLinkC c β` of Wilson's weight on
the torus of time extent `2 k + 1` and `18 c β < 1`: the means of a plaquette at a site of time `k`
on that torus and on the torus of twice the time extent differ by at most the number of links
times `8 b (18 c β)^(k - 1) / (1 - 18 c β)`. -/
theorem abs_plaquette_shift_le_of_row {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {c : ℝ} (hc : 0 ≤ c) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k)
    (hMs : ∀ a, 2 ≤ Ms a)
    (hrow : Measure.Interdep (probHaar G)
      (wilsonBoltzmann4D s β : (Link4D (cons4 (2 * k + 1) Ms) → G) → ℝ) (oneLinkC c β))
    (hα : 18 * c * β < 1) (p : Plaquette4D (cons4 (2 * k + 1) Ms))
    (hp : (p.1 0).val = k) :
    |ymExpect4D G s β (cons4 (2 * k + 1) Ms) (fun U ↦ s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms)
          (fun V ↦ s (plaquetteHolonomy4D (firstBlock G Ms (2 * k) V) p))| ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * c * β) ^ (k - 1) / (1 - 18 * c * β) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hα0 : 0 ≤ 18 * c * β := by positivity
  have h1α : 0 < 1 - 18 * c * β := by linarith
  have hW := wilson_weight (N := cons4 (2 * k + 1) Ms) hs hb β
  obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 2 * k) hs β
  have hN : ∀ μ : Fin 4, 2 ≤ cons4 (2 * k + 1) Ms μ := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · change 2 ≤ 2 * k + 1
      omega
    · exact hMs a
  have hd : ∀ t : Link4D (cons4 (2 * k + 1) Ms), 1 < lev k t → plaqOsc b p t = 0 := by
    intro t ht
    unfold plaqOsc
    have hnot : t ∉ plaqBoundary p := by
      intro hmem
      have h1 := time_of_mem_plaqBoundary hmem
      have hn0 : cons4 (2 * k + 1) Ms 0 = 2 * k + 1 := rfl
      have hc' := val_add_one_cases (n := cons4 (2 * k + 1) Ms 0) (by omega) (p.1 0)
      unfold lev linkTime Nat.dist at ht
      rcases h1 with h1 | h1 <;> rw [h1] at ht <;> rcases hc' with hc' | ⟨hc', hc''⟩ <;> omega
    simp only [hnot, ↓reduceIte]
  have hfree : ∀ e : Link4D (cons4 (2 * k + 1) Ms), ¬(linkTime e = 0 ∨ linkTime e = 2 * k) →
      ∀ ω x, swapInner s β Ms (2 * k) (Function.update ω e x) = swapInner s β Ms (2 * k) ω :=
    fun e he ω x ↦
      swapInner_update_of_inner s β ω (fun h ↦ he (Or.inl h)) (fun h ↦ he (Or.inr h)) x
  have hreads : ∀ t : Link4D (cons4 (2 * k + 1) Ms), lev k t < 1 + (k - 1) →
      ¬(linkTime t = 0 ∨ linkTime t = 2 * k) := by
    intro t ht h
    unfold lev Nat.dist at ht
    rcases h with h | h <;> rw [h] at ht <;> omega
  have hcov := Measure.cov_le (μ := probHaar G) hW (oneLinkC c β)
    (fun e e' ↦ oneLinkC_nonneg hc hβ e e') hrow (18 * c * β) hα0 hα
    (fun e ↦ rowsum_oneLinkC_le hN hc hβ e) (lev k) (rangeOne_oneLinkC rfl hk c β)
    (plaq_obs hs hb p) (plaqOsc b p) (plaq_oscBound hb p) 1 (k - 1) hd hg
    (fun e ↦ linkTime e = 0 ∨ linkTime e = 2 * k) hfree hreads
  have hcov' : |ymExpect4D G s β (cons4 (2 * k + 1) Ms)
        (fun U ↦ s (plaquetteHolonomy4D U p) * swapInner s β Ms (2 * k) U) -
      ymExpect4D G s β (cons4 (2 * k + 1) Ms) (fun U ↦ s (plaquetteHolonomy4D U p)) *
        swapMean s β Ms (2 * k)| ≤
      swapMean s β Ms (2 * k) *
        ((∑ t : Link4D (cons4 (2 * k + 1) Ms),
            if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) *
          (∑ t, plaqOsc b p t) * (18 * c * β) ^ (k - 1) / (1 - 18 * c * β)) := hcov
  have hUW := unwrap_covariance hs β Ms (2 * k) (φ := fun U ↦ s (plaquetteHolonomy4D U p))
    (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hpos := swapMean_pos hs β Ms (2 * k)
  have hSr : (∑ t : Link4D (cons4 (2 * k + 1) Ms),
      if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) := by
    have hle : (∑ t : Link4D (cons4 (2 * k + 1) Ms),
        if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) ≤
        ∑ _t : Link4D (cons4 (2 * k + 1) Ms), (1 : ℝ) :=
      Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _t : Link4D (cons4 (2 * k + 1) Ms), (1 : ℝ)) =
        (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) := by simp
    linarith
  have hSo := sum_plaqOsc_le hb0 p
  have hSo0 : 0 ≤ ∑ t, plaqOsc b p t :=
    Finset.sum_nonneg fun t _ ↦ by
      unfold plaqOsc
      split_ifs
      · positivity
      · exact le_rfl
  have hB : (∑ t : Link4D (cons4 (2 * k + 1) Ms),
        if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) *
      (∑ t, plaqOsc b p t) * (18 * c * β) ^ (k - 1) / (1 - 18 * c * β) ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * c * β) ^ (k - 1) / (1 - 18 * c * β) := by
    rw [div_le_div_iff_of_pos_right h1α]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 _)
    exact mul_le_mul hSr hSo hSo0 (Nat.cast_nonneg _)
  exact abs_le_of_mul_cov_row hpos hUW hcov' hB

/-- **RW2, THE SLOPE FROM A ROW.** The derivative of the defect of the two tori of time extents
`2 k + 1` and `2 (2 k + 1)`, from a row on the first. -/
theorem abs_defectSlope_cons_le_of_row {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {c : ℝ} (hc : 0 ≤ c) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k)
    (hMs : ∀ a, 2 ≤ Ms a)
    (hrow : Measure.Interdep (probHaar G)
      (wilsonBoltzmann4D s β : (Link4D (cons4 (2 * k + 1) Ms) → G) → ℝ) (oneLinkC c β))
    (hα : 18 * c * β < 1) :
    |2 * ymExpect4D G s β (cons4 (2 * k + 1) Ms) (plaqSum s) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms) (plaqSum s)| ≤
      2 * (Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) : ℝ) * 6 *
        ((Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
          (18 * c * β) ^ (k - 1) / (1 - 18 * c * β)) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * k), j.val = k := ⟨⟨k, by omega⟩, rfl⟩
  have h1 := ymExpect4D_plaqSum_eq_card_mul (G := G) hs β
    (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms))
  have h2 := ymExpect4D_plaqSum_eq_card_mul (G := G) hs β
    (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms))
  have hcardN : Fintype.card (Site4D (cons4 (2 * (2 * k + 1)) Ms)) =
      2 * Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) := by
    rw [card_site4D_cons4, card_site4D_cons4]
    ring
  have hcard : (Fintype.card (Site4D (cons4 (2 * (2 * k + 1)) Ms)) : ℝ) =
      2 * (Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) : ℝ) := by
    exact_mod_cast hcardN
  have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      |ymExpect4D G s β (cons4 (2 * k + 1) Ms)
          (fun U ↦ s (plaquetteHolonomy4D U
            (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms)
          (fun V ↦ s (plaquetteHolonomy4D V
            (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms), pq)))| ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * c * β) ^ (k - 1) / (1 - 18 * c * β) := by
    intro pq
    have hfb : (fun V : Link4D (cons4 (2 * (2 * k + 1)) Ms) → G ↦
        s (plaquetteHolonomy4D V
          (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms), pq))) =
        fun V ↦ s (plaquetteHolonomy4D (firstBlock G Ms (2 * k) V)
          (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms), pq)) :=
      funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
    rw [hfb]
    refine abs_plaquette_shift_le_of_row hs hb hc hβ hk hMs hrow hα _ ?_
    change (timeOf (2 * k) j.castSucc).val = k
    rw [timeOf_val, Fin.val_castSucc, hj]
  rw [h1, h2, hcard]
  have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      (ymExpect4D G s β (cons4 (2 * k + 1) Ms)
          (fun U ↦ s (plaquetteHolonomy4D U
            (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms)
          (fun V ↦ s (plaquetteHolonomy4D V
            (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms), pq))))| ≤
      6 * ((Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * c * β) ^ (k - 1) / (1 - 18 * c * β)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_orientedPlanes4D]
    norm_num
  rw [Finset.sum_sub_distrib] at hsum
  have heq : ∀ a A B : ℝ, 2 * (a * A) - 2 * a * B = 2 * a * (A - B) := fun a A B ↦ by ring
  have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) : ℝ) := by positivity
  rw [heq, abs_mul, abs_of_nonneg h2c]
  nlinarith [mul_le_mul_of_nonneg_left hsum h2c]

end Bound

section Defect

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The rate of a row does not decrease with the coupling: for `0 ≤ t ≤ β` and `18 c β < 1`. -/
private lemma rate_mono {c t β : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htβ : t ≤ β)
    (hα : 18 * c * β < 1) (n : ℕ) :
    (18 * c * t) ^ n / (1 - 18 * c * t) ≤ (18 * c * β) ^ n / (1 - 18 * c * β) := by
  have h18 : (0 : ℝ) ≤ 18 * c := by positivity
  have htα : 18 * c * t ≤ 18 * c * β := mul_le_mul_of_nonneg_left htβ h18
  have ht0 : 0 ≤ 18 * c * t := mul_nonneg h18 ht
  have hα0 : 0 ≤ 18 * c * β := le_trans ht0 htα
  have h1α : 0 < 1 - 18 * c * β := by linarith
  have h1t : 0 < 1 - 18 * c * t := by linarith
  have hpow : (18 * c * t) ^ n ≤ (18 * c * β) ^ n := pow_le_pow_left₀ ht0 htα _
  have hq : 0 ≤ (18 * c * β) ^ n / (1 - 18 * c * β) := div_nonneg (pow_nonneg hα0 _) h1α.le
  rw [div_le_iff₀ h1t]
  calc (18 * c * t) ^ n ≤ (18 * c * β) ^ n := hpow
    _ = (18 * c * β) ^ n / (1 - 18 * c * β) * (1 - 18 * c * β) :=
        (div_mul_cancel₀ _ h1α.ne').symm
    _ ≤ (18 * c * β) ^ n / (1 - 18 * c * β) * (1 - 18 * c * t) :=
        mul_le_mul_of_nonneg_left (by linarith) hq

/-- **RW3, THE BOUND FROM A ROW.** For a compact group, a continuous `s` with `|s| ≤ b`, a constant
`c ≥ 0`, `k ≥ 1`, `0 ≤ β`, a one-link row `oneLinkC c t` of Wilson's weight at every coupling
`t ∈ [0, β]` on the box of time extent `2 k + 1`, and `18 c β < 1`: the swap defect of the side
`2 k + 1` is at most `β * (24576 b (2 k + 1)^8 ((18 c β)^(k - 1) / (1 - 18 c β)))`. -/
theorem swapDefect4D_le_of_row {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {c : ℝ} (hc : 0 ≤ c) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k)
    (hrow : ∀ t ∈ Set.Icc (0 : ℝ) β, Measure.Interdep (probHaar G)
      (wilsonBoltzmann4D s t : (Link4D (cons4 (2 * k + 1) (spaceSides (2 * k))) → G) → ℝ)
      (oneLinkC c t))
    (hα : 18 * c * β < 1) :
    swapDefect4D G s β (2 * k + 1) ≤
      β * (24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * c * β) ^ (k - 1) / (1 - 18 * c * β))) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hcSN : Fintype.card (Site4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) =
      8 * (2 * k + 1) ^ 4 := by
    rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hcLN : Fintype.card (Link4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) =
      32 * (2 * k + 1) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]
    ring
  have hcS : (Fintype.card (Site4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) : ℝ) =
      8 * ((2 * k + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]
    push_cast
    ring
  have hcL : (Fintype.card (Link4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) : ℝ) =
      32 * ((2 * k + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]
    push_cast
    ring
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D G s t (cons4 (2 * k + 1) (spaceSides (2 * k))) (plaqSum s) -
        ymExpect4D G s t (cons4 (2 * (2 * k + 1)) (spaceSides (2 * k))) (plaqSum s)| ≤
      24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * c * β) ^ (k - 1) / (1 - 18 * c * β)) := by
    intro t ht
    have h18 : (0 : ℝ) ≤ 18 * c := by positivity
    have htα : 18 * c * t ≤ 18 * c * β := mul_le_mul_of_nonneg_left ht.2 h18
    have ht1 : 18 * c * t < 1 := lt_of_le_of_lt htα hα
    have hMs : ∀ a : Fin 3, 2 ≤ spaceSides (2 * k) a := fun a ↦ by
      change 2 ≤ 2 * (2 * k + 1)
      omega
    refine le_trans (abs_defectSlope_cons_le_of_row hs hb hc ht.1 hk hMs (hrow t ht) ht1) ?_
    rw [hcS, hcL]
    have hdiv := rate_mono hc ht.1 ht.2 hα (k - 1)
    calc 2 * (8 * ((2 * k + 1 : ℕ) : ℝ) ^ 4) * 6 *
          (32 * ((2 * k + 1 : ℕ) : ℝ) ^ 4 * (8 * b) * (18 * c * t) ^ (k - 1) /
            (1 - 18 * c * t))
        = 24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
            ((18 * c * t) ^ (k - 1) / (1 - 18 * c * t)) := by ring
      _ ≤ 24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
            ((18 * c * β) ^ (k - 1) / (1 - 18 * c * β)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  exact swapDefect4D_le_of_slope_bound hs hβ (2 * k) hslope

end Defect

/-- **RW4.** For `A ≥ 0`, `r ≥ 0` with `18 r < 1`: the bound `A (2 k + 1)^8 (18 r)^(k - 1) / (1 - 18 r)`
is at most `1/80` at some `k ≥ 1`. -/
theorem exists_rowBound_le {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : 18 * r < 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      A * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * ((18 * r) ^ (k - 1) / (1 - 18 * r)) ≤ 1 / 80 := by
  have h1 : 0 < 1 - 18 * r := by linarith
  have ha0 : 0 ≤ 18 * r := by positivity
  have ha : |18 * r| < 1 := by
    rw [abs_of_nonneg ha0]
    exact hr'
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 ha
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A * 6561 / (1 - 18 * r) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (by positivity) h1.le
  have hK1 : 0 < K + 1 := by linarith
  have hε : (0 : ℝ) < 1 / (80 * (K + 1)) := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 8 * (18 * r) ^ n ≤ 1 / (80 * (K + 1)) :=
    ht.eventually (eventually_le_nhds hε)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn, hn3⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 3 ≤ n := ⟨max n₀ 3, le_max_left _ _, le_max_right _ _⟩
  have hx := hn₀ n hn
  refine ⟨n + 1, by omega, ?_⟩
  have hLN : (2 * (n + 1) + 1 : ℕ) ≤ 3 * n := by omega
  have hL : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hLN
  have hL8 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 8 ≤ 6561 * (n : ℝ) ^ 8 := by
    calc ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 8 ≤ (3 * (n : ℝ)) ^ 8 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL 8
      _ = 6561 * (n : ℝ) ^ 8 := by ring
  have han : 0 ≤ (18 * r) ^ n := pow_nonneg ha0 _
  have hKeq : A * 6561 = K * (1 - 18 * r) := by
    rw [hK, div_mul_cancel₀ _ h1.ne']
  have hstep1 : A * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 8 * (18 * r) ^ n ≤
      A * 6561 * ((n : ℝ) ^ 8 * (18 * r) ^ n) := by
    have h3 := mul_le_mul_of_nonneg_right hL8 han
    have h4 := mul_le_mul_of_nonneg_left h3 hA
    nlinarith [h4]
  have hstep2 : A * 6561 * ((n : ℝ) ^ 8 * (18 * r) ^ n) ≤
      K * (1 - 18 * r) * (1 / (80 * (K + 1))) := by
    rw [hKeq]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg hK0 h1.le)
  have hstep3 : K * (1 - 18 * r) * (1 / (80 * (K + 1))) ≤ 1 / 80 * (1 - 18 * r) := by
    have h80 : (0 : ℝ) < 80 * (K + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ h80]
    nlinarith [mul_nonneg hK0 h1.le, h1.le]
  rw [Nat.add_sub_cancel, ← mul_div_assoc, div_le_iff₀ h1]
  linarith

section Window

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **RW5, A COLD SIDE FROM A ROW.** If Wilson's weight has the one-link row `oneLinkC c t` at
every coupling `t ∈ [0, β₁]` on the box of every time extent `2 k + 1`, and `18 c β₁ < 1`, then
some side `2 k + 1` is cold at every coupling of `[0, β₁]`. A bounded window is not (UNB). -/
theorem exists_cold_side_of_row {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {c : ℝ} (hc : 0 ≤ c) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hrow : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) β₁, Measure.Interdep (probHaar G)
      (wilsonBoltzmann4D s t : (Link4D (cons4 (2 * k + 1) (spaceSides (2 * k))) → G) → ℝ)
      (oneLinkC c t))
    (hα : 18 * c * β₁ < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ β : ℝ, 0 ≤ β → β ≤ β₁ → swapDefect4D G s β (2 * k + 1) ≤ 1 / 80 := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hr0 : 0 ≤ c * β₁ := mul_nonneg hc hβ₁
  have hr1 : 18 * (c * β₁) < 1 := by linarith
  obtain ⟨k, hk, hbd⟩ := exists_rowBound_le (A := β₁ * (24576 * b)) (r := c * β₁)
    (by positivity) hr0 hr1
  refine ⟨k, hk, fun β hβ hβle ↦ ?_⟩
  have hαβ : 18 * c * β < 1 := by
    have : 18 * c * β ≤ 18 * c * β₁ := mul_le_mul_of_nonneg_left hβle (by positivity)
    linarith
  have h := swapDefect4D_le_of_row hs hb hc hβ hk
    (fun t ht ↦ hrow k hk t ⟨ht.1, le_trans ht.2 hβle⟩) hαβ
  have hmono := rate_mono hc hβ hβle hα (k - 1)
  have hP : (0 : ℝ) ≤ 24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 := by positivity
  have hq1 : 0 ≤ (18 * c * β₁) ^ (k - 1) / (1 - 18 * c * β₁) := by
    have h18 : (0 : ℝ) ≤ 18 * c * β₁ := by positivity
    exact div_nonneg (pow_nonneg h18 _) (by linarith)
  have hstep : β * (24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * c * β) ^ (k - 1) / (1 - 18 * c * β))) ≤
      β₁ * (24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * c * β₁) ^ (k - 1) / (1 - 18 * c * β₁))) := by
    have ha : 24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
          ((18 * c * β) ^ (k - 1) / (1 - 18 * c * β)) ≤
        24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
          ((18 * c * β₁) ^ (k - 1) / (1 - 18 * c * β₁)) :=
      mul_le_mul_of_nonneg_left hmono hP
    have hq0 : 0 ≤ (18 * c * β) ^ (k - 1) / (1 - 18 * c * β) := by
      have h18 : (0 : ℝ) ≤ 18 * c * β := by positivity
      exact div_nonneg (pow_nonneg h18 _) (by linarith)
    exact mul_le_mul hβle ha (mul_nonneg hP hq0) hβ₁
  have hfin : β₁ * (24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * c * β₁) ^ (k - 1) / (1 - 18 * c * β₁))) =
      β₁ * (24576 * b) * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * (c * β₁)) ^ (k - 1) / (1 - 18 * (c * β₁))) := by
    rw [show 18 * (c * β₁) = 18 * c * β₁ by ring]
    ring
  rw [hfin] at hstep
  exact le_trans h (le_trans hstep hbd)

end Window

#print axioms abs_plaquette_shift_le_of_row
#print axioms abs_defectSlope_cons_le_of_row
#print axioms swapDefect4D_le_of_row
#print axioms exists_rowBound_le
#print axioms exists_cold_side_of_row

end Aperanton.OneLinkRowColdWindow4D
