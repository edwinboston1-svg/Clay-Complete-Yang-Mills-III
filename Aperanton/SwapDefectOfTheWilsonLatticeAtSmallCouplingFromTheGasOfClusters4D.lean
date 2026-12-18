/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D
import Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D

/-!
# The comparison of the two boxes of the Wilson lattice at small coupling, from the gas of
clusters of plaquettes

Namespace `Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D`.

* `card_filter_mem_plaqLinks_le`: at most six plaquettes hold a given link;
  `two_le_card_plaqLinks`, `card_plaqLinks_le`: a plaquette has at least two and at most four
  links.
* `abs_exp_sub_one_le`: `|exp t - 1| ≤ exp |t| - 1`.
* `abs_swapDefect4D_le_of_small_coupling`: for a continuous `s` with `|s| ≤ C`, `lam ≥ 1`,
  `am ≥ 0` and `6 (exp (max β 0 * C) - 1) (lam exp am exp (lam am)) ^ 4 ≤ lam am`:
  `|swapDefect4D G s β L| ≤ (|links of the full box| + 2 |links of the half box|)
    lam am / lam ^ L` at every side `L > 0`.
* `abs_swapDefect4D_le_two_pow`: for `192 exp 3 (exp (max β 0 * C) - 1) ≤ 1`,
  `|swapDefect4D G s β L| ≤ 64 L ^ 4 / 2 ^ L` at every side `L > 0`.
* `swapDefect4D_le_one_eightieth_of_small_coupling`: for `β C ≤ 1 / 4000` and `L ≥ 33`,
  `swapDefect4D G s β L ≤ 1 / 80`.
-/

set_option autoImplicit false

namespace Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D

open MeasureTheory
open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
open Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D
open Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D

noncomputable section

/-! ## Section 1. The plaquettes through a link -/

section Count

/-- The site one step back in the direction `μ`. -/
def unshiftSite {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

theorem eq_unshiftSite_of_shiftSite4D_eq {N : Fin 4 → ℕ} {x y : Site4D N} {μ : Fin 4}
    (h : shiftSite4D x μ = y) : x = unshiftSite y μ := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have h1 := congrFun h ν
    unfold shiftSite4D at h1
    rw [Function.update_self] at h1
    unfold unshiftSite
    rw [Function.update_self, ← h1]
    exact (add_sub_cancel_right _ _).symm
  · have h1 := congrFun h ν
    unfold shiftSite4D at h1
    rw [Function.update_of_ne hν] at h1
    unfold unshiftSite
    rw [Function.update_of_ne hν, h1]

/-- Three of the six planes hold a given direction. -/
theorem card_planes_through (ρ : Fin 4) :
    (Finset.univ.filter (fun pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
      pl.1.1 = ρ ∨ pl.1.2 = ρ)).card = 3 := by
  revert ρ
  decide

/-- A plaquette has at least two links. -/
theorem two_le_card_plaqLinks {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    2 ≤ (plaqLinks p).card := by
  have hne : ((p.1, p.2.1.1) : Link4D N) ≠ (p.1, p.2.1.2) := fun h ↦
    absurd (Prod.mk.inj h).2 (ne_of_lt p.2.2)
  exact Finset.one_lt_card.mpr ⟨(p.1, p.2.1.1), (mem_plaqLinks p _).mpr (Or.inl rfl),
    (p.1, p.2.1.2), (mem_plaqLinks p _).mpr (Or.inr (Or.inr (Or.inr rfl))), hne⟩

/-- A plaquette has at most four links. -/
theorem card_plaqLinks_le {N : Fin 4 → ℕ} (p : Plaquette4D N) : (plaqLinks p).card ≤ 4 := by
  unfold plaqLinks
  exact Finset.card_le_four

/-- **At most six plaquettes hold a given link.** -/
theorem card_filter_mem_plaqLinks_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : Link4D N) :
    (Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ plaqLinks p)).card ≤ 6 := by
  have hsub : Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ plaqLinks p) ⊆
      (Finset.univ.filter (fun pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
        pl.1.1 = c.2 ∨ pl.1.2 = c.2)).biUnion
        (fun pl ↦ ({(c.1, pl),
          (unshiftSite c.1 (if pl.1.1 = c.2 then pl.1.2 else pl.1.1), pl)} :
          Finset (Plaquette4D N))) := by
    intro p hp
    obtain ⟨y, ρ⟩ := c
    rw [Finset.mem_filter] at hp
    have hmem := (mem_plaqLinks p (y, ρ)).mp hp.2
    have hlt : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
    rw [Finset.mem_biUnion]
    refine ⟨p.2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hmem with h | h | h | h
      · exact Or.inl (Prod.mk.inj h).2.symm
      · exact Or.inr (Prod.mk.inj h).2.symm
      · exact Or.inl (Prod.mk.inj h).2.symm
      · exact Or.inr (Prod.mk.inj h).2.symm
    · rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h | h | h
      · left
        obtain ⟨hy, -⟩ := Prod.mk.inj h
        change p = (y, p.2)
        rw [hy]
      · right
        obtain ⟨hy, hρ⟩ := Prod.mk.inj h
        change p = (unshiftSite y (if p.2.1.1 = ρ then p.2.1.2 else p.2.1.1), p.2)
        have hif : (if p.2.1.1 = ρ then p.2.1.2 else p.2.1.1) = p.2.1.1 := by
          rw [hρ]
          simp [hlt]
        rw [hif, hy, ← eq_unshiftSite_of_shiftSite4D_eq (x := p.1) (μ := p.2.1.1) rfl]
      · right
        obtain ⟨hy, hρ⟩ := Prod.mk.inj h
        change p = (unshiftSite y (if p.2.1.1 = ρ then p.2.1.2 else p.2.1.1), p.2)
        have hif : (if p.2.1.1 = ρ then p.2.1.2 else p.2.1.1) = p.2.1.2 := by
          rw [hρ]
          simp
        rw [hif, hy, ← eq_unshiftSite_of_shiftSite4D_eq (x := p.1) (μ := p.2.1.2) rfl]
      · left
        obtain ⟨hy, -⟩ := Prod.mk.inj h
        change p = (y, p.2)
        rw [hy]
  have h1 := Finset.card_le_card hsub
  have h2 : ((Finset.univ.filter (fun pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
        pl.1.1 = c.2 ∨ pl.1.2 = c.2)).biUnion
        (fun pl ↦ ({(c.1, pl),
          (unshiftSite c.1 (if pl.1.1 = c.2 then pl.1.2 else pl.1.1), pl)} :
          Finset (Plaquette4D N)))).card ≤
      ∑ _pl ∈ Finset.univ.filter (fun pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
        pl.1.1 = c.2 ∨ pl.1.2 = c.2), 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun pl _ ↦ Finset.card_le_two)
  have h3 : ∑ _pl ∈ Finset.univ.filter (fun pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
      pl.1.1 = c.2 ∨ pl.1.2 = c.2), 2 =
      (Finset.univ.filter (fun pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
        pl.1.1 = c.2 ∨ pl.1.2 = c.2)).card * 2 := Finset.sum_const_nat fun _ _ ↦ rfl
  have h4 := card_planes_through c.2
  omega

end Count

/-! ## Section 2. The weights of the plaquettes against one -/

section Near

theorem abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
  rw [abs_le]
  constructor
  · linarith [Real.add_one_le_exp t, Real.add_one_le_exp |t|, neg_abs_le t]
  · linarith [Real.exp_le_exp.mpr (le_abs_self t)]

/-- For `0 ≤ x ≤ 1 / 4000`: `192 exp 3 (exp x - 1) ≤ 1`. -/
theorem exp_window {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4000) :
    192 * Real.exp 3 * (Real.exp x - 1) ≤ 1 := by
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 3 ≤ 20.1 := by
    rw [he3]
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      _ ≤ 20.1 := by norm_num
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hone : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp x * (1 - x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
    linarith
  have hx1 : Real.exp x - 1 ≤ 1 / 3999 := by
    have h4 : Real.exp x * (3999 / 4000) ≤ Real.exp x * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    linarith
  have hx0' : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hprod : Real.exp 3 * (Real.exp x - 1) ≤ 20.1 * (1 / 3999) :=
    mul_le_mul h3 hx1 hx0' (by norm_num)
  nlinarith [hprod]

end Near

/-! ## Section 3. The comparison of the two boxes at small coupling -/

section Bound

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The weight `exp (β s (U_p))` of a plaquette. -/
local notation "plaqW" =>
  SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D.plaqWeight

/-- **THE COMPARISON OF THE TWO BOXES AT SMALL COUPLING.** For a continuous `s` with
    `|s| ≤ C`, `lam ≥ 1`, `am ≥ 0` and
    `6 (exp (max β 0 * C) - 1) (lam exp am exp (lam am)) ^ 4 ≤ lam am`, at every side `L > 0`:
    `|swapDefect4D G s β L| ≤ (|links of the full box| + 2 |links of the half box|)
      lam am / lam ^ L`. -/
theorem abs_swapDefect4D_le_of_small_coupling {s : G → ℝ} (hs : Continuous s) {C : ℝ}
    (hC : ∀ u, |s u| ≤ C) (β : ℝ) (L : ℕ) [NeZero L] {lam am : ℝ} (hl : 1 ≤ lam)
    (ham : 0 ≤ am)
    (hsmall : 6 * ((Real.exp (max β 0 * C) - 1) *
      (lam * Real.exp am * Real.exp (lam * am)) ^ 4) ≤ lam * am) :
    |swapDefect4D G s β L| ≤
      (Fintype.card (Link4D (boxFull4D L)) : ℝ) * (lam * am / lam ^ L) +
        2 * ((Fintype.card (Link4D (boxHalf4D L)) : ℝ) * (lam * am / lam ^ L)) := by
  have hC0 : 0 ≤ C := (abs_nonneg (s 1)).trans (hC 1)
  have hb0 : 0 ≤ max β 0 := le_max_right β 0
  have hε0 : 0 ≤ Real.exp (max β 0 * C) - 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp (max β 0 * C) := Real.one_le_exp (mul_nonneg hb0 hC0)
    linarith
  have hlam0 : 0 ≤ lam := le_trans zero_le_one hl
  have hρ1 : 1 ≤ lam * Real.exp am * Real.exp (lam * am) := by
    have h1 : (1 : ℝ) ≤ Real.exp am := Real.one_le_exp ham
    have h2 : (1 : ℝ) ≤ Real.exp (lam * am) := Real.one_le_exp (mul_nonneg hlam0 ham)
    have h3 : 1 ≤ lam * Real.exp am := by nlinarith
    nlinarith
  have hw : ∀ {N : Fin 4 → ℕ} (p : Plaquette4D N) (U : Link4D N → G),
      |plaqW G s (max β 0) p U - 1| ≤ Real.exp (max β 0 * C) - 1 := by
    intro N p U
    unfold SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D.plaqWeight
    refine (abs_exp_sub_one_le _).trans ?_
    have h1 : |max β 0 * s (plaquetteHolonomy4D U p)| ≤ max β 0 * C := by
      rw [abs_mul, abs_of_nonneg hb0]
      exact mul_le_mul_of_nonneg_left (hC _) hb0
    linarith [Real.exp_le_exp.mpr h1]
  have hκ : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : Link4D N),
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ plaqLinks p),
        (Real.exp (max β 0 * C) - 1) *
          (lam * Real.exp am * Real.exp (lam * am)) ^ (plaqLinks p).card ≤ lam * am := by
    intro N _ c
    have hterm : ∀ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ plaqLinks p),
        (Real.exp (max β 0 * C) - 1) *
          (lam * Real.exp am * Real.exp (lam * am)) ^ (plaqLinks p).card ≤
        (Real.exp (max β 0 * C) - 1) *
          (lam * Real.exp am * Real.exp (lam * am)) ^ 4 := fun p _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (card_plaqLinks_le p)) hε0
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Finset.univ.filter
        (fun p : Plaquette4D N ↦ c ∈ plaqLinks p)).card : ℝ) ≤ 6 := by
      exact_mod_cast card_filter_mem_plaqLinks_le c
    have hnn : 0 ≤ (Real.exp (max β 0 * C) - 1) *
        (lam * Real.exp am * Real.exp (lam * am)) ^ 4 :=
      mul_nonneg hε0 (pow_nonneg (le_trans zero_le_one hρ1) _)
    exact (mul_le_mul_of_nonneg_right hcard hnn).trans hsmall
  exact abs_swapDefect4D_le G hs β L
    (fun b ↦ sum_abs_conn_setZ_card_ge_le (probHaar G) (localWeights_plaq G hs (max β 0))
      (fun p ↦ two_le_card_plaqLinks p) (fun p U ↦ hw p U) hl ham (fun c ↦ hκ c) b L)
    (fun b ↦ sum_abs_conn_setZ_card_ge_le (probHaar G) (localWeights_plaq G hs (max β 0))
      (fun p ↦ two_le_card_plaqLinks p) (fun p U ↦ hw p U) hl ham (fun c ↦ hκ c) b L)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem card_link4D_full (L : ℕ) [NeZero L] :
    Fintype.card (Link4D (boxFull4D L)) = 64 * L ^ 4 := by
  rw [card_link4D]
  simp [Fin.prod_univ_four, boxFull4D]
  ring

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem card_link4D_half (L : ℕ) [NeZero L] :
    Fintype.card (Link4D (boxHalf4D L)) = 32 * L ^ 4 := by
  rw [card_link4D]
  simp [Fin.prod_univ_four, boxHalf4D]
  ring

/-- **THE COMPARISON OF THE TWO BOXES DECAYS LIKE `2 ^ (-L)` AT SMALL COUPLING.** For a
    continuous `s` with `|s| ≤ C` and `192 exp 3 (exp (max β 0 * C) - 1) ≤ 1`, at every side
    `L > 0`: `|swapDefect4D G s β L| ≤ 64 L ^ 4 / 2 ^ L`. -/
theorem abs_swapDefect4D_le_two_pow {s : G → ℝ} (hs : Continuous s) {C : ℝ}
    (hC : ∀ u, |s u| ≤ C) (β : ℝ) (L : ℕ) [NeZero L]
    (hβ : 192 * Real.exp 3 * (Real.exp (max β 0 * C) - 1) ≤ 1) :
    |swapDefect4D G s β L| ≤ 64 * (L : ℝ) ^ 4 / 2 ^ L := by
  have hρ : ((2 : ℝ) * Real.exp (1 / 4) * Real.exp (2 * (1 / 4))) ^ 4 = 16 * Real.exp 3 := by
    rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
    norm_num
  have h := abs_swapDefect4D_le_of_small_coupling G hs hC β L (lam := 2) (am := 1 / 4)
    (by norm_num) (by norm_num) (by rw [hρ]; nlinarith [hβ])
  rw [card_link4D_full, card_link4D_half] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem mul_pow_four_le_two_pow {L : ℕ} (hL : 33 ≤ L) : 5120 * L ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 33 * n ^ 3 ≤ n ^ 4 := by
      have e4 : n ^ 4 = n * n ^ 3 := by ring
      rw [e4]
      exact Nat.mul_le_mul_right _ hn
    have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h0 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
    have e : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e, e2]
    linarith

/-- **A COLD BOX AT SMALL COUPLING FROM THE SIDE `33` ON.** For a continuous `s` with
    `|s| ≤ C`, `β C ≤ 1 / 4000` and `L ≥ 33`: `swapDefect4D G s β L ≤ 1 / 80`. -/
theorem swapDefect4D_le_one_eightieth_of_small_coupling {s : G → ℝ} (hs : Continuous s)
    {C : ℝ} (hC : ∀ u, |s u| ≤ C) {β : ℝ} (hβ : β * C ≤ 1 / 4000) {L : ℕ} [NeZero L]
    (hL : 33 ≤ L) : swapDefect4D G s β L ≤ 1 / 80 := by
  have hC0 : 0 ≤ C := (abs_nonneg (s 1)).trans (hC 1)
  have hx0 : 0 ≤ max β 0 * C := mul_nonneg (le_max_right β 0) hC0
  have hx : max β 0 * C ≤ 1 / 4000 := by
    rcases le_total β 0 with h | h
    · rw [max_eq_right h, zero_mul]
      norm_num
    · rw [max_eq_left h]
      exact hβ
  have h := abs_swapDefect4D_le_two_pow G hs hC β L (exp_window hx0 hx)
  have h5 : (5120 : ℝ) * (L : ℝ) ^ 4 ≤ 2 ^ L := by
    exact_mod_cast mul_pow_four_le_two_pow hL
  have hpos : (0 : ℝ) < 2 ^ L := by positivity
  have hle : 64 * (L : ℝ) ^ 4 / 2 ^ L ≤ 1 / 80 := by
    rw [div_le_iff₀ hpos]
    linarith
  exact (le_abs_self _).trans (h.trans hle)

end Bound

end

end Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
