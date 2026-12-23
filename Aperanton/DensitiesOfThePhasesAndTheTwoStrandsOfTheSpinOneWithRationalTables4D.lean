/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosingTermsOfTheWalksOfTheSpinOneByTwoStrandsWithTheNumbersOfThePhases4D

/-!
# The densities of the phases, and the two strands of the spin one with rational tables

Namespace `Aperanton.TwoStrandsWithRationalTables4D`.

The statement of the two strands of the spin one takes the densities of the phases (the mean of
the family of the sea in a phase against the mean of the sea) and tables of real numbers. Here
the densities are proved, and the statement is put in the form in which every table is a table
of rational numbers and the bound is the mean of the sea times one rational number: the value
of the recursion of the two strands in the rational numbers.

* `densNum c₁ dX k`: `1` for `k = 0`, `dX · (1 / c₁) ^ (k − 1)` for `k ≥ 1`; `map_densNum`.
* `snn_inv_h2P_sub_X`: `(1 / c₁) · h2P − X` is in the cone for `0 < c₁ ≤ 2 · spinLevel 1 β`.
* `shape_seaFam`: the family of the sea in a phase is of the shape along every path of marked
  links.
* `famMean_seaFam_le`: THE DENSITIES OF THE PHASES. The mean of the family of the sea in the
  phase `σ` is at most `densNum c₁ (nuC 1 · Λ / 2) (alive σ)` times the mean of the sea: `X` at
  one of the special links by the density of `X` at a link, `X` at each other one by
  `X ≤ h2P / c₁` in the cone.
* `Efun_smul`, `startVal_smul`, `Kc2_smul`, `Kc1_smul`: the numbers of a strand are homogeneous
  in the closing numbers; `map_Kc2`, `map_Kc1`: their image under a homomorphism of rings.
* `followsW_of_src`, `ceilOn_weaken`, `seaMul_eq_one`: a step along a marked link from the
  target may follow every step off the marked links that ends there; a ceiling stays a ceiling
  when raised; the multiplier of a path of marked links is one.
* `half_sum_closSum_le_rat`: THE STATEMENT. With no dead link, tables of rational numbers
  above the arrivals and the series, a rational ceiling `ceiQ` of the first walk, `nuC 1 = nuQ`,
  `c₁Q ≤ 2 · spinLevel 1 β` and `ΛQ` above the series of the closed walks through a link:
  half the sum of the means of the closing terms of the walks after a step along a marked link
  is at most `seaMul b N p` times the mean of the sea times the cast of
  `startVal (Kc1 tg ceiQ nuQ (densNum c₁Q (nuQ ΛQ / 2) ∘ alive) arr₂ rcl₂ rho) arr₁ rcl₁ rho σ`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: at the window of the first rung
`c₁Q = 0.3237518`, on the slice of side four `ΛQ = 0.050070127` and `nuQ = 1.6105`: the
densities of the phases with one, two and three flags on are `0.04032`, `0.12454` and
`0.38467` of the mean of the sea.

THE CONTROLS: with no flag on the density is one; with one flag on it is the density of `X` at
a link; a second flag multiplies it by `1 / c₁ = 3.09`, the bound of `X` by `h2P` in the cone,
and not by the density of `X` again (no bound of the mean of a family with `X` at two links by
the square of the density is used).

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.TwoStrandsWithRationalTables4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step stepSrc stepDst revStep followsW)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.ClosingTermsByOneSplitMember4D (famMean_le_prod_mul)
open Aperanton.ClosingTermsWithMarkedLinks4D
open Aperanton.WalksInTheSeaWithMarkedLinks4D
open Aperanton.NumbersOfThePhasesFromTables4D
open Aperanton.TwoStrandsOfTheSpinOne4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (nuC nuC_nonneg)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The numbers under scalings and homomorphisms -/

section Numbers

variable {K : Type*} [DivisionRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of a phase by the number of its flags that are on. -/
def densNum (c₁ dX : K) (k : ℕ) : K := if k = 0 then 1 else dX * (1 / c₁) ^ (k - 1)

omit [Fintype ι] [DecidableEq ι] in
theorem map_densNum {L : Type*} [DivisionRing L] (φ : K →+* L) (c₁ dX : K) (k : ℕ) :
    φ (densNum c₁ dX k) = densNum (φ c₁) (φ dX) k := by
  unfold densNum
  by_cases h : k = 0
  · rw [ite_eq_left h, ite_eq_left h, map_one]
  · rw [ite_eq_right h, ite_eq_right h, map_mul, map_pow, map_div₀, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem map_Kc2 {L : Type*} [DivisionRing L] (φ : K →+* L) (cei nu : K)
    (dens : (ι → Bool) → K) (σ : ι → Bool) :
    φ (Kc2 cei nu dens σ) = Kc2 (φ cei) (φ nu) (fun σ ↦ φ (dens σ)) σ := by
  unfold Kc2
  rw [map_mul, map_mul]

theorem map_Kc1 {L : Type*} [DivisionRing L] (φ : K →+* L) (tg : ι) (cei nu : K)
    (dens : (ι → Bool) → K) (arr₂ rcl₂ : ι → Bool → K) (rho : ι → Bool → ι → Bool → K)
    (σ : ι → Bool) :
    φ (Kc1 tg cei nu dens arr₂ rcl₂ rho σ) =
      Kc1 tg (φ cei) (φ nu) (fun σ ↦ φ (dens σ)) (fun t d ↦ φ (arr₂ t d))
        (fun t d ↦ φ (rcl₂ t d)) (fun t' d' t d ↦ φ (rho t' d' t d)) σ := by
  have e : (fun σ ↦ φ (Kc2 cei nu dens σ)) = Kc2 (φ cei) (φ nu) (fun σ ↦ φ (dens σ)) :=
    funext fun σ ↦ map_Kc2 φ cei nu dens σ
  unfold Kc1
  by_cases h : σ tg = true
  · rw [ite_eq_left h, ite_eq_left h, map_mul, map_div₀, map_one, map_ofNat, map_startVal, e]
  · rw [ite_eq_right h, ite_eq_right h, map_mul]

end Numbers

section RealNumbers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The numbers of a strand are homogeneous in the closing numbers. -/
theorem Efun_smul (z : ℝ) (Kc : (ι → Bool) → ℝ) (arr rcl : ι → Bool → ℝ)
    (rho : ι → Bool → ι → Bool → ℝ) :
    ∀ (n : ℕ) (σ : ι → Bool) (t : ι) (d : Bool),
      Efun (fun σ ↦ z * Kc σ) arr rcl rho n σ t d = z * Efun Kc arr rcl rho n σ t d := by
  intro n
  induction n with
  | zero =>
    intro σ t d
    rw [Efun, Efun, mul_zero]
  | succ m ih =>
    intro σ t d
    have hs : ∑ t' : ι, ∑ d' : Bool,
          (if Function.update σ t false t' = true then
            Efun (fun σ ↦ z * Kc σ) arr rcl rho m (Function.update σ t false) t' d' *
              rho t' d' t d
          else 0) =
        z * ∑ t' : ι, ∑ d' : Bool,
          (if Function.update σ t false t' = true then
            Efun Kc arr rcl rho m (Function.update σ t false) t' d' * rho t' d' t d
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      by_cases h : Function.update σ t false t' = true
      · rw [ite_eq_left h, ite_eq_left h, ih]
        ring
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [Efun, Efun, hs]
    ring

theorem startVal_smul (z : ℝ) (Kc : (ι → Bool) → ℝ) (arr rcl : ι → Bool → ℝ)
    (rho : ι → Bool → ι → Bool → ℝ) (σ : ι → Bool) (r0cl : ℝ) (r0 : ι → Bool → ℝ) :
    startVal (fun σ ↦ z * Kc σ) arr rcl rho σ r0cl r0 =
      z * startVal Kc arr rcl rho σ r0cl r0 := by
  have hs : ∑ t' : ι, ∑ d' : Bool,
        (if σ t' = true then
          Efun (fun σ ↦ z * Kc σ) arr rcl rho (alive σ) σ t' d' * r0 t' d' else 0) =
      z * ∑ t' : ι, ∑ d' : Bool,
        (if σ t' = true then Efun Kc arr rcl rho (alive σ) σ t' d' * r0 t' d' else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    by_cases h : σ t' = true
    · rw [ite_eq_left h, ite_eq_left h, Efun_smul]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  unfold startVal
  rw [hs]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem Kc2_smul (z cei nu : ℝ) (dens : (ι → Bool) → ℝ) :
    Kc2 cei nu (fun σ ↦ z * dens σ) = fun σ ↦ z * Kc2 cei nu dens σ := by
  funext σ
  unfold Kc2
  ring

theorem Kc1_smul (z : ℝ) (tg : ι) (cei nu : ℝ) (dens : (ι → Bool) → ℝ)
    (arr₂ rcl₂ : ι → Bool → ℝ) (rho : ι → Bool → ι → Bool → ℝ) :
    Kc1 tg cei nu (fun σ ↦ z * dens σ) arr₂ rcl₂ rho =
      fun σ ↦ z * Kc1 tg cei nu dens arr₂ rcl₂ rho σ := by
  funext σ
  unfold Kc1
  by_cases h : σ tg = true
  · rw [ite_eq_left h, ite_eq_left h, Kc2_smul,
      startVal_smul z (Kc2 cei nu dens) arr₂ rcl₂ rho]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

end RealNumbers

/-! ## Section 2. The densities of the phases -/

section Densities

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `0 < c₁ ≤ 2 · spinLevel 1 β` the polynomial `(1 / c₁) · h2P − X` is in the cone. -/
theorem snn_inv_h2P_sub_X {β c₁ : ℝ} (hβ : 0 ≤ β) (hc₁ : 0 < c₁)
    (hc₁le : c₁ ≤ 2 * spinLevel 1 β) : SNN (C (1 / c₁) * h2P β - X) := by
  have e : C (1 / c₁) * h2P β - X =
      C (1 / c₁) + C (1 / c₁ * (2 * spinLevel 1 β) - 1) * X + C (1 / c₁ * cJ β 2) * sP 2 := by
    rw [h2P_eq]
    simp only [C_sub, C_mul, C_1]
    ring
  have h0 : (0 : ℝ) ≤ 1 / c₁ := by positivity
  have h1 : 0 ≤ 1 / c₁ * (2 * spinLevel 1 β) - 1 := by
    have h := (one_le_div hc₁).mpr hc₁le
    have e' : 1 / c₁ * (2 * spinLevel 1 β) = 2 * spinLevel 1 β / c₁ := by ring
    rw [e']
    linarith
  rw [e]
  exact ((SNN.const_mem h0).add' (SNN.X_mem.smul h1)).add'
    (SNN.single (mul_nonneg h0 (cJ_nonneg 2 hβ)) 2)

omit [Fintype ι] [DecidableEq ι] in
/-- The multiplier of a path of marked links is one. -/
theorem seaMul_eq_one {b : ℝ} {N : Finset (Link3D M)} {q : List (Step M)}
    (hq : ∀ s ∈ q, s.1 ∈ N) : seaMul b N q = 1 := by
  unfold seaMul
  refine Finset.prod_eq_one fun e _ ↦ ?_
  by_cases he : e ∈ N
  · rw [ite_eq_left he]
  · have hc : (q.map Prod.fst).count e = 0 := List.count_eq_zero.mpr fun hm ↦ by
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp hm
      rw [← hse] at he
      exact he (hq s hs)
    rw [ite_eq_right he, hc, pow_zero]

omit [∀ a, NeZero (M a)] [DecidableEq ι] in
/-- **The family of the sea in a phase is of the shape** along every path of marked links. -/
theorem shape_seaFam {β : ℝ} (b : ℝ) (hβ : 0 ≤ β) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (Dd : Finset (Link3D M)) (hdisj : ∀ t, sp t ∉ Dd)
    (σ : ι → Bool) (q : List (Step M)) (hq : ∀ s ∈ q, s.1 ∈ nonSea sp Dd) :
    Shape β b sp Dd σ (seaFam β sp Dd σ) q := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e ↦ ?_⟩
  · unfold seaFam
    exact ite_eq_left ⟨t, rfl, ht⟩
  · have hno : ¬∃ t', sp t = sp t' ∧ σ t' = true := by
      rintro ⟨t', h1, h2⟩
      rw [← hsp h1, ht] at h2
      exact Bool.false_ne_true h2
    unfold seaFam
    rw [ite_eq_right hno, ite_eq_left (sp_mem_nonSea sp Dd t)]
  · have hno : ¬∃ t', e = sp t' ∧ σ t' = true := by
      rintro ⟨t', h1, _⟩
      rw [h1] at he
      exact hdisj t' he
    have hmem : e ∈ nonSea sp Dd := Finset.mem_union.mpr (Or.inr he)
    unfold seaFam
    rw [ite_eq_right hno, ite_eq_left hmem]
  · have hno : ¬∃ t', e = sp t' ∧ σ t' = true := by
      rintro ⟨t', h1, _⟩
      rw [h1] at he
      exact he (sp_mem_nonSea sp Dd t')
    have hc : (q.map Prod.fst).count e = 0 := List.count_eq_zero.mpr fun hm ↦ by
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp hm
      rw [← hse] at he
      exact he (hq s hs)
    unfold seaFam
    rw [ite_eq_right hno, ite_eq_right he, hc, pow_zero, C_1, one_mul, sub_self]
    exact SNN.zero
  · unfold seaFam
    by_cases h1 : ∃ t, e = sp t ∧ σ t = true
    · rw [ite_eq_left h1]
      exact ⟨0, good_X⟩
    · rw [ite_eq_right h1]
      by_cases h2 : e ∈ nonSea sp Dd
      · rw [ite_eq_left h2]
        have h1' : Good (C (1 : ℝ)) 1 := good_const zero_le_one
        rw [C_1] at h1'
        exact ⟨1, h1'⟩
      · rw [ite_eq_right h2]
        exact ⟨1, good_h2P hβ⟩

omit [DecidableEq ι] in
/-- **THE DENSITIES OF THE PHASES.** -/
theorem famMean_seaFam_le (hM : ∀ a, 2 ∣ M a) (hloop : ∀ e : Link3D M, far e ≠ e.1) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {b : ℝ} (hb : 0 < b)
    (hbH : SNN (C b * h2P β - derivative (h2P β))) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (Dd : Finset (Link3D M)) {c₁ Lam : ℝ} (hc₁ : 0 < c₁)
    (hc₁le : c₁ ≤ 2 * spinLevel 1 β) (hc₁1 : c₁ ≤ 1)
    (hLam : ∀ (N : Finset (Link3D M)) (l : Link3D M) (n : ℕ),
      b / 2 * corrSer (b / 2) N (l, false) (l, false) n ≤ Lam) (σ : ι → Bool) :
    famMean (wilsonP χ β) (seaFam β sp Dd σ) ≤
      densNum c₁ (nuC 1 * Lam / 2) (alive σ) *
        famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) := by
  classical
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  by_cases h0 : alive σ = 0
  · have hoff : ∀ t, ¬σ t = true := fun t ht ↦ by
      have h := alive_pos ht
      omega
    have hle : famMean (wilsonP χ β) (seaFam β sp Dd σ) ≤
        famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) := by
      refine famMean_le_sea hβ _ fun e ↦ ?_
      have hno : ¬∃ t, e = sp t ∧ σ t = true := fun ⟨t, _, ht⟩ ↦ hoff t ht
      unfold seaFam
      rw [ite_eq_right hno]
      by_cases he : e ∈ nonSea sp Dd
      · rw [ite_eq_left he]
        exact Or.inl rfl
      · rw [ite_eq_right he]
        exact Or.inr rfl
    unfold densNum
    rw [ite_eq_left h0, one_mul]
    exact hle
  · obtain ⟨t₀, ht₀'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have ht₀ : σ t₀ = true := (Finset.mem_filter.mp ht₀').2
    obtain ⟨A', hA'⟩ : ∃ A' : Finset (Link3D M),
        A' = ((Finset.univ.filter fun t ↦ σ t = true).erase t₀).image sp := ⟨_, rfl⟩
    have hAmem : ∀ e, e ∈ A' ↔ ∃ t, σ t = true ∧ t ≠ t₀ ∧ sp t = e := by
      intro e
      rw [hA', Finset.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 := Finset.mem_erase.mp ht
        exact ⟨t, (Finset.mem_filter.mp h1.2).2, h1.1, rfl⟩
      · rintro ⟨t, h1, h2, rfl⟩
        exact ⟨t, Finset.mem_erase.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩⟩,
          rfl⟩
    have hgA : sp t₀ ∉ A' := by
      intro h
      obtain ⟨t, _, h2, h3⟩ := (hAmem _).mp h
      exact h2 (hsp h3)
    have halive : ∀ e, (∃ t, e = sp t ∧ σ t = true) ↔ (e = sp t₀ ∨ e ∈ A') := by
      intro e
      constructor
      · rintro ⟨t, rfl, ht⟩
        by_cases htt : t = t₀
        · exact Or.inl (by rw [htt])
        · exact Or.inr ((hAmem _).mpr ⟨t, ht, htt, rfl⟩)
      · rintro (h | h)
        · exact ⟨t₀, h, ht₀⟩
        · obtain ⟨t, h1, _, h3⟩ := (hAmem e).mp h
          exact ⟨t, h3.symm, h1⟩
    -- the family with `X` at `sp t₀` and the weight cut at the spin one at the links of `A'`
    obtain ⟨G, hG⟩ : ∃ G : Link3D M → ℝ[X], ∀ e,
        G e = if e = sp t₀ then X else if e ∈ nonSea sp Dd \ A' then 1 else h2P β :=
      ⟨_, fun _ ↦ rfl⟩
    have hN₀ : sp t₀ ∈ nonSea sp Dd \ A' :=
      Finset.mem_sdiff.mpr ⟨sp_mem_nonSea sp Dd t₀, hgA⟩
    have hGX : G (sp t₀) = X := by
      rw [hG, ite_eq_left rfl]
    have hG1 : ∀ e ∈ nonSea sp Dd \ A', e ≠ sp t₀ → G e = 1 := fun e he hne ↦ by
      rw [hG, ite_eq_right hne, ite_eq_left he]
    have hGs : ∀ e, e ∉ nonSea sp Dd \ A' → G e = h2P β := fun e he ↦ by
      have hne : e ≠ sp t₀ := fun h ↦ he (h ▸ hN₀)
      rw [hG, ite_eq_right hne, ite_eq_right he]
    have hGsnn : ∀ e, SNN (G e) := by
      intro e
      by_cases h1 : e = sp t₀
      · rw [h1, hGX]
        exact SNN.X_mem
      · by_cases h2 : e ∈ nonSea sp Dd \ A'
        · rw [hG1 e h2 h1]
          exact SNN.one_mem
        · rw [hGs e h2]
          exact snn_h2P hβ
    have hfmG := famMean_X_le hM hloop hβ1 hβ2 hb hbH (nonSea sp Dd \ A') hN₀ G hGX hG1 hGs
      (hLam (nonSea sp Dd \ A') (sp t₀))
    -- the multipliers
    have hinv0 : (0 : ℝ) ≤ 1 / c₁ := by positivity
    have hinv1 : (1 : ℝ) ≤ 1 / c₁ := (one_le_div hc₁).mpr hc₁1
    have hdom : ∀ e,
        SNN (C (if e ∈ A' then 1 / c₁ else 1) * G e - seaFam β sp Dd σ e) := by
      intro e
      by_cases h1 : e = sp t₀
      · have hal : ∃ t, e = sp t ∧ σ t = true := ⟨t₀, h1, ht₀⟩
        have heA : e ∉ A' := by
          rw [h1]
          exact hgA
        have hs : seaFam β sp Dd σ e = X := by
          unfold seaFam
          exact ite_eq_left hal
        rw [ite_eq_right heA, hs, h1, hGX, C_1, one_mul, sub_self]
        exact SNN.zero
      · by_cases h2 : e ∈ A'
        · have hal : ∃ t, e = sp t ∧ σ t = true := (halive e).mpr (Or.inr h2)
          have hs : seaFam β sp Dd σ e = X := by
            unfold seaFam
            exact ite_eq_left hal
          have hGe : G e = h2P β := hGs e fun h ↦ (Finset.mem_sdiff.mp h).2 h2
          rw [ite_eq_left h2, hs, hGe]
          exact snn_inv_h2P_sub_X hβ hc₁ hc₁le
        · have hal : ¬∃ t, e = sp t ∧ σ t = true := fun h ↦ by
            rcases (halive e).mp h with h' | h'
            · exact h1 h'
            · exact h2 h'
          have hs : seaFam β sp Dd σ e = G e := by
            unfold seaFam
            rw [ite_eq_right hal]
            by_cases h3 : e ∈ nonSea sp Dd
            · rw [ite_eq_left h3, hG1 e (Finset.mem_sdiff.mpr ⟨h3, h2⟩) h1]
            · rw [ite_eq_right h3, hGs e fun h ↦ h3 (Finset.mem_sdiff.mp h).1]
          rw [ite_eq_right h2, hs, C_1, one_mul, sub_self]
          exact SNN.zero
    have hlam0 : ∀ e : Link3D M, (0 : ℝ) ≤ if e ∈ A' then 1 / c₁ else 1 := by
      intro e
      by_cases h : e ∈ A'
      · rw [ite_eq_left h]
        exact hinv0
      · rw [ite_eq_right h]
        exact zero_le_one
    have hprod := famMean_le_prod_mul hw hw0 (snn_seaFam hβ sp Dd σ) hGsnn hlam0 hdom
    have eprod : ∏ e : Link3D M, (if e ∈ A' then 1 / c₁ else (1 : ℝ)) = (1 / c₁) ^ A'.card := by
      rw [Fintype.prod_ite_mem, Finset.prod_const]
    have hcard : A'.card ≤ alive σ - 1 := by
      rw [hA']
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem ht₀']
      exact le_of_eq rfl
    have hpow : (1 / c₁) ^ A'.card ≤ (1 / c₁) ^ (alive σ - 1) := by
      have e : (1 / c₁) ^ (alive σ - 1) =
          (1 / c₁) ^ A'.card * (1 / c₁) ^ (alive σ - 1 - A'.card) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e]
      exact le_mul_of_one_le_right (pow_nonneg hinv0 _) (one_le_pow₀ hinv1)
    have hG0 : 0 ≤ famMean (wilsonP χ β) G := famMean_nonneg hw0 hGsnn
    rw [eprod] at hprod
    have h1 := mul_le_mul_of_nonneg_right hpow hG0
    have h2 := mul_le_mul_of_nonneg_left hfmG (pow_nonneg hinv0 (alive σ - 1))
    unfold densNum
    rw [ite_eq_right h0]
    linarith

end Densities

/-! ## Section 3. The two strands with rational tables -/

section Rational

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [∀ a, NeZero (M a)] in
/-- A step along a marked link may follow every step off the marked links that ends at its first
site. -/
theorem followsW_of_src {N : Finset (Link3D M)} {e : Step M} (he : e.1 ∈ N) (y : Step M)
    (hy : y.1 ∉ N) (hd : stepDst y = stepSrc e) : followsW y e = 1 := by
  unfold followsW
  refine ite_eq_left ⟨hd, fun h ↦ hy ?_⟩
  have hy1 : y.1 = e.1 := (congrArg Prod.fst h).symm
  rw [hy1]
  exact he

/-- A ceiling stays a ceiling when it is raised. -/
theorem ceilOn_weaken {w : Plane4 → SU2Group → ℝ} (hw0 : ∀ q g, 0 ≤ w q g)
    {Θ : (Link3D M → SU2Group) → ℝ} {S : Finset (Link3D M)} {m m' : ℝ} (h : CeilOn w Θ S m)
    (hm : m ≤ m') : CeilOn w Θ S m' := by
  unfold CeilOn at h ⊢
  intro Ψ hΨc hΨ0 hΨf
  have h1 := h Ψ hΨc hΨ0 hΨf
  have h2 : 0 ≤ wmean w (fun _ ↦ 1) Ψ := wmean_nonneg hw0 (fun _ ↦ zero_le_one) hΨ0
  have h3 := mul_le_mul_of_nonneg_right hm h2
  linarith

/-- **THE STATEMENT. The two strands of the spin one with rational tables.** -/
theorem half_sum_closSum_le_rat (hM : ∀ a, 2 ∣ M a) (hloop : ∀ e : Link3D M, far e ≠ e.1)
    {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {b : ℝ} (hb : 0 < b)
    (hbH : SNN (C b * h2P β - derivative (h2P β))) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (tg : ι) (S₁ : Finset (Link3D M))
    (hS₁ : ∀ l ∈ S₁, l ∈ nonSea sp ∅) {ceiQ : ℚ} (hcei : 0 ≤ ceiQ)
    (pinv : List (Step M) → Prop)
    (hpinv : ∀ (p : List (Step M)) (l : Link3D M) (d : Bool), pinv p → l ∉ S₁ →
      pinv (p ++ [(l, d)]))
    (hceil : ∀ p, pinv p →
      CeilOn (wilsonP χ β) (fun V ↦ χ (walkVal p V) ^ 2) S₁ ((ceiQ : ℚ) : ℝ))
    {c₁Q LamQ nuQ : ℚ} (hc₁ : 0 < c₁Q) (hc₁le : ((c₁Q : ℚ) : ℝ) ≤ 2 * spinLevel 1 β)
    (hc₁1 : c₁Q ≤ 1)
    (hLam : ∀ (N : Finset (Link3D M)) (l : Link3D M) (n : ℕ),
      b / 2 * corrSer (b / 2) N (l, false) (l, false) n ≤ ((LamQ : ℚ) : ℝ))
    (hnu : nuC 1 = ((nuQ : ℚ) : ℝ)) (a₁ : Site3D M) (cl₁ : Step M)
    (hcl₁ : ∀ y : Step M, y.1 ∉ nonSea sp ∅ → stepDst y = a₁ → followsW y cl₁ = 1)
    {arr₁ rcl₁ arr₂ rcl₂ : ι → Bool → ℚ} {rho : ι → Bool → ι → Bool → ℚ}
    (harr₁ : ∀ t d, stepDst ((sp t, d) : Step M) = a₁ → 1 ≤ arr₁ t d)
    (harr₁0 : ∀ t d, 0 ≤ arr₁ t d)
    (hrcl₁ : ∀ t d n,
      b / 2 * corrSer (b / 2) (nonSea sp ∅) cl₁ (sp t, d) n ≤ ((rcl₁ t d : ℚ) : ℝ))
    (harr₂ : ∀ t d, stepDst ((sp t, d) : Step M) = (sp tg).1 → 1 ≤ arr₂ t d)
    (harr₂0 : ∀ t d, 0 ≤ arr₂ t d)
    (hrcl₂ : ∀ t d n,
      b / 2 * corrSer (b / 2) (nonSea sp ∅) (sp tg, false) (sp t, d) n ≤
        ((rcl₂ t d : ℚ) : ℝ))
    (hrho : ∀ t' d' t d n,
      b / 2 * corrSer (b / 2) (nonSea sp ∅) (sp t', d') (sp t, d) n +
        (followsW ((sp t, d) : Step M) (sp t', d') : ℝ) ≤ ((rho t' d' t d : ℚ) : ℝ))
    (σ : ι → Bool) (hσS : ∀ l ∈ S₁, ∀ t, l = sp t → σ t = false) (P : Link3D M → ℝ[X])
    (p : List (Step M)) (hSh : Shape β b sp ∅ σ P p) (hp : pinv p) {l : Link3D M}
    (hl : l ∈ nonSea sp ∅) (c : Site3D M) {r0cl : ℚ} {r0 : ι → Bool → ℚ}
    (h0cl : ∀ n,
      b / 2 * corrSer (b / 2) (nonSea sp ∅) cl₁ (l, stB c l) n ≤ ((r0cl : ℚ) : ℝ))
    (h0 : ∀ t' d' n, b / 2 * corrSer (b / 2) (nonSea sp ∅) (sp t', d') (l, stB c l) n +
        (followsW ((l, stB c l) : Step M) (sp t', d') : ℝ) ≤ ((r0 t' d' : ℚ) : ℝ)) (n : ℕ) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth c l)).erase l,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum n P a₁ (oth c l) p k V) ≤
      seaMul b (nonSea sp ∅) p *
        (famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) *
          ((startVal
            (Kc1 tg ceiQ nuQ (fun σ ↦ densNum c₁Q (nuQ * LamQ / 2) (alive σ)) arr₂ rcl₂ rho)
            arr₁ rcl₁ rho σ r0cl r0 : ℚ) : ℝ)) := by
  have hβ : 0 ≤ β := by linarith
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  have hZ0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  have hx0 : (0 : ℝ) ≤ b / 2 := by positivity
  have hc₁R : (0 : ℝ) < ((c₁Q : ℚ) : ℝ) := by exact_mod_cast hc₁
  have hc₁1R : ((c₁Q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hc₁1
  have hLam0 : (0 : ℝ) ≤ ((LamQ : ℚ) : ℝ) :=
    (mul_nonneg hx0 (corrSer_nonneg hx0 ∅ _ _ 0)).trans (hLam ∅ l 0)
  have hdens := famMean_seaFam_le hM hloop hβ1 hβ2 hb hbH sp hsp ∅ hc₁R hc₁le hc₁1R hLam
  have hdR0 : ∀ τ : ι → Bool,
      0 ≤ densNum ((c₁Q : ℚ) : ℝ) (nuC 1 * ((LamQ : ℚ) : ℝ) / 2) (alive τ) := by
    intro τ
    unfold densNum
    by_cases h : alive τ = 0
    · rw [ite_eq_left h]
      exact zero_le_one
    · rw [ite_eq_right h]
      have h1 : (0 : ℝ) ≤ 1 / ((c₁Q : ℚ) : ℝ) := by positivity
      exact mul_nonneg (div_nonneg (mul_nonneg (nuC_nonneg 1) hLam0) (by norm_num))
        (pow_nonneg h1 _)
  have hTS := half_sum_closSum_le_twoStrand hM hloop hβ1 hβ2 hb hbH sp hsp ∅
    (fun _ ↦ Finset.notMem_empty _) tg S₁ hS₁ (cei := ((ceiQ : ℚ) : ℝ))
    (by exact_mod_cast hcei) pinv hpinv hceil
    (fun τ ↦ famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) *
      densNum ((c₁Q : ℚ) : ℝ) (nuC 1 * ((LamQ : ℚ) : ℝ) / 2) (alive τ))
    (fun τ ↦ mul_nonneg hZ0 (hdR0 τ))
    (fun τ ↦ (hdens τ).trans (le_of_eq (mul_comm _ _))) a₁ cl₁ hcl₁
    (arr₁ := fun t d ↦ ((arr₁ t d : ℚ) : ℝ)) (rcl₁ := fun t d ↦ ((rcl₁ t d : ℚ) : ℝ))
    (arr₂ := fun t d ↦ ((arr₂ t d : ℚ) : ℝ)) (rcl₂ := fun t d ↦ ((rcl₂ t d : ℚ) : ℝ))
    (rho := fun t' d' t d ↦ ((rho t' d' t d : ℚ) : ℝ))
    (fun t d h ↦ by exact_mod_cast harr₁ t d h) (fun t d ↦ by exact_mod_cast harr₁0 t d) hrcl₁
    (fun t d h ↦ by exact_mod_cast harr₂ t d h) (fun t d ↦ by exact_mod_cast harr₂0 t d) hrcl₂
    hrho σ hσS P p hSh hp hl c (r0cl := ((r0cl : ℚ) : ℝ))
    (r0 := fun t' d' ↦ ((r0 t' d' : ℚ) : ℝ)) h0cl h0 n
  -- the mean of the sea out of the numbers
  rw [Kc1_smul, startVal_smul] at hTS
  -- the numbers are the casts of the rational numbers
  have ed : ∀ τ : ι → Bool,
      (Rat.castHom ℝ) (densNum c₁Q (nuQ * LamQ / 2) (alive τ)) =
        densNum ((c₁Q : ℚ) : ℝ) (nuC 1 * ((LamQ : ℚ) : ℝ) / 2) (alive τ) := by
    intro τ
    rw [map_densNum, map_div₀, map_mul, map_ofNat, hnu]
    rfl
  have eK : (fun τ : ι → Bool ↦ (Rat.castHom ℝ)
        (Kc1 tg ceiQ nuQ (fun σ ↦ densNum c₁Q (nuQ * LamQ / 2) (alive σ)) arr₂ rcl₂ rho τ)) =
      Kc1 tg ((ceiQ : ℚ) : ℝ) (nuC 1)
        (fun τ ↦ densNum ((c₁Q : ℚ) : ℝ) (nuC 1 * ((LamQ : ℚ) : ℝ) / 2) (alive τ))
        (fun t d ↦ ((arr₂ t d : ℚ) : ℝ)) (fun t d ↦ ((rcl₂ t d : ℚ) : ℝ))
        (fun t' d' t d ↦ ((rho t' d' t d : ℚ) : ℝ)) := by
    funext τ
    rw [map_Kc1, funext ed, hnu]
    rfl
  have eS := map_startVal (Rat.castHom ℝ)
    (Kc1 tg ceiQ nuQ (fun σ ↦ densNum c₁Q (nuQ * LamQ / 2) (alive σ)) arr₂ rcl₂ rho)
    arr₁ rcl₁ rho σ r0cl r0
  rw [eK] at eS
  have eS' : ((startVal
        (Kc1 tg ceiQ nuQ (fun σ ↦ densNum c₁Q (nuQ * LamQ / 2) (alive σ)) arr₂ rcl₂ rho)
        arr₁ rcl₁ rho σ r0cl r0 : ℚ) : ℝ) =
      startVal (Kc1 tg ((ceiQ : ℚ) : ℝ) (nuC 1)
          (fun τ ↦ densNum ((c₁Q : ℚ) : ℝ) (nuC 1 * ((LamQ : ℚ) : ℝ) / 2) (alive τ))
          (fun t d ↦ ((arr₂ t d : ℚ) : ℝ)) (fun t d ↦ ((rcl₂ t d : ℚ) : ℝ))
          (fun t' d' t d ↦ ((rho t' d' t d : ℚ) : ℝ)))
        (fun t d ↦ ((arr₁ t d : ℚ) : ℝ)) (fun t d ↦ ((rcl₁ t d : ℚ) : ℝ))
        (fun t' d' t d ↦ ((rho t' d' t d : ℚ) : ℝ)) σ ((r0cl : ℚ) : ℝ)
        (fun t' d' ↦ ((r0 t' d' : ℚ) : ℝ)) := eS
  rw [eS']
  exact hTS

end Rational

end

end Aperanton.TwoStrandsWithRationalTables4D
