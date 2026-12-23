/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NumbersOfThePhasesOfTheMarkedLinksFromTablesAndTheDensityOfXAtALinkOfTheSea4D

/-!
# The closing terms of the walks of the spin one by two strands, with the numbers of the phases

Namespace `Aperanton.TwoStrandsOfTheSpinOne4D`.

A walk of the spin one at a link `g = sp tg` in the sea cut at the spin one meets special links
(the links that carry `X`) and closes either after it has passed `g` (one walk), or with `X`
left at `g` (then the bond along `g` is a second walk, under the mean with the square of the
character of the first walk as a factor). Here the two are put together: the closing numbers of
the first strand are a ceiling times a density for one walk, and half the start of the second
strand for two walks, and the numbers of the phases of both strands are defined by one
recursion over the number of the flags that are on.

* `alive σ`: the number of the flags that are on; `alive_update`.
* `Efun Kc arr rcl rho n σ t d`: THE NUMBERS OF A STRAND, over any division ring:
  `Efun (n+1) σ t d = Kc (σ − t) (arr t d + rcl t d) +
     (1/2) ∑ [σ − t alive at t'] Efun n (σ − t) t' d' · rho t' d' t d`.
* `startVal`: the start of a strand after a step: `Kc σ r0cl + (1/2) ∑ [σ t'] E σ t' d' r0 t' d'`.
* `Kc2`, `Kc1`: the closing numbers of the second strand (`cei · nu · dens σ`) and of the first
  (`cei · dens σ` when the flag of `g` is off, half the start of the second strand when it is
  on).
* `Efun_nonneg`, `startVal_nonneg`, `Efun_alive_eq`, `map_Efun`, `map_startVal`: the recursion
  at the number of the flags that are on, and its image under a homomorphism of rings.
* `closing_le_second_strand_start`: a closing term of the first strand with `X` left at `g` is
  at most the multiplier times half the start of the second strand.
* `half_sum_closSum_le_twoStrand`: THE STATEMENT. For a family of the shape, a first walk with
  a ceiling `cei` on a set of links that are never alive, densities `dens σ` of the phases,
  and tables above the arrivals and the series of the walks between the steps along the special
  links: after a step along a marked link, half the sum over the next links of the means of
  the closing terms of the walks is at most the multiplier times
  `startVal (Kc1 …) arr₁ rcl₁ rho σ r0cl r0`.

No constant of the lattice enters; the tables are hypotheses.

THE CONTROLS: with no special link but `g` and the flag of `g` off the statement is the bound
of one walk, `cei · dens · r0cl`; `map_Efun` at the identity is `rfl`.

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.TwoStrandsOfTheSpinOne4D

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
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.FirstRungFromTheSpinOneSea4D (h2P snn_h2P)
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.ClosingTermsByOneSplitMember4D (ceilOn_ceilOff)
open Aperanton.ClosingTermsWithMarkedLinks4D
open Aperanton.WalksInTheSeaWithMarkedLinks4D
open Aperanton.NumbersOfThePhasesFromTables4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (nuC nuC_nonneg ceilOff)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The numbers of a strand -/

section Evaluator

variable {K : Type*} [DivisionRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of the flags that are on. -/
def alive (σ : ι → Bool) : ℕ := (Finset.univ.filter fun t ↦ σ t = true).card

omit [DecidableEq ι] in
theorem alive_pos {σ : ι → Bool} {t : ι} (ht : σ t = true) : 0 < alive σ :=
  Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩

theorem alive_update (σ : ι → Bool) {t : ι} (ht : σ t = true) :
    alive (Function.update σ t false) + 1 = alive σ := by
  have hpos := alive_pos ht
  unfold alive at hpos ⊢
  have e : (Finset.univ.filter fun s ↦ Function.update σ t false s = true) =
      (Finset.univ.filter fun s ↦ σ s = true).erase t := by
    ext s
    by_cases hs : s = t
    · rw [hs]
      simp
    · simp [hs]
  rw [e, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)]
  omega

/-- **The numbers of a strand.** -/
def Efun (Kc : (ι → Bool) → K) (arr rcl : ι → Bool → K) (rho : ι → Bool → ι → Bool → K) :
    ℕ → (ι → Bool) → ι → Bool → K
  | 0, _, _, _ => 0
  | n + 1, σ, t, d =>
    Kc (Function.update σ t false) * (arr t d + rcl t d) +
      1 / 2 * ∑ t' : ι, ∑ d' : Bool,
        if Function.update σ t false t' = true then
          Efun Kc arr rcl rho n (Function.update σ t false) t' d' * rho t' d' t d
        else 0

/-- **The start of a strand** after a step with the numbers `r0cl`, `r0`. -/
def startVal (Kc : (ι → Bool) → K) (arr rcl : ι → Bool → K) (rho : ι → Bool → ι → Bool → K)
    (σ : ι → Bool) (r0cl : K) (r0 : ι → Bool → K) : K :=
  Kc σ * r0cl + 1 / 2 * ∑ t' : ι, ∑ d' : Bool,
    if σ t' = true then Efun Kc arr rcl rho (alive σ) σ t' d' * r0 t' d' else 0

/-- The closing numbers of the second strand: the ceiling of two walks times the density. -/
def Kc2 (cei nu : K) (dens : (ι → Bool) → K) (σ : ι → Bool) : K := cei * nu * dens σ

/-- The closing numbers of the first strand: the ceiling of one walk times the density when
the flag of `tg` is off, half the start of the second strand when it is on. -/
def Kc1 (tg : ι) (cei nu : K) (dens : (ι → Bool) → K) (arr₂ rcl₂ : ι → Bool → K)
    (rho : ι → Bool → ι → Bool → K) (σ : ι → Bool) : K :=
  if σ tg = true then
    1 / 2 * startVal (Kc2 cei nu dens) arr₂ rcl₂ rho (Function.update σ tg false)
      (rcl₂ tg false) (fun t' d' ↦ rho t' d' tg false)
  else cei * dens σ

/-- The recursion at the number of the flags that are on. -/
theorem Efun_alive_eq (Kc : (ι → Bool) → K) (arr rcl : ι → Bool → K)
    (rho : ι → Bool → ι → Bool → K) (σ : ι → Bool) {t : ι} (ht : σ t = true) (d : Bool) :
    Efun Kc arr rcl rho (alive σ) σ t d =
      Kc (Function.update σ t false) * (arr t d + rcl t d) +
        1 / 2 * ∑ t' : ι, ∑ d' : Bool,
          if Function.update σ t false t' = true then
            Efun Kc arr rcl rho (alive (Function.update σ t false))
              (Function.update σ t false) t' d' * rho t' d' t d
          else 0 := by
  have e : Efun Kc arr rcl rho (alive σ) σ t d =
      Efun Kc arr rcl rho (alive (Function.update σ t false) + 1) σ t d := by
    rw [alive_update σ ht]
  rw [e, Efun]

/-- The numbers of a strand under a homomorphism of rings. -/
theorem map_Efun {L : Type*} [DivisionRing L] (φ : K →+* L) (Kc : (ι → Bool) → K)
    (arr rcl : ι → Bool → K) (rho : ι → Bool → ι → Bool → K) :
    ∀ (n : ℕ) (σ : ι → Bool) (t : ι) (d : Bool),
      φ (Efun Kc arr rcl rho n σ t d) =
        Efun (fun σ ↦ φ (Kc σ)) (fun t d ↦ φ (arr t d)) (fun t d ↦ φ (rcl t d))
          (fun t' d' t d ↦ φ (rho t' d' t d)) n σ t d := by
  intro n
  induction n with
  | zero =>
    intro σ t d
    rw [Efun, Efun, map_zero]
  | succ m ih =>
    intro σ t d
    rw [Efun, Efun, map_add, map_mul, map_mul, map_add, map_sum, map_div₀, map_one, map_ofNat]
    congr 2
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    by_cases h : Function.update σ t false t' = true
    · rw [ite_eq_left h, ite_eq_left h, map_mul, ih]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]

/-- The start of a strand under a homomorphism of rings. -/
theorem map_startVal {L : Type*} [DivisionRing L] (φ : K →+* L) (Kc : (ι → Bool) → K)
    (arr rcl : ι → Bool → K) (rho : ι → Bool → ι → Bool → K) (σ : ι → Bool) (r0cl : K)
    (r0 : ι → Bool → K) :
    φ (startVal Kc arr rcl rho σ r0cl r0) =
      startVal (fun σ ↦ φ (Kc σ)) (fun t d ↦ φ (arr t d)) (fun t d ↦ φ (rcl t d))
        (fun t' d' t d ↦ φ (rho t' d' t d)) σ (φ r0cl) (fun t d ↦ φ (r0 t d)) := by
  unfold startVal
  rw [map_add, map_mul, map_mul, map_sum, map_div₀, map_one, map_ofNat]
  congr 2
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  by_cases h : σ t' = true
  · rw [ite_eq_left h, ite_eq_left h, map_mul, map_Efun]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

end Evaluator

section RealNumbers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Efun_nonneg {Kc : (ι → Bool) → ℝ} {arr rcl : ι → Bool → ℝ}
    {rho : ι → Bool → ι → Bool → ℝ} (hKc : ∀ σ, 0 ≤ Kc σ) (harr : ∀ t d, 0 ≤ arr t d)
    (hrcl : ∀ t d, 0 ≤ rcl t d) (hrho : ∀ t' d' t d, 0 ≤ rho t' d' t d) :
    ∀ (n : ℕ) (σ : ι → Bool) (t : ι) (d : Bool), 0 ≤ Efun Kc arr rcl rho n σ t d := by
  intro n
  induction n with
  | zero =>
    intro σ t d
    exact le_of_eq (by rw [Efun])
  | succ m ih =>
    intro σ t d
    rw [Efun]
    refine add_nonneg (mul_nonneg (hKc _) (add_nonneg (harr t d) (hrcl t d)))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun t' _ ↦ Finset.sum_nonneg fun d' _ ↦ ?_))
    by_cases h : Function.update σ t false t' = true
    · rw [ite_eq_left h]
      exact mul_nonneg (ih _ t' d') (hrho t' d' t d)
    · rw [ite_eq_right h]

theorem startVal_nonneg {Kc : (ι → Bool) → ℝ} {arr rcl : ι → Bool → ℝ}
    {rho : ι → Bool → ι → Bool → ℝ} (hKc : ∀ σ, 0 ≤ Kc σ) (harr : ∀ t d, 0 ≤ arr t d)
    (hrcl : ∀ t d, 0 ≤ rcl t d) (hrho : ∀ t' d' t d, 0 ≤ rho t' d' t d) (σ : ι → Bool)
    {r0cl : ℝ} {r0 : ι → Bool → ℝ} (h0cl : 0 ≤ r0cl) (h0 : ∀ t d, 0 ≤ r0 t d) :
    0 ≤ startVal Kc arr rcl rho σ r0cl r0 := by
  unfold startVal
  refine add_nonneg (mul_nonneg (hKc σ) h0cl)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun t' _ ↦ Finset.sum_nonneg fun d' _ ↦ ?_))
  by_cases h : σ t' = true
  · rw [ite_eq_left h]
    exact mul_nonneg (Efun_nonneg hKc harr hrcl hrho _ σ t' d') (h0 t' d')
  · rw [ite_eq_right h]

end RealNumbers

/-! ## Section 2. The two strands -/

section TwoStrands

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [∀ a, NeZero (M a)] in
/-- A step off a set of links that ends at the first site of a link of the set may be followed
by the step along the link from that site. -/
theorem followsW_base {N : Finset (Link3D M)} {l : Link3D M} (hl : l ∈ N) (y : Step M)
    (hy : y.1 ∉ N) (hd : stepDst y = l.1) : followsW y ((l, false) : Step M) = 1 := by
  have hsrc : stepSrc ((l, false) : Step M) = l.1 := by simp [stepSrc]
  unfold followsW
  refine ite_eq_left ⟨hd.trans hsrc.symm, fun h ↦ hy ?_⟩
  have hy1 : y.1 = l := (congrArg Prod.fst h).symm
  rw [hy1]
  exact hl

/-- **A closing term of the first strand with `X` left at the link `sp tg`**: at most the
multiplier times half the start of the second strand. -/
theorem closing_le_second_strand_start (hM : ∀ a, 2 ∣ M a)
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {b : ℝ} (hb : 0 < b)
    (hbH : SNN (C b * h2P β - derivative (h2P β))) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (Dd : Finset (Link3D M)) (hdisj : ∀ t, sp t ∉ Dd) (tg : ι)
    (S₁ : Finset (Link3D M)) (hS₁ : ∀ l ∈ S₁, l ∈ nonSea sp Dd) {cei : ℝ} (hcei : 0 ≤ cei)
    (dens : (ι → Bool) → ℝ) (hdens0 : ∀ σ, 0 ≤ dens σ)
    (hdens : ∀ σ, famMean (wilsonP χ β) (seaFam β sp Dd σ) ≤ dens σ)
    {arr₂ rcl₂ : ι → Bool → ℝ} {rho : ι → Bool → ι → Bool → ℝ}
    (harr₂ : ∀ t d, stepDst ((sp t, d) : Step M) = (sp tg).1 → 1 ≤ arr₂ t d)
    (harr₂0 : ∀ t d, 0 ≤ arr₂ t d)
    (hrcl₂ : ∀ t d n,
      b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp tg, false) (sp t, d) n ≤ rcl₂ t d)
    (hrho : ∀ t' d' t d n,
      b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp t', d') (sp t, d) n +
        (followsW ((sp t, d) : Step M) (sp t', d') : ℝ) ≤ rho t' d' t d)
    {τ : ι → Bool} {Q : Link3D M → ℝ[X]} {q : List (Step M)} (hQ : Shape β b sp Dd τ Q q)
    (hg : τ tg = true) (hq2 : ∀ l ∈ S₁, ∀ t, l = sp t → τ t = false)
    (hceilq : CeilOn (wilsonP χ β) (fun V ↦ χ (walkVal q V) ^ 2) S₁ cei) :
    wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ χ (walkVal q V) ^ 2 * linkPP Q V) ≤
      seaMul b (nonSea sp Dd) q *
        (1 / 2 * startVal (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (Function.update τ tg false)
          (rcl₂ tg false) (fun t' d' ↦ rho t' d' tg false)) := by
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hx0 : (0 : ℝ) ≤ b / 2 := by positivity
  have hrcl₂0 : ∀ t d, 0 ≤ rcl₂ t d := fun t d ↦
    (mul_nonneg hx0 (corrSer_nonneg hx0 _ _ _ 0)).trans (hrcl₂ t d 0)
  have hrho0 : ∀ t' d' t d, 0 ≤ rho t' d' t d := fun t' d' t d ↦
    (add_nonneg (mul_nonneg hx0 (corrSer_nonneg hx0 _ _ _ 0)) (Nat.cast_nonneg _)).trans
      (hrho t' d' t d 0)
  have hK2 : ∀ ρ, 0 ≤ Kc2 cei (nuC 1) dens ρ := fun ρ ↦ by
    unfold Kc2
    exact mul_nonneg (mul_nonneg hcei (nuC_nonneg 1)) (hdens0 ρ)
  have hE2 : ∀ (ρ : ι → Bool) (t : ι) (d : Bool),
      0 ≤ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d := fun ρ t d ↦
    Efun_nonneg hK2 harr₂0 hrcl₂0 hrho0 _ ρ t d
  have hcl₂ : ∀ y : Step M, y.1 ∉ nonSea sp Dd → stepDst y = (sp tg).1 →
      followsW y ((sp tg, false) : Step M) = 1 := fun y hy hd ↦
    followsW_base (sp_mem_nonSea sp Dd tg) y hy hd
  have hEt2 := hE_of_tables (sp tg).1 hb sp hsp Dd hK2
    (E' := fun ρ t d ↦ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d) hE2
    (sp tg, false) hcl₂ harr₂ harr₂0 hrcl₂ hrho
    (fun ρ t d ht ↦ (Efun_alive_eq (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho ρ ht d).ge)
  -- the bond along `sp tg`
  have h4 := wmean_closing_le_second_strand hloop hQ hg
    (continuous_const : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) q
  have hQ2 : Shape β b sp Dd (Function.update τ tg false) (Function.update Q (sp tg) 1)
      (q ++ [((sp tg, false) : Step M)]) := by
    have h := shape_exit hsp hdisj hQ hg false
    rw [hQ.1 tg hg, derivative_X] at h
    exact h
  have hgS : sp tg ∉ S₁ := fun h ↦ by
    have h' := hq2 (sp tg) h tg rfl
    rw [h'] at hg
    exact Bool.false_ne_true hg
  -- the closing terms of the second strand
  have hclose2 : ∀ (ρ : ι → Bool) (R : Link3D M → ℝ[X]) (r : List (Step M)),
      Shape β b sp Dd ρ R (q ++ r) →
        ((r.map Prod.fst).count (sp tg) = 1 ∧ ρ tg = false ∧
          (∀ l ∈ S₁, l ∉ r.map Prod.fst) ∧ ∀ l ∈ S₁, ∀ t, l = sp t → ρ t = false) →
        wmean (wilsonP χ β) (fun V ↦ 1 * χ (walkVal q V) ^ 2)
            (fun V ↦ χ (walkVal r V) ^ 2 * linkPP R V) ≤
          seaMul b (nonSea sp Dd) (q ++ r) * Kc2 cei (nuC 1) dens ρ := by
    intro ρ R r hR hr
    obtain ⟨h1, h2, h3, h4'⟩ := hr
    have hΘ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal r V) ^ 2 :=
      ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal r)).pow 2
    have hc1 := ceilOn_ceilOff hM hβ1 hβ2 r ({sp tg} : Finset (Link3D M))
    have hc := ceilOn_mul hΘ (fun V ↦ sq_nonneg _) hcei hc1 hceilq
      (fun e he V y ↦ by
        rw [walkVal_update_off r (h3 e he) V y])
    have hc' := ceilOn_congr hc
      (Θ' := fun V ↦ 1 * χ (walkVal q V) ^ 2 * χ (walkVal r V) ^ 2)
      (fun V ↦ by
        show 1 * χ (walkVal q V) ^ 2 * χ (walkVal r V) ^ 2 =
          χ (walkVal r V) ^ 2 * χ (walkVal q V) ^ 2
        ring)
    have hm : cei * ceilOff ({sp tg} : Finset (Link3D M))ᶜ r ≤ cei * nuC 1 :=
      mul_le_mul_of_nonneg_left (ceilOff_le_nuC_of_count h1) hcei
    have hRS : ∀ e ∈ ({sp tg} : Finset (Link3D M)) ∪ S₁, ∃ k : ℝ, R e = C k := by
      intro e he
      refine ⟨1, ?_⟩
      rw [C_1]
      rcases Finset.mem_union.mp he with h | h
      · rw [Finset.mem_singleton.mp h]
        exact hR.2.1 tg h2
      · rcases Finset.mem_union.mp (hS₁ e h) with h' | h'
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h'
          exact hR.2.1 t (h4' _ h t rfl)
        · exact hR.2.2.1 e h'
    have h5 := wmean_closing_le_ceil hβ hb.le hR (fun V ↦ 1 * χ (walkVal q V) ^ 2) r hc' hm
      (mul_nonneg hcei (nuC_nonneg 1)) hRS
    have hsM := seaMul_nonneg hb.le (nonSea sp Dd) (q ++ r)
    have h6 := mul_le_mul_of_nonneg_left (hdens ρ)
      (mul_nonneg (mul_nonneg hcei (nuC_nonneg 1)) hsM)
    unfold Kc2
    linarith
  -- the walks of the second strand
  have hwalk2 := wmean_closSum_le_flagVal hw
    (Φ := fun V ↦ 1 * χ (walkVal q V) ^ 2)
    (continuous_const.mul
      (((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal q)).pow 2))
    hb.le hbH (sp tg).1 sp hsp Dd hdisj q
    (fun ρ r ↦ (r.map Prod.fst).count (sp tg) = 1 ∧ ρ tg = false ∧
      (∀ l ∈ S₁, l ∉ r.map Prod.fst) ∧ ∀ l ∈ S₁, ∀ t, l = sp t → ρ t = false)
    (fun ρ r i d hr hi ↦ by
      obtain ⟨h1, h2, h3, h4'⟩ := hr
      have hig : sp tg ≠ i := fun h ↦ hi (h ▸ sp_mem_nonSea sp Dd tg)
      refine ⟨?_, h2, ?_, h4'⟩
      · rw [count_append_step, ite_eq_right hig, add_zero]
        exact h1
      · intro l hl hm
        rw [List.map_append, List.mem_append] at hm
        rcases hm with hm | hm
        · exact h3 l hl hm
        · have hli : l = i := by simpa using hm
          exact hi (hli ▸ hS₁ l hl))
    (fun ρ r t d hr ht ↦ by
      obtain ⟨h1, h2, h3, h4'⟩ := hr
      have htg : t ≠ tg := by
        intro h
        rw [h, h2] at ht
        exact Bool.false_ne_true ht
      have hsg : sp tg ≠ sp t := fun h ↦ htg (hsp h).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [count_append_step, ite_eq_right hsg, add_zero]
        exact h1
      · rw [Function.update_of_ne (Ne.symm htg)]
        exact h2
      · intro l hl hm
        rw [List.map_append, List.mem_append] at hm
        rcases hm with hm | hm
        · exact h3 l hl hm
        · have hlt : l = sp t := by simpa using hm
          have h' := h4' l hl t hlt
          rw [h'] at ht
          exact Bool.false_ne_true ht
      · intro l hl t' hlt'
        by_cases htt : t' = t
        · rw [htt, Function.update_self]
        · rw [Function.update_of_ne htt]
          exact h4' l hl t' hlt')
    (Kc2 cei (nuC 1) dens) hK2 hclose2
    (fun ρ e ↦ stepLook sp
      (fun t d ↦ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d) e)
    (fun ρ e ↦ stepLook_nonneg sp (hE2 ρ) e) hEt2
    (Function.update τ tg false) (famDeg (Function.update Q (sp tg) 1))
    (Function.update Q (sp tg) 1) (far (sp tg)) [((sp tg, false) : Step M)]
  have hp2 : ((([((sp tg, false) : Step M)] : List (Step M)).map Prod.fst).count (sp tg) = 1 ∧
      Function.update τ tg false tg = false ∧
      (∀ l ∈ S₁, l ∉ ([((sp tg, false) : Step M)] : List (Step M)).map Prod.fst) ∧
      ∀ l ∈ S₁, ∀ t, l = sp t → Function.update τ tg false t = false) := by
    refine ⟨by simp, Function.update_self tg false τ, ?_, ?_⟩
    · intro l hl hm
      have hlg : l = sp tg := by simpa using hm
      exact hgS (hlg ▸ hl)
    · intro l hl t hlt
      by_cases htt : t = tg
      · rw [htt, Function.update_self]
      · rw [Function.update_of_ne htt]
        exact hq2 l hl t hlt
  have hmul2 : seaMul b (nonSea sp Dd) (q ++ [((sp tg, false) : Step M)]) =
      seaMul b (nonSea sp Dd) q :=
    seaMul_append_of_mem q (sp_mem_nonSea sp Dd tg) false
  have hk : ∀ k ∈ atS Finset.univ (far (sp tg)),
      wmean (wilsonP χ β) (fun V ↦ 1 * χ (walkVal q V) ^ 2)
          (fun V ↦ closSum (famDeg (Function.update Q (sp tg) 1))
            (Function.update Q (sp tg) 1) (sp tg).1 (far (sp tg)) [(sp tg, false)] k V) ≤
        seaMul b (nonSea sp Dd) q *
          flagVal (sp tg).1 b sp Dd (Kc2 cei (nuC 1) dens)
            (fun ρ e ↦ stepLook sp
              (fun t d ↦ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d) e)
            (Function.update τ tg false) (famDeg (Function.update Q (sp tg) 1))
            (k, stB (far (sp tg)) k) := by
    intro k hk
    have h := hwalk2 k hQ2 hp2 hk
    rw [hmul2] at h
    exact h
  have hsumk := Finset.sum_le_sum hk
  rw [← Finset.mul_sum] at hsumk
  -- the step along `sp tg` itself has no value
  have hlat : sp tg ∈ atS Finset.univ (far (sp tg)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (sp tg), Or.inr rfl⟩
  have hsplit := Finset.add_sum_erase (atS Finset.univ (far (sp tg)))
    (fun k ↦ flagVal (sp tg).1 b sp Dd (Kc2 cei (nuC 1) dens)
      (fun ρ e ↦ stepLook sp
        (fun t d ↦ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d) e)
      (Function.update τ tg false) (famDeg (Function.update Q (sp tg) 1))
      (k, stB (far (sp tg)) k)) hlat
  have hl0 : flagVal (sp tg).1 b sp Dd (Kc2 cei (nuC 1) dens)
      (fun ρ e ↦ stepLook sp
        (fun t d ↦ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d) e)
      (Function.update τ tg false) (famDeg (Function.update Q (sp tg) 1))
      (sp tg, stB (far (sp tg)) (sp tg)) = 0 := by
    unfold flagVal
    rw [phaseVal_of_mem _ _ _ _ _ (s := ((sp tg, stB (far (sp tg)) (sp tg)) : Step M))
      (sp_mem_nonSea sp Dd tg)]
    refine flagE_of_not _ _ ?_
    rintro ⟨t, h1, h2⟩
    have htt : t = tg := (hsp h1).symm
    rw [htt, Function.update_self] at h2
    exact Bool.false_ne_true h2
  rw [hl0, zero_add] at hsplit
  rw [← hsplit] at hsumk
  -- the start of the second strand
  have e1 : oth (sp tg).1 (sp tg) = far (sp tg) := oth_base rfl
  have e2 : stB (sp tg).1 (sp tg) = false := by
    unfold SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
    exact ite_eq_left rfl
  have hS2 := half_sum_flagVal_le_table (sp tg).1 hb sp hsp Dd hK2
    (E' := fun ρ t d ↦ Efun (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (alive ρ) ρ t d) hE2
    (sp tg, false) hcl₂ (Function.update τ tg false) (sp_mem_nonSea sp Dd tg) (sp tg).1
    (r0cl := rcl₂ tg false) (r0 := fun t' d' ↦ rho t' d' tg false)
    (fun n ↦ by
      rw [e2]
      exact hrcl₂ tg false n)
    (fun t' d' n ↦ by
      rw [e2]
      exact hrho t' d' tg false n)
    (famDeg (Function.update Q (sp tg) 1))
  rw [e1] at hS2
  have hsM := seaMul_nonneg hb.le (nonSea sp Dd) q
  have h7 := mul_le_mul_of_nonneg_left hS2 hsM
  unfold startVal
  linarith

/-- **THE STATEMENT. Half the sum of the closing terms of the walks of the first strand after a
step along a marked link, by the numbers of the two strands.** -/
theorem half_sum_closSum_le_twoStrand (hM : ∀ a, 2 ∣ M a)
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {b : ℝ} (hb : 0 < b)
    (hbH : SNN (C b * h2P β - derivative (h2P β))) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (Dd : Finset (Link3D M)) (hdisj : ∀ t, sp t ∉ Dd) (tg : ι)
    (S₁ : Finset (Link3D M)) (hS₁ : ∀ l ∈ S₁, l ∈ nonSea sp Dd) {cei : ℝ} (hcei : 0 ≤ cei)
    (pinv : List (Step M) → Prop)
    (hpinv : ∀ (p : List (Step M)) (l : Link3D M) (d : Bool), pinv p → l ∉ S₁ →
      pinv (p ++ [(l, d)]))
    (hceil : ∀ p, pinv p → CeilOn (wilsonP χ β) (fun V ↦ χ (walkVal p V) ^ 2) S₁ cei)
    (dens : (ι → Bool) → ℝ) (hdens0 : ∀ σ, 0 ≤ dens σ)
    (hdens : ∀ σ, famMean (wilsonP χ β) (seaFam β sp Dd σ) ≤ dens σ) (a₁ : Site3D M)
    (cl₁ : Step M)
    (hcl₁ : ∀ y : Step M, y.1 ∉ nonSea sp Dd → stepDst y = a₁ → followsW y cl₁ = 1)
    {arr₁ rcl₁ arr₂ rcl₂ : ι → Bool → ℝ} {rho : ι → Bool → ι → Bool → ℝ}
    (harr₁ : ∀ t d, stepDst ((sp t, d) : Step M) = a₁ → 1 ≤ arr₁ t d)
    (harr₁0 : ∀ t d, 0 ≤ arr₁ t d)
    (hrcl₁ : ∀ t d n, b / 2 * corrSer (b / 2) (nonSea sp Dd) cl₁ (sp t, d) n ≤ rcl₁ t d)
    (harr₂ : ∀ t d, stepDst ((sp t, d) : Step M) = (sp tg).1 → 1 ≤ arr₂ t d)
    (harr₂0 : ∀ t d, 0 ≤ arr₂ t d)
    (hrcl₂ : ∀ t d n,
      b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp tg, false) (sp t, d) n ≤ rcl₂ t d)
    (hrho : ∀ t' d' t d n,
      b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp t', d') (sp t, d) n +
        (followsW ((sp t, d) : Step M) (sp t', d') : ℝ) ≤ rho t' d' t d)
    (σ : ι → Bool) (hσS : ∀ l ∈ S₁, ∀ t, l = sp t → σ t = false) (P : Link3D M → ℝ[X])
    (p : List (Step M)) (hSh : Shape β b sp Dd σ P p) (hp : pinv p) {l : Link3D M}
    (hl : l ∈ nonSea sp Dd) (c : Site3D M) {r0cl : ℝ} {r0 : ι → Bool → ℝ}
    (h0cl : ∀ n, b / 2 * corrSer (b / 2) (nonSea sp Dd) cl₁ (l, stB c l) n ≤ r0cl)
    (h0 : ∀ t' d' n, b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp t', d') (l, stB c l) n +
        (followsW ((l, stB c l) : Step M) (sp t', d') : ℝ) ≤ r0 t' d') (n : ℕ) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth c l)).erase l,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum n P a₁ (oth c l) p k V) ≤
      seaMul b (nonSea sp Dd) p *
        startVal (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho σ r0cl r0 := by
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hx0 : (0 : ℝ) ≤ b / 2 := by positivity
  have hrcl₁0 : ∀ t d, 0 ≤ rcl₁ t d := fun t d ↦
    (mul_nonneg hx0 (corrSer_nonneg hx0 _ _ _ 0)).trans (hrcl₁ t d 0)
  have hrcl₂0 : ∀ t d, 0 ≤ rcl₂ t d := fun t d ↦
    (mul_nonneg hx0 (corrSer_nonneg hx0 _ _ _ 0)).trans (hrcl₂ t d 0)
  have hrho0 : ∀ t' d' t d, 0 ≤ rho t' d' t d := fun t' d' t d ↦
    (add_nonneg (mul_nonneg hx0 (corrSer_nonneg hx0 _ _ _ 0)) (Nat.cast_nonneg _)).trans
      (hrho t' d' t d 0)
  have hK2 : ∀ ρ, 0 ≤ Kc2 cei (nuC 1) dens ρ := fun ρ ↦ by
    unfold Kc2
    exact mul_nonneg (mul_nonneg hcei (nuC_nonneg 1)) (hdens0 ρ)
  have hK1 : ∀ ρ, 0 ≤ Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho ρ := fun ρ ↦ by
    unfold Kc1
    by_cases h : ρ tg = true
    · rw [ite_eq_left h]
      exact mul_nonneg (by norm_num)
        (startVal_nonneg hK2 harr₂0 hrcl₂0 hrho0 _ (hrcl₂0 tg false)
          (fun t d ↦ hrho0 t d tg false))
    · rw [ite_eq_right h]
      exact mul_nonneg hcei (hdens0 ρ)
  have hE1 : ∀ (ρ : ι → Bool) (t : ι) (d : Bool),
      0 ≤ Efun (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho (alive ρ) ρ t d :=
    fun ρ t d ↦ Efun_nonneg hK1 harr₁0 hrcl₁0 hrho0 _ ρ t d
  have hEt1 := hE_of_tables a₁ hb sp hsp Dd hK1
    (E' := fun ρ t d ↦
      Efun (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho (alive ρ) ρ t d) hE1
    cl₁ hcl₁ harr₁ harr₁0 hrcl₁ hrho
    (fun ρ t d ht ↦
      (Efun_alive_eq (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho ρ ht d).ge)
  -- the closing terms of the first strand
  have hclose : ∀ (τ : ι → Bool) (Q : Link3D M → ℝ[X]) (q : List (Step M)),
      Shape β b sp Dd τ Q ([] ++ q) → (pinv q ∧ ∀ l ∈ S₁, ∀ t, l = sp t → τ t = false) →
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ χ (walkVal q V) ^ 2 * linkPP Q V) ≤
          seaMul b (nonSea sp Dd) ([] ++ q) *
            Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho τ := by
    intro τ Q q hQ' hq
    obtain ⟨hq1, hq2⟩ := hq
    rw [List.nil_append] at hQ' ⊢
    have hsM := seaMul_nonneg hb.le (nonSea sp Dd) q
    by_cases hg : τ tg = true
    · have hK : Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho τ =
          1 / 2 * startVal (Kc2 cei (nuC 1) dens) arr₂ rcl₂ rho (Function.update τ tg false)
            (rcl₂ tg false) (fun t' d' ↦ rho t' d' tg false) := by
        unfold Kc1
        exact ite_eq_left hg
      rw [hK]
      exact closing_le_second_strand_start hM hloop hβ1 hβ2 hb hbH sp hsp Dd hdisj tg S₁ hS₁
        hcei dens hdens0 hdens harr₂ harr₂0 hrcl₂ hrho hQ' hg hq2 (hceil q hq1)
    · have hK : Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho τ = cei * dens τ := by
        unfold Kc1
        exact ite_eq_right hg
      rw [hK]
      have hQS : ∀ e ∈ S₁, ∃ k : ℝ, Q e = C k := by
        intro e he
        refine ⟨1, ?_⟩
        rw [C_1]
        rcases Finset.mem_union.mp (hS₁ e he) with h | h
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
          exact hQ'.2.1 t (hq2 _ he t rfl)
        · exact hQ'.2.2.1 e h
      have hc := ceilOn_congr (hceil q hq1) (Θ' := fun V ↦ 1 * χ (walkVal q V) ^ 2)
        (fun V ↦ one_mul _)
      have h1 := wmean_closing_le_ceil hβ hb.le hQ' (fun _ ↦ (1 : ℝ)) q hc le_rfl hcei hQS
      have h2 := mul_le_mul_of_nonneg_left (hdens τ) (mul_nonneg hcei hsM)
      linarith
  -- the walks of the first strand
  have hwalk := wmean_closSum_le_flagVal hw
    (continuous_const : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) hb.le hbH a₁ sp hsp
    Dd hdisj []
    (fun τ q ↦ pinv q ∧ ∀ l ∈ S₁, ∀ t, l = sp t → τ t = false)
    (fun τ q i d hq hi ↦
      ⟨hpinv q i d hq.1 fun h ↦ hi (hS₁ i h), hq.2⟩)
    (fun τ q t d hq ht ↦ by
      obtain ⟨hq1, hq2⟩ := hq
      refine ⟨hpinv q (sp t) d hq1 fun h ↦ ?_, fun l hl t' hlt' ↦ ?_⟩
      · have h' := hq2 (sp t) h t rfl
        rw [h'] at ht
        exact Bool.false_ne_true ht
      · by_cases htt : t' = t
        · rw [htt, Function.update_self]
        · rw [Function.update_of_ne htt]
          exact hq2 l hl t' hlt')
    (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) hK1 hclose
    (fun ρ e ↦ stepLook sp
      (fun t d ↦
        Efun (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho (alive ρ) ρ t d) e)
    (fun ρ e ↦ stepLook_nonneg sp (hE1 ρ) e) hEt1 σ n P (oth c l) p
  have hk : ∀ k ∈ (atS Finset.univ (oth c l)).erase l,
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum n P a₁ (oth c l) p k V) ≤
        seaMul b (nonSea sp Dd) p *
          flagVal a₁ b sp Dd (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho)
            (fun ρ e ↦ stepLook sp
              (fun t d ↦
                Efun (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho (alive ρ) ρ t d) e)
            σ n (k, stB (oth c l) k) := by
    intro k hk
    have h := hwalk k (by rw [List.nil_append]; exact hSh) ⟨hp, hσS⟩
      (Finset.mem_of_mem_erase hk)
    rw [List.nil_append] at h
    exact h
  have hsumk := Finset.sum_le_sum hk
  rw [← Finset.mul_sum] at hsumk
  have hS1 := half_sum_flagVal_le_table a₁ hb sp hsp Dd hK1
    (E' := fun ρ t d ↦
      Efun (Kc1 tg cei (nuC 1) dens arr₂ rcl₂ rho) arr₁ rcl₁ rho (alive ρ) ρ t d) hE1
    cl₁ hcl₁ σ hl c h0cl h0 n
  have hsM := seaMul_nonneg hb.le (nonSea sp Dd) p
  have h7 := mul_le_mul_of_nonneg_left hS1 hsM
  unfold startVal
  linarith

end TwoStrands

end

end Aperanton.TwoStrandsOfTheSpinOne4D
