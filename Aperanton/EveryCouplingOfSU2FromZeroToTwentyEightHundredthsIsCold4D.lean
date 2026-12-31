/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromOneTenthByTheDensitiesOfTheSpinsAtALinkOfTheTwoSeas4D
import Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D
import Aperanton.SecondRungOfSU2AtTheBarSevenFiftiethsWithThePairsOfSquaresWithACommonLinkPaid4D

/-!
# Every coupling of SU(2) from zero to twenty-eight hundredths is cold
(`Aperanton.EveryCouplingOfSU2FromZeroToTwentyEightHundredthsIsCold4D`)

For every `0 ≤ β ≤ 28 / 100` the swap defect of Wilson's weight of SU(2) in four dimensions has a
cold coupling at `β` (`su2_coldCoupling_interval`). The numbers are carried down from the first
rung, `β = 0.32956`, where the library holds the densities of the spins at a link of the slice of
side four.

WHAT IT BINDS. `linkPP`, the integral over the gauge members of the sites of the product over the
links of a polynomial at the character of each link; `halfLayer`, `hiLayer`, the parts of the layer
of the slice with the spins zero and one half and with a spin from one; `wP`, the weight cut at the
spin three; `Dens`, the density of a spin at a link of a sea; `centred_lt_of_trace_pairs_floor`, the
centred inequality of the slice from the trace of one step; the bar `719 / 10000` of the slice of
side four, which stands for the bar `7/50` of a box.

WHAT IT PROVES.
1. `exists_lone`: every set of one, two or three links of the slice of side four has a link with
   an end that no other link of the set has.
2. `PP_eq_zero_of_mean_zero`, `linkPP_setFam_eq_zero`: a polynomial of the character with the Haar
   mean zero, alone at a site, makes the integral over the gauge members zero; so a set of at most
   three links gives nothing.
3. `linkPP_sub_one_le_pow`, `linkPP_sub_one_le_pow_four`, `linkPP_wP_sub_one_le`: THE FOURTH
   POWER OF THE RATIO. For two couplings `0 ≤ β ≤ β'` with
   `spinLevel 1 β ≤ ρ * spinLevel 1 β'`, `ρ ≤ 1`, the integral of the weight cut at the spin
   three at `β`, less one, is at most `ρ ^ 4` times the same at `β'`, at every field of the slice
   of side four.
4. `linkPP_wP_le_halfLayer`: at the first rung the integral of the weight cut at the spin three is
   at most `1.1248` times the part of the spins zero and one half, at every field.
5. `su2_square_sq_mean_le_upto`, `momentCeiling_four_upto`, `halfLayer_mean_le_upto`: the second
   moment of a square is at most `1.0747` at every coupling `0 ≤ β ≤ 0.32957`, and the mean of the
   part of the spins zero and one half at a number `t ≤ 0.1619` is at most `1.32643`, for the law
   of the slice at every such coupling: the two numbers `t` and `β` stand apart.
6. `half_add_hi_le_cut_upto`: the spins above three at every coupling `0 ≤ β ≤ 0.32957`.
7. `half_add_hi_le_interval`, `trace_le_interval`: up to `28 / 100`, with `ρ = 0.8538`: the layer
   over the level of the vacuum is at most `1.0003 (1 + ρ ^ 4 (1.1248 halfLayer t - 1))` at every
   field, and its mean at most `1.2619`.
8. `su2_coldCoupling_interval`: the square of `0.2619` is under the bar, so the coupling is cold.

THE PROOF. The product over the links of `1 + B` is a sum over the sets of links. A step changes the
parity of a site and two links do not join the same two sites, so in a set of at most three links
some end is touched by one link alone, and the mean over the gauge member there is zero. A set of
`k` links has the factor `ρ ^ k`, since the ratio of the levels of two spins does not fall when the
coupling rises, and so every spin has at most the factor `ρ` of the spin one half.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. The level of the spin one half is at most
`0.138206` at `28/100` and at least `0.1618759` at `0.32956`: `ρ = 0.8538`, `ρ ^ 4 = 0.53141`. At
the first rung `1.0036 · 1.1207 = 1.12474`. The trace is `1.26182`, and `0.2619 ^ 2 = 0.06860`,
under `0.0719`.

THE CONTROLS. At `β = 0` the levels of the spins from one half vanish and the trace is one. At the
first rung itself the same count gives `0.4925`, over the square root `0.2681` of the bar: the
interval ends where the ratio of the levels is `0.8589`. A square is a set of four links that is not
zero, so no power above the fourth stands at every field.

THE FIELD IT WORKS TOWARDS. The cold schedule, the first premise of the end statement of SU(2): the
couplings at its start, and the end of every hierarchy of zooms, where a level is under a number.
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.ColdIntervalFromZero4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal dirVal level_two_four_le)
open Aperanton.WalksThatRepeatLinks4D (su2_integral_walk_sq_le_rep)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.ClosedTrailsOfFourSteps4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
open Aperanton.ExponentOfTheTraceWithFamilies4D
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (muC muC_nonneg card_link_four
  exponent_uniform_le exp_uniform_le)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D (integral_sP_translate)
open Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D
  (spinLevel_ratio_le)
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.BranchSumByAPotentialOfNumbers4D (linkPP_mono)
open Aperanton.NumbersOfThePhasesFromTables4D (linkPP_update_smul)
open Aperanton.PotentialsOfTheStatesOfTheMarkedLink4D (Dens)
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (parS_far no_double_link)
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.FirstRungFromTheSpinsAboveOne4D (cJ_two_le)
open Aperanton.SpinsAboveOneFromTheDensitiesOfTheTwoSeas4D (linkPP_update_sum sum_Icc_three_six
  sum_links_le coef_density_le)
open Aperanton.FirstRungFromTheDensitiesOfTheTwoSeas4D (densities_W densities_H dens_two_H)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCIZ (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. A set of one, two or three links has a site with one link of the set -/

section Lone

theorem parS_lt_two (x : Site3D M4) : parS x < 2 := Nat.mod_lt _ (by norm_num)

/-- **A site with one link.** Every set of one, two or three links of the slice of side four has a
link with an end that no other link of the set has: two links do not join the same two sites, and
no three links close, since a step changes the parity of a site. -/
theorem exists_lone {T : Finset (Link3D M4)} (h1 : T.Nonempty) (h3 : T.card ≤ 3) :
    ∃ g ∈ T, ∃ c : Site3D M4, (g.1 = c ∨ far g = c) ∧
      ∀ i ∈ T, (i.1 = c ∨ far i = c) → i = g := by
  by_contra hcon
  have key : ∀ g ∈ T, ∀ c : Site3D M4, (g.1 = c ∨ far g = c) →
      ∃ i ∈ T, (i.1 = c ∨ far i = c) ∧ i ≠ g := by
    intro g hg c hc
    by_contra hno
    refine hcon ⟨g, hg, c, hc, fun i hi hic ↦ ?_⟩
    by_contra hig
    exact hno ⟨i, hi, hic, hig⟩
  obtain ⟨g, hg⟩ := h1
  obtain ⟨i, hi, hia, hig⟩ := key g hg g.1 (Or.inl rfl)
  obtain ⟨j, hj, hjb, hjg⟩ := key g hg (far g) (Or.inr rfl)
  have hj' : ¬(j.1 = g.1 ∨ far j = g.1) := no_double_link hjg hjb
  have hi' : ¬(i.1 = far g ∨ far i = far g) := fun h ↦ no_double_link hig h hia
  have hij : i ≠ j := fun h ↦ hj' (h ▸ hia)
  have hall : ∀ x ∈ T, x = g ∨ x = i ∨ x = j := by
    intro x hx
    by_contra hno
    have n1 : x ≠ g := fun h ↦ hno (Or.inl h)
    have n2 : x ≠ i := fun h ↦ hno (Or.inr (Or.inl h))
    have n3 : x ≠ j := fun h ↦ hno (Or.inr (Or.inr h))
    have hsub : ({x, g, i, j} : Finset (Link3D M4)) ⊆ T := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h | h | h <;> rw [h] <;> assumption
    have a1 : i ∉ ({j} : Finset (Link3D M4)) := fun h ↦ hij (Finset.mem_singleton.mp h)
    have a2 : g ∉ ({i, j} : Finset (Link3D M4)) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hig h.symm
      · exact hjg (Finset.mem_singleton.mp h).symm
    have a3 : x ∉ ({g, i, j} : Finset (Link3D M4)) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact n1 h
      · rcases Finset.mem_insert.mp h with h | h
        · exact n2 h
        · exact n3 (Finset.mem_singleton.mp h)
    have c0 : ({j} : Finset (Link3D M4)).card = 1 := Finset.card_singleton j
    have c1 := Finset.card_insert_of_notMem a1
    have c2 := Finset.card_insert_of_notMem a2
    have c3 := Finset.card_insert_of_notMem a3
    have h4 := Finset.card_le_card hsub
    omega
  have := parS_far g
  have := parS_far i
  have := parS_far j
  have := parS_lt_two g.1
  have := parS_lt_two i.1
  have := parS_lt_two j.1
  rcases hia with ha | ha
  · have ea := congrArg parS ha
    obtain ⟨x, hx, hxc, hxi⟩ := key i hi (far i) (Or.inr rfl)
    rcases hall x hx with e | e | e
    · rw [e] at hxc
      rcases hxc with h | h
      · have e1 := congrArg parS h
        omega
      · exact hi' (Or.inr h.symm)
    · exact hxi e
    · rw [e] at hxc
      rcases hxc with h | h <;> rcases hjb with hb | hb
      · exact hi' (Or.inr (h.symm.trans hb))
      · have e1 := congrArg parS h
        have e2 := congrArg parS hb
        omega
      · have e1 := congrArg parS h
        have e2 := congrArg parS hb
        omega
      · exact hi' (Or.inr (h.symm.trans hb))
  · have ea := congrArg parS ha
    obtain ⟨x, hx, hxc, hxi⟩ := key i hi i.1 (Or.inl rfl)
    rcases hall x hx with e | e | e
    · rw [e] at hxc
      rcases hxc with h | h
      · have e1 := congrArg parS h
        omega
      · exact hi' (Or.inl h.symm)
    · exact hxi e
    · rw [e] at hxc
      rcases hxc with h | h <;> rcases hjb with hb | hb
      · exact hi' (Or.inl (h.symm.trans hb))
      · have e1 := congrArg parS h
        have e2 := congrArg parS hb
        omega
      · have e1 := congrArg parS h
        have e2 := congrArg parS hb
        omega
      · exact hi' (Or.inl (h.symm.trans hb))

end Lone

/-! ## Section 2. A polynomial of mean zero alone at a site -/

section Alone

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **A polynomial of mean zero, alone at a site.** When one index at the site `c` holds a
polynomial whose Haar mean is zero at every translate, and the other indices at `c` hold
constants, the integral over the gauge members of the product is zero. -/
theorem PP_eq_zero_of_mean_zero {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {c : Site3D M} {g : ι} (hg : g ∈ atF src dst B c)
    (hPg : ∀ Z : SU2Group, ∫ x, (P g).eval (χ (x * Z)) ∂μH = 0)
    (hc : ∀ i ∈ (atF src dst B c).erase g, ∃ k : ℝ, P i = C k) :
    PP P src dst W B = 0 := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦ polyF P src dst W B τ :=
    continuous_polyF P src dst W B
  have h0 : PP P src dst W B =
      ∫ τ, ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH ∂(siteHaar3D SU2Group M) :=
    integral_site c c0
  have hin : ∀ τ : Site3D M → SU2Group,
      ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH = 0 := by
    intro τ
    obtain ⟨Z, hZ⟩ : ∃ Z : ι → SU2Group, ∀ x : SU2Group,
        polyF P src dst W B (Function.update τ c x) =
          polyProd (atF src dst B c) Z P x *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i)) :=
      ⟨_, fun x ↦ polyF_update P src dst W hne c τ x⟩
    have e1 : ∀ x : SU2Group, polyProd (atF src dst B c) Z P x =
        (P g).eval (χ (x * Z g)) * ∏ i ∈ (atF src dst B c).erase g, (P i).eval 0 := by
      intro x
      have h := polyProd_update_mem hg Z P (P g) x
      rw [Function.update_eq_self] at h
      have ec : polyProd ((atF src dst B c).erase g) Z P x =
          ∏ i ∈ (atF src dst B c).erase g, (P i).eval 0 := by
        unfold polyProd
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨k, hk⟩ := hc i hi
        rw [hk, eval_C, eval_C]
      rw [h, ec]
    have e2 : (fun x : SU2Group ↦ polyF P src dst W B (Function.update τ c x)) =
        fun x ↦ (P g).eval (χ (x * Z g)) *
          ((∏ i ∈ (atF src dst B c).erase g, (P i).eval 0) *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i))) := by
      funext x
      rw [hZ x, e1 x, mul_assoc]
    rw [e2, integral_mul_const, hPg (Z g), zero_mul]
  have e3 : (fun τ : Site3D M → SU2Group ↦
      ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH) = fun _ ↦ (0 : ℝ) := funext hin
  rw [h0, e3, integral_zero]

/-- A factor `ρ` at every link of a set comes out as `ρ` to the number of its links. -/
theorem linkPP_setFam_smul (A B : ℝ[X]) (ρ : ℝ) (T : Finset (Link3D M))
    (V : Link3D M → SU2Group) :
    linkPP (setFam A (C ρ * B) T) V = ρ ^ T.card * linkPP (setFam A B T) V := by
  unfold linkPP PP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (setFam A (C ρ * B) T) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
    ρ ^ T.card * polyF (setFam A B T) (fun e : Link3D M ↦ e.1) far V Finset.univ τ
  have e : ∏ e ∈ T, (C ρ * B).eval (bondF τ e.1 (far e) (V e)) =
      ρ ^ T.card * ∏ e ∈ T, B.eval (bondF τ e.1 (far e) (V e)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ by rw [eval_mul, eval_C]
  rw [polyF_setFam, polyF_setFam, e, mul_assoc]

/-- **A set with a link alone at a site gives nothing.** With a polynomial of mean zero on the links
of a set and `1` on the others the integral is zero, when a link of the set has an end that no
other link of the set has. -/
theorem linkPP_setFam_eq_zero_of_lone (hloop : ∀ i : Link3D M, i.1 ≠ far i) {B : ℝ[X]}
    (hB : ∀ Z : SU2Group, ∫ x, B.eval (χ (x * Z)) ∂μH = 0) {T : Finset (Link3D M)}
    {g : Link3D M} (hgT : g ∈ T) {c : Site3D M} (hgc : g.1 = c ∨ far g = c)
    (hal : ∀ i ∈ T, (i.1 = c ∨ far i = c) → i = g) (V : Link3D M → SU2Group) :
    linkPP (setFam 1 B T) V = 0 := by
  have hg : g ∈ atF (fun e : Link3D M ↦ e.1) far Finset.univ c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgc⟩
  have eg : setFam 1 B T g = B := by
    change (if g ∈ T then B else 1) = B
    exact ite_eq_left hgT
  have hPg : ∀ Z : SU2Group, ∫ x, (setFam 1 B T g).eval (χ (x * Z)) ∂μH = 0 := by
    intro Z
    rw [eg]
    exact hB Z
  have hc : ∀ i ∈ (atF (fun e : Link3D M ↦ e.1) far Finset.univ c).erase g,
      ∃ k : ℝ, setFam 1 B T i = C k := by
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    have hic := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    have hiT : i ∉ T := fun h ↦ hne (hal i h hic)
    refine ⟨1, ?_⟩
    change (if i ∈ T then B else 1) = C 1
    rw [ite_eq_right hiT, C_1]
  change PP (setFam 1 B T) (fun e : Link3D M ↦ e.1) far V Finset.univ = 0
  exact PP_eq_zero_of_mean_zero (setFam 1 B T) (fun e : Link3D M ↦ e.1) far V
    (fun i _ ↦ hloop i) hg hPg hc

/-- The family with `1` at every link has the integral `1`. -/
theorem linkPP_one (V : Link3D M → SU2Group) :
    linkPP (fun _ : Link3D M ↦ (1 : ℝ[X])) V = 1 := by
  unfold linkPP PP polyF
  simp only [eval_one, Finset.prod_const_one]
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- **The power of the ratio, from the sets that give nothing.** Two weights `1 + B`, `1 + B'` whose
parts are sums of the characters of the spins with coefficients that are not negative, every
coefficient of `B` at most `ρ ≤ 1` times the one of `B'`: when the sets of at most `k` links give
nothing for `B'`, the integral of the family of `1 + B` less one is at most `ρ ^ (k + 1)` times the
integral of the family of `1 + B'` less one. -/
theorem linkPP_sub_one_le_pow {B B' : ℝ[X]} {ρ : ℝ} (hB : SNN B) (hB' : SNN B')
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : SNN (C ρ * B' - B)) {k : ℕ} (V : Link3D M → SU2Group)
    (hz : ∀ T : Finset (Link3D M), T.Nonempty → T.card ≤ k → linkPP (setFam 1 B' T) V = 0) :
    linkPP (fun _ : Link3D M ↦ 1 + B) V - 1 ≤
      ρ ^ (k + 1) * (linkPP (fun _ : Link3D M ↦ 1 + B') V - 1) := by
  have hs : ∀ D : ℝ[X], linkPP (fun _ : Link3D M ↦ 1 + D) V - 1 =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅,
        linkPP (setFam 1 D T) V := fun D ↦ by
    have h2 := linkPP_const_add_sub (1 : ℝ[X]) D V
    rw [linkPP_one] at h2
    exact h2
  rw [hs, hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
  have hm : linkPP (setFam 1 B T) V ≤ ρ ^ T.card * linkPP (setFam 1 B' T) V := by
    rw [← linkPP_setFam_smul]
    refine linkPP_mono (snn_setFam SNN.one_mem hB T)
      (snn_setFam SNN.one_mem (hB'.smul hρ0) T) (fun e ↦ ?_) V
    change SNN ((if e ∈ T then C ρ * B' else 1) - (if e ∈ T then B else 1))
    by_cases he : e ∈ T
    · rw [ite_eq_left he, ite_eq_left he]
      exact h
    · rw [ite_eq_right he, ite_eq_right he, sub_self]
      exact SNN.zero
  have h0 : 0 ≤ linkPP (setFam 1 B' T) V :=
    linkPP_nonneg _ (snn_setFam SNN.one_mem hB' T) V
  by_cases h3 : T.card ≤ k
  · have hz0 := hz T hne h3
    rw [hz0, mul_zero] at hm
    rw [hz0, mul_zero]
    exact hm
  · exact hm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) h0)

end Alone

/-! ## Section 3. The fourth power of the ratio of two weights -/

section Fourth

/-- **A set of at most three links gives nothing.** With a polynomial of mean zero on the links of
a set of one, two or three links and `1` on the others the integral is zero, at every field. -/
theorem linkPP_setFam_eq_zero {B : ℝ[X]}
    (hB : ∀ Z : SU2Group, ∫ x, B.eval (χ (x * Z)) ∂μH = 0) {T : Finset (Link3D M4)}
    (h1 : T.Nonempty) (h3 : T.card ≤ 3) (V : Link3D M4 → SU2Group) :
    linkPP (setFam 1 B T) V = 0 := by
  obtain ⟨g, hgT, c, hgc, hal⟩ := exists_lone h1 h3
  exact linkPP_setFam_eq_zero_of_lone
    (fun i h ↦ far_ne_of_two_le (fun _ ↦ by norm_num) i h.symm) hB hgT hgc hal V

/-- **THE FOURTH POWER OF THE RATIO.** Two weights `1 + B`, `1 + B'` whose parts `B`, `B'` are sums
of the characters of the spins with coefficients that are not negative, `B'` with no spin zero, and
every coefficient of `B` at most `ρ ≤ 1` times the one of `B'`: at every field the integral of the
family of `1 + B` less one is at most `ρ ^ 4` times the integral of the family of `1 + B'` less
one. -/
theorem linkPP_sub_one_le_pow_four {B B' : ℝ[X]} {ρ : ℝ} (hB : SNN B) (hB' : SNN B')
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : ∀ Z : SU2Group, ∫ x, B'.eval (χ (x * Z)) ∂μH = 0)
    (h : SNN (C ρ * B' - B)) (V : Link3D M4 → SU2Group) :
    linkPP (fun _ : Link3D M4 ↦ 1 + B) V - 1 ≤
      ρ ^ 4 * (linkPP (fun _ : Link3D M4 ↦ 1 + B') V - 1) := by
  exact linkPP_sub_one_le_pow hB hB' hρ0 hρ1 h V
    fun _ hne h3 ↦ linkPP_setFam_eq_zero hz hne h3 V

end Fourth

/-! ## Section 4. The weight cut at the spin three at two couplings -/

section Weight

/-- The polynomial of the spins one half to three with their coefficients in the weight. -/
def uP (β : ℝ) : ℝ[X] := ∑ m ∈ Finset.Icc (1 : ℕ) 6, C (cJ β m) * sP m

/-- The weight cut at the spin three is one plus the spins from one half. -/
theorem wP_eq_one_add (β : ℝ) : wP β = 1 + uP β := by
  unfold wP hP uP rP
  have h : Finset.Icc (1 : ℕ) 6 = insert 1 (Finset.Icc (2 : ℕ) 6) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) 6 := by
    intro h1
    have := (Finset.mem_Icc.mp h1).1
    omega
  rw [h, Finset.sum_insert h2, cJ_one, sP_one, add_assoc]

theorem snn_uP {β : ℝ} (hβ : 0 ≤ β) : SNN (uP β) :=
  snn_sum _ _ fun m _ ↦ SNN.single (cJ_nonneg m hβ) m

/-- The spins from one half have the Haar mean zero. -/
theorem mean_uP (β : ℝ) (Z : SU2Group) : ∫ x, (uP β).eval (χ (x * Z)) ∂μH = 0 := by
  have hc : ∀ m : ℕ, Integrable
      (fun x : SU2Group ↦ (C (cJ β m) * sP m).eval (χ (x * Z))) μH := fun m ↦
    ((Polynomial.continuous _).comp ((continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold uP
  simp only [eval_finsetSum]
  rw [integral_finsetSum _ fun m _ ↦ hc m]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have h := (Finset.mem_Icc.mp hm).1; omega⟩
  simp only [eval_mul, eval_C]
  rw [integral_const_mul, integral_sP_translate, mul_zero]

/-- The order of the cone between two couplings, from the coefficients. -/
theorem snn_scaled_sub {β β' ρ : ℝ}
    (h : ∀ m ∈ Finset.Icc (1 : ℕ) 6, cJ β m ≤ ρ * cJ β' m) :
    SNN (C ρ * uP β' - uP β) := by
  have e : C ρ * uP β' - uP β =
      ∑ m ∈ Finset.Icc (1 : ℕ) 6, C (ρ * cJ β' m - cJ β m) * sP m := by
    unfold uP
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [C_sub, C_mul]
    ring
  rw [e]
  exact snn_sum _ _ fun m hm ↦ SNN.single (by linarith [h m hm]) m

/-- **THE LAYER AT A LOWER COUPLING, AT EVERY FIELD.** For `0 ≤ β ≤ β'` and a number `ρ ≤ 1` with
`spinLevel 1 β ≤ ρ * spinLevel 1 β'`: the integral of the weight cut at the spin three at `β`, less
one, is at most `ρ ^ 4` times the same at `β'`. The ratio of every other spin is at most the ratio
of the spin one half. -/
theorem linkPP_wP_sub_one_le {β β' ρ : ℝ} (h0 : 0 ≤ β) (hle : β ≤ β') (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hpos : 0 < spinLevel 1 β') (hρ : spinLevel 1 β ≤ ρ * spinLevel 1 β')
    (V : Link3D M4 → SU2Group) :
    linkPP (fun _ : Link3D M4 ↦ wP β) V - 1 ≤
      ρ ^ 4 * (linkPP (fun _ : Link3D M4 ↦ wP β') V - 1) := by
  have h0' : 0 ≤ β' := h0.trans hle
  have hc : ∀ m ∈ Finset.Icc (1 : ℕ) 6, cJ β m ≤ ρ * cJ β' m := by
    intro m hm
    have h1 := spinLevel_ratio_le (Finset.mem_Icc.mp hm).1 h0 hle
    have h2 : spinLevel 1 β * spinLevel m β' ≤ ρ * spinLevel 1 β' * spinLevel m β' :=
      mul_le_mul_of_nonneg_right hρ (spinLevel_nonneg m h0')
    have h3 : spinLevel m β * spinLevel 1 β' ≤ ρ * spinLevel m β' * spinLevel 1 β' := by
      linarith
    have h4 : spinLevel m β ≤ ρ * spinLevel m β' := le_of_mul_le_mul_right h3 hpos
    rw [cJ_eq, cJ_eq]
    have h5 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    linarith [mul_le_mul_of_nonneg_left h4 h5]
  rw [wP_eq_one_add β, wP_eq_one_add β']
  exact linkPP_sub_one_le_pow_four (snn_uP h0) (snn_uP h0') hρ0 hρ1 (mean_uP β')
    (snn_scaled_sub hc) V

end Weight

/-! ## Section 5. The cut weight against the spins zero and one half, at the first rung -/

section Window

/-- **The spins from three halves at a link of a sea, at every field**, from the four densities. -/
theorem linkPP_r3P_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {Q : ℝ[X]} (hQ : SNN Q) {D₃ D₄ D₅ D₆ : ℝ} (hD3 : 0 ≤ D₃) (hD4 : 0 ≤ D₄) (hD5 : 0 ≤ D₅)
    (hD6 : 0 ≤ D₆) (e : Link3D M4) (h3 : Dens Q e (sP 3) D₃) (h4 : Dens Q e (sP 4) D₄)
    (h5 : Dens Q e (sP 5) D₅) (h6 : Dens Q e (sP 6) D₆) (V : Link3D M4 → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (r3P β)) V ≤
      (57781 / 10 ^ 7 * D₃ + 47441 / 10 ^ 8 * D₄ + 31186 / 10 ^ 9 * D₅ +
        17097 / 10 ^ 10 * D₆) * linkPP (fun _ : Link3D M4 ↦ Q) V := by
  have hβ : 0 ≤ β := by linarith
  have hZ : 0 ≤ linkPP (fun _ : Link3D M4 ↦ Q) V := linkPP_nonneg _ (fun _ ↦ hQ) V
  have e1 : linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (r3P β)) V =
      ∑ m ∈ Finset.Icc (3 : ℕ) 6,
        cJ β m * linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V := by
    unfold r3P
    rw [linkPP_update_sum]
    exact Finset.sum_congr rfl fun m _ ↦ linkPP_update_smul _ e (cJ β m) (sP m) V
  rw [e1, sum_Icc_three_six]
  have a3 := coef_density_le (cJ_nonneg 3 hβ) (cJ_three_window_le hβ1 hβ2) hD3 hZ (h3 V)
  have a4 := coef_density_le (cJ_nonneg 4 hβ) (cJ_four_window_le hβ1 hβ2) hD4 hZ (h4 V)
  have a5 := coef_density_le (cJ_nonneg 5 hβ) (cJ_five_window_le hβ1 hβ2) hD5 hZ (h5 V)
  have a6 := coef_density_le (cJ_nonneg 6 hβ) (cJ_six_window_le hβ1 hβ2) hD6 hZ (h6 V)
  linarith

/-- The weight cut at the spin three against the weight cut at the spin one, at every field. -/
theorem linkPP_wP_le_h2P {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (V : Link3D M4 → SU2Group) :
    linkPP (fun _ : Link3D M4 ↦ wP β) V ≤
      10036 / 10000 * linkPP (fun _ : Link3D M4 ↦ h2P β) V := by
  have hβ : 0 ≤ β := by linarith
  have hw0 : 0 ≤ linkPP (fun _ : Link3D M4 ↦ wP β) V :=
    linkPP_nonneg _ (fun _ ↦ snn_wP hβ) V
  have hh0 : 0 ≤ linkPP (fun _ : Link3D M4 ↦ h2P β) V :=
    linkPP_nonneg _ (fun _ ↦ snn_h2P hβ) V
  have h := two_mul_linkPP_sub_le (snn_h2P hβ) (snn_r3P hβ) V
  rw [← wP_eq] at h
  have s1 : ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V ≤
      192 * (21629 / 10 ^ 9 * linkPP (fun _ : Link3D M4 ↦ wP β) V) := by
    refine sum_links_le fun e ↦ ?_
    obtain ⟨d3, d4, d5, d6⟩ := densities_W hβ1 hβ2 e
    exact (linkPP_r3P_le hβ1 hβ2 (snn_wP hβ) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) e d3 d4 d5 d6 V).trans (mul_le_mul_of_nonneg_right (by norm_num) hw0)
  have s2 : ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V ≤
      192 * (15725 / 10 ^ 9 * linkPP (fun _ : Link3D M4 ↦ h2P β) V) := by
    refine sum_links_le fun e ↦ ?_
    obtain ⟨d3, d4, d5, d6⟩ := densities_H hβ1 hβ2 e
    exact (linkPP_r3P_le hβ1 hβ2 (snn_h2P hβ) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) e d3 d4 d5 d6 V).trans (mul_le_mul_of_nonneg_right (by norm_num) hh0)
  linarith

/-- The weight cut at the spin one against the spins zero and one half, at every field. -/
theorem linkPP_h2P_le_hP {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (V : Link3D M4 → SU2Group) :
    linkPP (fun _ : Link3D M4 ↦ h2P β) V ≤
      11207 / 10000 * linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V := by
  have hβ : 0 ≤ β := by linarith
  have hh0 : 0 ≤ linkPP (fun _ : Link3D M4 ↦ h2P β) V :=
    linkPP_nonneg _ (fun _ ↦ snn_h2P hβ) V
  have h : linkPP (fun _ : Link3D M4 ↦ h2P β) V -
      linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V ≤
      ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V :=
    linkPP_sub_le_sum (snn_hP (spinLevel_nonneg 1 hβ)) (snn_s2P hβ) V
  have s : ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V ≤
      192 * (56082 / 10 ^ 8 * linkPP (fun _ : Link3D M4 ↦ h2P β) V) := by
    refine sum_links_le fun e ↦ ?_
    have e1 : linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V =
        cJ β 2 * linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 2)) V :=
      linkPP_update_smul _ e (cJ β 2) (sP 2) V
    rw [e1]
    exact (coef_density_le (cJ_nonneg 2 hβ) (cJ_two_le hβ1 hβ2) (by norm_num) hh0
      (dens_two_H hβ1 hβ2 e V)).trans (mul_le_mul_of_nonneg_right (by norm_num) hh0)
  linarith

/-- **THE CUT WEIGHT AT THE FIRST RUNG, AT EVERY FIELD.** At a coupling of the window of the first
rung, on the slice of side four: the integral of the weight cut at the spin three is at most
`1.1248` times the part of the spins zero and one half, at every field. -/
theorem linkPP_wP_le_halfLayer {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (V : Link3D M4 → SU2Group) :
    linkPP (fun _ : Link3D M4 ↦ wP β) V ≤ 11248 / 10000 * halfLayer (spinLevel 1 β) V := by
  have hβ : 0 ≤ β := by linarith
  have h0 : 0 ≤ linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V :=
    linkPP_nonneg _ (fun _ ↦ snn_hP (spinLevel_nonneg 1 hβ)) V
  have h1 := linkPP_wP_le_h2P hβ1 hβ2 V
  have h2 := linkPP_h2P_le_hP hβ1 hβ2 V
  rw [halfLayer_eq_linkPP]
  linarith

end Window

/-! ## Section 6. The second moment of a square at every coupling up to the first rung -/

section Square

/-- The difference of the coefficients of `χ² exp (β χ)` and of `1.0747 exp (β χ)` at the spins
zero, one half and one grows with the coupling. -/
theorem shift_diff_mono {m : ℕ} (hm : m < 3) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    shiftPoly 8 2 m a - 10747 / 10000 * shiftPoly 8 0 m a ≤
      shiftPoly 8 2 m b - 10747 / 10000 * shiftPoly 8 0 m b := by
  unfold shiftPoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn8 := Finset.mem_range.mp hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, pow_zero, pow_zero]
  · have hb : 10747 / 10000 * (ballot (n + 0) m : ℝ) ≤ (ballot (n + 2) m : ℝ) := by
      interval_cases n <;> interval_cases m <;> norm_num [ballot_tab]
    have hp : a ^ n / (n.factorial : ℝ) ≤ b ^ n / (n.factorial : ℝ) :=
      div_factorial_le (pow_le_pow_left₀ ha hab n) n
    have e : ∀ x : ℝ, x ^ n / (n.factorial : ℝ) * (ballot (n + 2) m : ℝ) -
        10747 / 10000 * (x ^ n / (n.factorial : ℝ) * (ballot (n + 0) m : ℝ)) =
        x ^ n / (n.factorial : ℝ) *
          ((ballot (n + 2) m : ℝ) - 10747 / 10000 * (ballot (n + 0) m : ℝ)) := fun x ↦ by ring
    rw [e a, e b]
    exact mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hb)

set_option maxHeartbeats 1600000 in
-- two linear inequalities, each over some forty hypotheses
/-- **The ratio of the second moment, at every coupling up to the first rung.** With `t 0 = 1`, the
sizes of `t 1`, …, `t 9` under the fourth powers of the levels and the remainders under the Taylor
remainder: the denominator is positive and the ratio of the second moment is at most `1.0747`. -/
theorem square_core_upto {β : ℝ} (h0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℕ → ℝ}
    (ht0 : t 0 = 1)
    (ht1 : |t 1| ≤ 680205239 / 10000000000) (ht2 : |t 2| ≤ 223041029 / 250000000000)
    (ht3 : |t 3| ≤ 1 / 40000) (ht4 : |t 4| ≤ 1 / 20000000) (ht5 : |t 5| ≤ 19683 / 50000000)
    (ht6 : |t 6| ≤ 45927 / 100000000) (ht7 : |t 7| ≤ 6561 / 12500000)
    (ht8 : |t 8| ≤ 59049 / 100000000) (ht9 : |t 9| ≤ 6561 / 10000000)
    {e0 e2 : ℝ} (he0 : |e0| ≤ 8837 / 5000000000) (he2 : |e2| ≤ 4 * (8837 / 5000000000)) :
    0 < ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      10747 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  obtain ⟨-, u01, u02, u03, u04, u05, u06, u07, u08, u09, -, -, -, -, -, -, -,
    -, -, -, -, -, -, u23, u24, u25, u26, u27, u28, u29⟩ := shiftPoly_upper h0 hβ2
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  have l00 : 1 ≤ shiftPoly 8 0 0 β := by
    refine le_trans ?_ (shiftPoly_mono 8 0 0 le_rfl h0)
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  obtain ⟨he0a, -⟩ := abs_le.mp he0
  obtain ⟨-, he2b⟩ := abs_le.mp he2
  have q01 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 1) u01 ht1)
  have q02 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 2) u02 ht2)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 9) u09 ht9)
  have q23 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 3) u23 ht3)
  have q24 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 4) u24 ht4)
  have q25 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 5) u25 ht5)
  have q26 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 6) u26 ht6)
  have q27 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 7) u27 ht7)
  have q28 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 8) u28 ht8)
  have q29 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 9) u29 ht9)
  -- the three differences between their values at zero and at the first rung
  have d0 : shiftPoly 8 2 0 β - 10747 / 10000 * shiftPoly 8 0 0 β ≤ -(23031 / 1000000) := by
    refine (shift_diff_mono (by norm_num) h0 hβ2).trans ?_
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have d1 : shiftPoly 8 2 1 β - 10747 / 10000 * shiftPoly 8 0 1 β ≤ 32225 / 100000 := by
    refine (shift_diff_mono (by norm_num) h0 hβ2).trans ?_
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have d1' : 0 ≤ shiftPoly 8 2 1 β - 10747 / 10000 * shiftPoly 8 0 1 β := by
    refine le_trans ?_ (shift_diff_mono (by norm_num) le_rfl h0)
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have d2 : shiftPoly 8 2 2 β - 10747 / 10000 * shiftPoly 8 0 2 β ≤ 11075 / 10000 := by
    refine (shift_diff_mono (by norm_num) h0 hβ2).trans ?_
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have d2' : 0 ≤ shiftPoly 8 2 2 β - 10747 / 10000 * shiftPoly 8 0 2 β := by
    refine le_trans ?_ (shift_diff_mono (by norm_num) le_rfl h0)
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have a1 : (shiftPoly 8 2 1 β - 10747 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      32225 / 100000 * (680205239 / 10000000000) :=
    mul_le_mul_of_abs_le (abs_le.mpr ⟨by linarith only [d1'], d1⟩) ht1
  have a2 : (shiftPoly 8 2 2 β - 10747 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      11075 / 10000 * (223041029 / 250000000000) :=
    mul_le_mul_of_abs_le (abs_le.mpr ⟨by linarith only [d2'], d2⟩) ht2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  refine ⟨?_, ?_⟩
  · linarith only [
      l00, he0a, q01.1, q02.1, q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]
  · linarith only [
      d0, a1, a2, he2b, he0a, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2,
      q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean of the square of the character of a square, the links off it given.** For SU(2) at
Wilson's weight at every coupling `0 ≤ β ≤ 0.32957`, on a slice of even sides at least three: at
most `1.0747` at every field. -/
theorem su2_square_sq_mean_le_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group) :
    condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤ 10747 / 10000 := by
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  obtain ⟨t, κ, Z, hZ, ht0, hκ, htb, hrep⟩ := su2_sqE_pow_exp hM hM3 hβ p V (K := 8) hK
  obtain ⟨e0, he0, h0⟩ := hrep 0
  obtain ⟨e2, he2, h2⟩ := hrep 2
  have h0' := h0 10 (by norm_num)
  have h2' := h2 10 (by norm_num)
  have hκ' : ∀ i, 0 ≤ κ i ∧ κ i ≤ 98871 / 100000 := fun i ↦
    ⟨(hκ i).1, by linarith [(hκ i).2]⟩
  have hprod : ∀ (m : ℕ) (ρ : ℝ), (∀ i, |spinLevel m (κ i)| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 4 := by
    intro m ρ h
    refine (htb m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∏ i : Fin 4, |spinLevel m (κ i)| ≤ ∏ _i : Fin 4, ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ h i)
      _ = ρ ^ 4 := by simp
  have ht1 : |t 1| ≤ 680205239 / 10000000000 :=
    (hprod 1 (42944 / 100000) fun i ↦ by
      rw [abs_of_nonneg (spinLevel_one_nonneg (hκ' i).1)]
      exact level_one_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht2 : |t 2| ≤ 223041029 / 250000000000 :=
    (hprod 2 (13132 / 100000) fun i ↦ level_two_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht3 : |t 3| ≤ 1 / 40000 :=
    (hprod 3 (1 / 20) fun i ↦ level_three_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht4 : |t 4| ≤ 1 / 20000000 :=
    (hprod 4 (1 / 100) fun i ↦ level_four_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht5 : |t 5| ≤ 19683 / 50000000 :=
    (hprod 5 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht6 : |t 6| ≤ 45927 / 100000000 :=
    (hprod 6 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht7 : |t 7| ≤ 6561 / 12500000 :=
    (hprod 7 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht8 : |t 8| ≤ 59049 / 100000000 :=
    (hprod 8 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht9 : |t 9| ≤ 6561 / 10000000 :=
    (hprod 9 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 8837 / 5000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (32957 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (32957 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 8837 / 5000000000 := by norm_num [Nat.factorial]
  have he0' : |e0| ≤ 8837 / 5000000000 := by
    refine he0.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he2' : |e2| ≤ 4 * (8837 / 5000000000) := by
    refine he2.trans ?_
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    linarith
  obtain ⟨c0, c4⟩ :=
    square_core_upto hβ hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he2'
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hm2 : condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V =
      sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ 2 * Real.exp (β * χ g)) V /
        sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_sq_eq SU2Group hM3 hpos p (fun g ↦ χ g ^ 2) V
    have eb : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
        fun g ↦ wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_zero, one_mul]
    rw [eb]
    exact h
  rw [hm2, h0', h2', mul_div_mul_left _ _ hZ.ne']
  exact (div_le_iff₀ c0).mpr c4

/-- **The second moment of a square against a function free of its links, at every coupling up to
the first rung.** -/
theorem su2_integral_square_sq_le_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      10747 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V :=
    spatW_nonneg SU2Group fun q g ↦ (hpos q g).le
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy3D SU2Group p)).pow 2
  have hC := continuous_condList SU2Group hw hpos (sqLinks p) hX
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V * Φ V *
          spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    ((hC.mul hΦc).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦
      10747 / 10000 * (Φ V * spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hΦc.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_condList SU2Group hw hpos (sqLinks p) hX hΦc hΦ, ← integral_const_mul]
  refine integral_mono i1 i2 fun V ↦ ?_
  change condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V * Φ V * spatW SU2Group (wilsonP χ β) V ≤
    10747 / 10000 * (Φ V * spatW SU2Group (wilsonP χ β) V)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (su2_square_sq_mean_le_upto hM hM3 hβ hβ2 p V)
    (mul_nonneg (hΦ0 V) (hW0 V))

end Square

/-! ## Section 7. The mean of the part of the spins zero and one half, the two numbers apart -/

section Half

theorem even_side_four : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ dvd_mul_right 2 2

/-- **The second moment of a closed trail of four steps, at every coupling up to the first rung**: a
square or a line of the slice of side four. -/
theorem momentCeiling_four_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {p : List (Step M4)} (hp : IsClosedTrail p) (hlen : p.length = 4) :
    MomentCeiling (wilsonP χ β) p (10747 / 10000) := by
  obtain ⟨⟨_, hch⟩, hnd, -⟩ := hp
  intro Ψ hΨc hΨ0 hΨ
  obtain ⟨d, hd, hgd⟩ := mem_orbit_four hlen (closedNB_of_chained hch hnd)
  have hg := good_of_mem (mem_descs_of_mem_descs4 hd)
  have hchar : ∀ V : Link3D M4 → SU2Group, χ (walkVal p V) = χ (walkVal (walkD d) V) :=
    fun V ↦ charPlaq_walkVal_of_mem_orbit su2FundRep hgd V
  have hlinks : ∀ e, e ∈ (walkD d).map Prod.fst → e ∈ p.map Prod.fst := by
    intro e he
    have h1 : e ∈ linkSet (walkD d) := List.mem_toFinset.mpr he
    rw [← linkSet_of_mem_orbit hgd] at h1
    exact List.mem_toFinset.mp h1
  simp only [hchar]
  rcases List.mem_append.mp hd with hP | hL
  · have hmem : ∀ e ∈ sqLinks (plaqD d), e ∈ (walkD d).map Prod.fst := by
      intro e he
      obtain ⟨i, rfl⟩ := mem_sqLinks.mp he
      rw [links_walkD_of_mem_descsP hP]
      exact plaqLinks3D_mem_sqLinks _ i
    simp only [walkVal_walkD_of_mem_descsP hP]
    exact su2_integral_square_sq_le_upto even_side_four (fun _ ↦ by norm_num) hβ hβ2 (plaqD d)
      hΨc (fun e he V x ↦ hΨ e (hlinks e (hmem e he)) V x) hΨ0
  · have hw := su2_integral_walk_sq_le_rep even_side_four hβ (mutuallyFree_freeD hg)
      ((nodup_links_walkD hg).filter _) (fun e he ↦ freeD_subset he) hΨc
      (fun e he V x ↦ hΨ e (hlinks e (freeD_subset he)) V x) hΨ0
      (u := 2035 / 10000) fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)
    have hk : (freeD d).card = 4 := by
      have h := List.all_eq_true.mp descsL_shape d hL
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [card_freeD hg]
      exact h.2
    rw [hk] at hw
    have h0 : 0 ≤ ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
      integral_nonneg fun V ↦ mul_nonneg (hΨ0 V)
        (spatW_nonneg SU2Group (fun q x ↦ (wilsonP_pos β q x).le) V)
    exact hw.trans (mul_le_mul_of_nonneg_right (by norm_num) h0)

/-- **The second moment of a walk with different links, at every coupling up to the first rung**: a
quarter of its links are mutually free. -/
theorem momentCeiling_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {p : List (Step M4)} (hnd : (p.map Prod.fst).Nodup) :
    MomentCeiling (wilsonP χ β) p (1 + 3 * (2035 / 10000) ^ ((p.length + 3) / 4)) := by
  obtain ⟨T, hTS, hTfree, hcard⟩ :=
    exists_mutuallyFree_subset even_side_four (p.map Prod.fst).toFinset
  have hlen : (p.map Prod.fst).toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hk : (p.length + 3) / 4 ≤ T.card := by omega
  have hTg : ∀ e ∈ T, e ∈ p.map Prod.fst := fun e he ↦ List.mem_toFinset.mp (hTS he)
  intro Ψ hΨc hΨ0 hΨf
  have h := su2_integral_walk_sq_le_rep even_side_four hβ hTfree (hnd.filter _) hTg hΨc
    (fun e he V x ↦ hΨf e (hTg e he) V x) hΨ0 (u := 2035 / 10000)
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun V ↦ mul_nonneg (hΨ0 V)
    (spatW_nonneg SU2Group (fun q x ↦ (wilsonP_pos β q x).le) V)))
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) hk
  linarith

/-- **THE MEAN OF THE PART OF THE SPINS ZERO AND ONE HALF, THE TWO NUMBERS APART.** On the slice of
side four, for the law of the slice at every coupling `0 ≤ β ≤ 0.32957` and every number
`0 ≤ t ≤ 0.1619`: the mean of `halfLayer t` is at most `1.32643`. -/
theorem halfLayer_mean_le_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) :
    ∫ V, halfLayer t V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      132643 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hgen : ∀ p : List (Step M4), IsClosedTrail p →
      MomentCeiling (wilsonP χ β) p (muC p.length) := by
    intro p hp
    unfold muC
    split_ifs with h
    · exact momentCeiling_four_upto hβ hβ2 hp h
    · exact momentCeiling_upto hβ hβ2 hp.2.1
  have h := halfLayer_le_families (M := M4) (fun _ ↦ by norm_num) ht0 hw hw0 ∅ (fun _ ↦ ∅)
    (fun _ ↦ 0)
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun p ↦ muC p.length) (fun p _ ↦ muC_nonneg p.length) (fun p hp _ ↦ hgen p hp)
    muC muC_nonneg (fun p _ _ ↦ le_rfl)
  rw [card_link_four] at h
  simp only [Finset.notMem_empty, ↓reduceIte, Nat.reduceAdd] at h
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
  exact (Real.exp_le_exp.mpr (exponent_uniform_le ht0 ht)).trans exp_uniform_le

end Half

/-! ## Section 8. The spins above three at every coupling up to the first rung -/

section Tail

/-- The part of the weight with the spins from one is within `72 / 10⁸` of its part with the spins
one to three. -/
theorem abs_rW_sub_rJ_le_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) : |rW β (χ g) - rJ β (χ g)| ≤ 72 / 10 ^ 8 := by
  have hZ := one_le_tiltZ β
  have hZpos : 0 < tiltZ χ β := by linarith
  have hnum := abs_exp_sub_sum_tiltB_window_le hβ hβ2 g
  rw [rW_sub_rJ_chi, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  calc |Real.exp (β * χ g) - ∑ m ∈ Finset.range 7, tiltB m β * spinChar m g|
      ≤ 7129 / 10 ^ 10 := hnum
    _ ≤ 72 / 10 ^ 8 * 1 := by norm_num
    _ ≤ 72 / 10 ^ 8 * tiltZ χ β := mul_le_mul_of_nonneg_left hZ (by norm_num)

/-- The weight over its mean is at least `49 / 100`. -/
theorem full_weight_ge_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (g : SU2Group) :
    49 / 100 ≤ 1 + 2 * spinLevel 1 β * χ g + rW β (χ g) := by
  have hZpos : 0 < tiltZ χ β := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β
  have hZle := tiltZ_window_le hβ hβ2
  have hχ := (abs_le.mp (su2_abs_charPlaq_le_two g)).1
  have h2 : β * (-2) ≤ β * χ g := mul_le_mul_of_nonneg_left hχ hβ
  have hlow : -(65914 / 100000 : ℝ) ≤ β * χ g := by linarith
  have hE1 : Real.exp (-(65914 / 100000 : ℝ)) ≤ Real.exp (β * χ g) := Real.exp_le_exp.mpr hlow
  have hprod : Real.exp (-(65914 / 100000 : ℝ)) * Real.exp (65914 / 100000) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (-(65914 / 100000 : ℝ)) := Real.exp_pos _
  have hmul : Real.exp (-(65914 / 100000 : ℝ)) * Real.exp (65914 / 100000) ≤
      Real.exp (-(65914 / 100000 : ℝ)) * (19332 / 10000) :=
    mul_le_mul_of_nonneg_left exp_window_le hpos.le
  rw [full_weight_eq, le_div_iff₀ hZpos]
  linarith

/-- The weight cut at the spin three is at least `48 / 100`. -/
theorem cut_weight_ge_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (g : SU2Group) :
    48 / 100 ≤ 1 + 2 * spinLevel 1 β * χ g + rJ β (χ g) := by
  have h1 := full_weight_ge_upto hβ hβ2 g
  have h2 := (abs_le.mp (abs_rW_sub_rJ_le_upto hβ hβ2 g)).2
  norm_num at h2
  linarith

/-- The weight over its mean is at most `1 + 15 / 10⁷` times its cut at the spin three. -/
theorem full_weight_le_cut_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) :
    1 + 2 * spinLevel 1 β * χ g + rW β (χ g) ≤
      (1 + 15 / 10 ^ 7) * (1 + 2 * spinLevel 1 β * χ g + rJ β (χ g)) := by
  have h1 := cut_weight_ge_upto hβ hβ2 g
  have h2 := (abs_le.mp (abs_rW_sub_rJ_le_upto hβ hβ2 g)).2
  norm_num at h2
  linarith

/-- **The layer and its cut at the spin three, at every field and every coupling up to the first
rung**, on the slice of side four. -/
theorem half_add_hi_le_cut_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (V : Link3D M4 → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayer β V ≤
      (1 + 3 / 10 ^ 4) * linkPP (fun _ : Link3D M4 ↦ wP β) V := by
  rw [← cutLayer_eq_linkPP, half_add_hi, half_add_hiJ, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_site (continuous_fullProd_site β V))
    (integrable_of_continuous_site (continuous_const.mul (continuous_cutProd_site β V)))
    fun τ ↦ ?_
  have h : ∏ e : Link3D M4, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) ≤
      (1 + 15 / 10 ^ 7) ^ Fintype.card (Link3D M4) *
        ∏ e : Link3D M4, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_
    · exact (by norm_num : (0 : ℝ) ≤ 49 / 100).trans
        (full_weight_ge_upto hβ hβ2 (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹))
    · exact full_weight_le_cut_upto hβ hβ2 (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)
  have hc : (1 + 15 / 10 ^ 7 : ℝ) ^ Fintype.card (Link3D M4) ≤ 1 + 3 / 10 ^ 4 :=
    (le_of_eq (congrArg (fun n : ℕ ↦ (1 + 15 / 10 ^ 7 : ℝ) ^ n) card_link_four)).trans
      pow_window_le
  have h0 : 0 ≤ ∏ e : Link3D M4,
      (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) :=
    Finset.prod_nonneg fun e _ ↦ (by norm_num : (0 : ℝ) ≤ 48 / 100).trans
      (cut_weight_ge_upto hβ hβ2 (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹))
  exact h.trans (mul_le_mul_of_nonneg_right hc h0)

end Tail

/-! ## Section 9. Every coupling from zero to twenty-eight hundredths is cold -/

section Interval

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D (centred_lt_of_trace_pairs_floor)
open Aperanton.SecondRungAtTheBarSevenFiftieths4D (su2_coldCoupling_of_centred_seven_fiftieths)

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

/-- The level of the spin one half is at most `0.138206` up to the coupling `28 / 100`. -/
theorem level_one_le_interval {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 28 / 100) :
    spinLevel 1 β ≤ 138206 / 1000000 :=
  spinLevel_one_le (K := 14) hβ hβ2 (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

/-- **THE LAYER ON THE DIAGONAL AT EVERY COUPLING UP TO `28 / 100`, AT EVERY FIELD**, against the
part of the spins zero and one half at the first rung: with `t` the level of the spin one half at
`0.32956`, the layer over the level of the vacuum is at most
`1.0003 (1 + 0.8538⁴ (1.1248 halfLayer t − 1))`. -/
theorem half_add_hi_le_interval {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 28 / 100)
    (V : Link3D M4 → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayer β V ≤
      (1 + 3 / 10 ^ 4) * (1 + (8538 / 10000) ^ 4 *
        (11248 / 10000 * halfLayer (spinLevel 1 (32956 / 100000)) V - 1)) := by
  have hge : 1618759 / 10000000 ≤ spinLevel 1 (32956 / 100000) :=
    Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge le_rfl
  have hle := level_one_le_interval hβ hβ2
  have hρ : spinLevel 1 β ≤ 8538 / 10000 * spinLevel 1 (32956 / 100000) := by linarith
  have h1 := half_add_hi_le_cut_upto hβ (by linarith) V
  have h2 := linkPP_wP_sub_one_le hβ (by linarith : β ≤ 32956 / 100000) (by norm_num)
    (by norm_num) (by linarith) hρ V
  have h3 := linkPP_wP_le_halfLayer (β := 32956 / 100000) le_rfl (by norm_num) V
  have h4 : (8538 / 10000 : ℝ) ^ 4 * (linkPP (fun _ : Link3D M4 ↦ wP (32956 / 100000)) V - 1) ≤
      (8538 / 10000) ^ 4 *
        (11248 / 10000 * halfLayer (spinLevel 1 (32956 / 100000)) V - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))

/-- **THE TRACE OF ONE STEP AT EVERY COUPLING UP TO `28 / 100`**: at most `1 + 2619/10000` times
the level of the vacuum times the total of the weight of the slice of side four. -/
theorem trace_le_interval {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 28 / 100) :
    ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M4 (wilsonP χ β) V V
        ∂(sliceHaar3D SU2Group M4) ≤
      (1 + 2619 / 10000) *
        (vacLevel SU2Group M4 (wilsonP χ β) * halfTotal SU2Group M4 (wilsonP χ β)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = spinLevel 1 (32956 / 100000) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact spinLevel_one_nonneg (by norm_num)
  have ht1 : t ≤ 1619 / 10000 := by
    rw [ht]
    exact Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D.level_one_window_le (by norm_num)
      (by norm_num)
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hS : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hH : Continuous fun V : Link3D M4 → SU2Group ↦ halfLayer t V := by
    simp only [halfLayer_eq_linkPP]
    exact continuous_linkPP _
  have hHβ : Continuous fun V : Link3D M4 → SU2Group ↦ halfLayer (spinLevel 1 β) V := by
    simp only [halfLayer_eq_linkPP]
    exact continuous_linkPP _
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    ⟨_, rfl⟩
  have hmean := halfLayer_mean_le_upto hβ (by linarith : β ≤ 32957 / 100000) ht0 ht1
  rw [← hq] at hmean
  have hv : 0 ≤ vacLevel SU2Group M4 (wilsonP χ β) := vacLevel_wilsonP_nonneg β
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  rw [integral_spatW_mul_layerOf_diag, halfTotal_eq_integral_spatW SU2Group hw0, ← hq]
  -- the integral of the ceiling
  have iH : Integrable (fun V : Link3D M4 → SU2Group ↦
      halfLayer t V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice (hH.mul hS)
  have iS : Integrable (fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) := integrable_of_continuous_slice hS
  have h1 : ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) +
      ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      ∫ V, ((1 + 3 / 10 ^ 4) * ((8538 / 10000) ^ 4 * (11248 / 10000)) *
          (halfLayer t V * spatW SU2Group (wilsonP χ β) V) +
        (1 + 3 / 10 ^ 4) * (1 - (8538 / 10000) ^ 4) * spatW SU2Group (wilsonP χ β) V)
          ∂(sliceHaar3D SU2Group M4) := by
    have iA : Integrable (fun V : Link3D M4 → SU2Group ↦
        halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V)
        (sliceHaar3D SU2Group M4) :=
      integrable_of_continuous_slice (hHβ.mul hS)
    have iB : Integrable (fun V : Link3D M4 → SU2Group ↦
        hiLayer β V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M4) :=
      integrable_of_continuous_slice ((continuous_hiLayer β).mul hS)
    rw [← integral_add iA iB]
    refine integral_mono (iA.add iB) ((iH.const_mul _).add (iS.const_mul _)) fun V ↦ ?_
    change halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V +
        hiLayer β V * spatW SU2Group (wilsonP χ β) V ≤
      (1 + 3 / 10 ^ 4) * ((8538 / 10000) ^ 4 * (11248 / 10000)) *
          (halfLayer t V * spatW SU2Group (wilsonP χ β) V) +
        (1 + 3 / 10 ^ 4) * (1 - (8538 / 10000) ^ 4) * spatW SU2Group (wilsonP χ β) V
    have h := half_add_hi_le_interval hβ hβ2 V
    rw [← ht] at h
    have h2 := mul_le_mul_of_nonneg_right h (spatW_nonneg SU2Group hw0 V)
    linarith
  rw [integral_add (iH.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul,
    ← hq] at h1
  have h2 : ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) +
      ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      (1 + 2619 / 10000) * q := by
    have h3 := mul_le_mul_of_nonneg_left hmean
      (by norm_num : (0 : ℝ) ≤ (1 + 3 / 10 ^ 4) * ((8538 / 10000) ^ 4 * (11248 / 10000)))
    have h4 : (1 + 3 / 10 ^ 4) * ((8538 / 10000) ^ 4 * (11248 / 10000)) * (132643 / 100000 * q) +
        (1 + 3 / 10 ^ 4) * (1 - (8538 / 10000) ^ 4) * q ≤ (1 + 2619 / 10000) * q := by
      have e : (1 + 3 / 10 ^ 4) * ((8538 / 10000) ^ 4 * (11248 / 10000)) *
          (132643 / 100000 * q) + (1 + 3 / 10 ^ 4) * (1 - (8538 / 10000) ^ 4) * q =
          ((1 + 3 / 10 ^ 4) * ((8538 / 10000) ^ 4 * (11248 / 10000)) * (132643 / 100000) +
            (1 + 3 / 10 ^ 4) * (1 - (8538 / 10000) ^ 4)) * q := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) hq0
    linarith
  refine (mul_le_mul_of_nonneg_left h2 hv).trans (le_of_eq ?_)
  ring

/-- **EVERY COUPLING OF SU(2) FROM ZERO TO `28 / 100` IS COLD.** For every `0 ≤ β ≤ 28 / 100` the
swap defect of Wilson's weight of SU(2) in four dimensions has a cold coupling at `β`. -/
theorem su2_coldCoupling_interval {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 28 / 100) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β := by
  refine su2_coldCoupling_of_centred_seven_fiftieths hβ (ε := 719 / 10000) (by norm_num) le_rfl
    (w := wilsonP χ β) rfl ?_
  exact centred_lt_of_trace_pairs_floor hβ (ι := Empty) (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (U := 2619 / 10000)
    (P := 0) (Lw := 0) le_rfl (trace_le_interval hβ hβ2)
    (by simp) (by simp) (by rw [Real.sqrt_zero]; norm_num)

/-- **THE TWO PIECES THAT STAND TOGETHER**: every coupling from zero to `28 / 100`, and every
coupling at which the two-loop step from `1 / 10` can arrive. -/
theorem su2_coldCoupling_interval_and_first_rung :
    (∀ β : ℝ, 0 ≤ β → β ≤ 28 / 100 →
      ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β) ∧
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep (su2Car) (1 / 10)) :=
  ⟨fun _ h0 h1 ↦ su2_coldCoupling_interval h0 h1,
    Aperanton.FirstRungFromTheDensitiesOfTheTwoSeas4D.su2_first_rung_from_tenth.1⟩

end Interval

end

end Aperanton.ColdIntervalFromZero4D
