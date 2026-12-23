/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneAtALinkOfTheSliceOfSU2ByTheBondsThroughItFromItsTwoEndsAgainstTheWeight4D

/-!
# The spin three halves at a link of SU(2), by the bonds through it from its two ends

Namespace `Aperanton.SpinThreeHalvesByItsTwoEnds4D`.

A family of bonds carries at every index `i` a polynomial `P i` that is a sum of the polynomials
of the spins with coefficients that are not negative; `PP` is the integral over the gauge members
of the factors of the family and `TP` the same with one more bond (roots 2100, 2112). An index
`g` has the base `src g` and the far site `dst g`, and no other index at the far site of `g` has
an end at its base. `S_n` is the polynomial `sP n` of the spin `n / 2`.

## For every family

* `TP_eq_zero_of_alone_off`: an index at a spin from one half, alone at a site (the other
  indices at the site constant), with a bond that does not end at the site: the integral is
  zero. `TP_eq_zero_of_spinOne_at_base`: a bond that ends at the base of an index that carries
  the spin one, the other indices at the base constant: the integral is zero.
* `farM m P … g i`: the bond from the base of `g` through `g` and an index `i` at the far site,
  to the other site of `i`, with the member `m` at `g` and `(P i)'` at `i`.
  `twoM m P … g i j`: the bond from the other site of `i` through `i`, `g` and an index `j` at
  the base, to the other site of `j`, with `m` at `g`, `(P i)'` at `i` and `(P j)'` at `j`.
* `threeHalves_far_end`, `half_far_end`, `threeHalves_base_end`: the rules of a bond (root 2112,
  `TP_open`) at the far site of `g` for the bond along `g` with `S_2` at `g` and with `1` at
  `g`, and at the base of `g` for the bond that has left the far site along `i`.
* `threeHalves_two_ends`: THE IDENTITY OF THE TWO ENDS.
  `15 · PP[S_3 at g] + 3 · Σ_i PP[S_3 at g, X (P i)' at i] + Σ_i Σ_j TP[S_2 at g, (P i)' at i,
  X (P j)' at j; the bond that has left the far site along i] = Σ_i farM S_2 g i +
  2 · Σ_i Σ_j twoM S_2 g i j`, the sums over the indices `i ≠ g` at the far site and `j ≠ g` at
  the base. The integrals with `X` at `g` (the spin one half at `g`, of the first order in the
  closed walks through `g`) have left the identity: the rules at the far site with `S_2` and
  with `1` at `g` and the rule at the base hold them with the coefficients that cancel.
* `PP_threeHalves_le_sum_far`: `PP[S_3 at g] ≤ Σ_i PP[S_3 at g, X (P i)' at i]`;
  `farM_spinOne_le_sum_base`: `farM S_2 g i ≤ Σ_j TP[S_2 at g, (P i)' at i, X (P j)' at j]`.
* `nine_PP_threeHalves_le`: THE STATEMENT FOR A FAMILY.
  `9 · PP[S_3 at g] ≤ Σ_i Σ_j twoM S_2 g i j`.

## For the links of the slice

* `thruTP3 P g i j V`: the integral with `S_2` at `g`, `(P i)'` at `i`, `(P j)'` at `j` and the
  bond along `thruWalk g i j` (the walk of root 2197 for the links).
* `linkPP_threeHalves_two_ends`: at every field `V` of the slice, for a link `g` that carries
  `S_3`, `9 · linkPP P V ≤ Σ_i Σ_j thruTP3 P g i j V`.
* `wmean_linkPP_threeHalves_two_ends_le`: THE STATEMENT, the same against the weight of the
  slice and a factor `Φ ≥ 0`: `9 · wmean w Φ (linkPP P) ≤ Σ_i Σ_j wmean w Φ (thruTP3 P g i j)`.

Root 2165 holds the start of a spin from three halves from the far end alone
(`linkPP_spin_start`): there the member `S_2` stays at `g` while the bond walks from the far
site, and a walk that comes back to the far site and passes `g` closes at the base with `X` at
`g`. Here both ends of the bond have left `g` before it walks.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278), in the form by sources of
`su2_first_rung_from_tenth_of_spin_one_sea_sources` (root 2225): the term of the spin three
halves of the sum over the links of the sources of the spins from three halves.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinThreeHalvesByItsTwoEnds4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_mono PP_update_X_mul
  TP_self_one TP_le_const_add_sum_parts PP_eq_zero_of_alone integral_sP_translate)
open Aperanton.SpinOfALinkAtBothItsEnds4D (TP_symm TP_back othF_not_at)
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SpinOneAtALinkByItsTwoEnds4D (thruWalk walkVal_thruWalk)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The polynomials of the spins one and three halves -/

/-- The polynomial of the spin one. -/
theorem sP_two_poly : sP 2 = X * X - 1 := by
  have h : sP 2 = X * sP 1 - sP 0 := sP_add_two 0
  rw [h, sP_one, sP_zero]

/-- The derivative of the polynomial of the spin one. -/
theorem derivative_sP_two : derivative (sP 2) = C 2 * X := by
  rw [sP_two_poly]
  simp only [derivative_sub, derivative_mul, derivative_X, derivative_one]
  rw [show (C (2 : ℝ) : ℝ[X]) = 2 from map_ofNat C 2]
  ring

/-- `X` times the derivative of the polynomial of the spin one. -/
theorem X_mul_derivative_sP_two : X * derivative (sP 2) = C 2 * sP 2 + C 2 * 1 := by
  rw [derivative_sP_two, sP_two_poly, show (C (2 : ℝ) : ℝ[X]) = 2 from map_ofNat C 2]
  ring

/-- `X` times the polynomial of the spin one. -/
theorem X_mul_sP_two : X * sP 2 = sP 3 + X := by
  have h : X * sP 2 = sP 3 + sP 1 := X_mul_sP_succ 1
  rw [sP_one] at h
  exact h

/-! ## Section 2. An index alone at a site -/

/-- A bond that does not end at `c` is the same after a change of the gauge member of `c`. -/
theorem bondF_update_away {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) {a b c : Site3D M}
    (ha : a ≠ c) (hb : b ≠ c) (W0 x : SU2Group) :
    bondF (Function.update τ c x) a b W0 = bondF τ a b W0 := by
  unfold bondF
  rw [Function.update_of_ne ha, Function.update_of_ne hb]

/-- **An index at a spin from one half, alone at a site, with a bond that does not end at the
site.** -/
theorem TP_eq_zero_of_alone_off {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {c : Site3D M} {g : ι} (hg : g ∈ atF src dst B c) (j : ℕ)
    (hPg : P g = sP (j + 1))
    (hc : ∀ i ∈ (atF src dst B c).erase g, ∃ k : ℝ, P i = C k) {a b : Site3D M}
    (ha : a ≠ c) (hb : b ≠ c) (W0 : SU2Group) : TP P src dst W B a b W0 = 0 := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a b W0 * polyF P src dst W B τ :=
    (continuous_bondF a b W0).mul (continuous_polyF P src dst W B)
  have h0 : TP P src dst W B a b W0 =
      ∫ τ, (∫ x, bondF (Function.update τ c x) a b W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_site c c0
  have hin : ∀ τ : Site3D M → SU2Group,
      ∫ x, bondF (Function.update τ c x) a b W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH = 0 := by
    intro τ
    obtain ⟨Z, hZ⟩ : ∃ Z : ι → SU2Group, ∀ x : SU2Group,
        polyF P src dst W B (Function.update τ c x) =
          polyProd (atF src dst B c) Z P x *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i)) :=
      ⟨_, fun x ↦ polyF_update P src dst W hne c τ x⟩
    have e1 : ∀ x : SU2Group, polyProd (atF src dst B c) Z P x =
        (sP (j + 1)).eval (χ (x * Z g)) *
          ∏ i ∈ (atF src dst B c).erase g, (P i).eval 0 := by
      intro x
      have h := polyProd_update_mem hg Z P (P g) x
      rw [Function.update_eq_self] at h
      have ec : polyProd ((atF src dst B c).erase g) Z P x =
          ∏ i ∈ (atF src dst B c).erase g, (P i).eval 0 := by
        unfold polyProd
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨k, hk⟩ := hc i hi
        rw [hk, eval_C, eval_C]
      rw [h, hPg, ec]
    have e2 : (fun x : SU2Group ↦ bondF (Function.update τ c x) a b W0 *
        polyF P src dst W B (Function.update τ c x)) =
        fun x ↦ (sP (j + 1)).eval (χ (x * Z g)) *
          (bondF τ a b W0 * ((∏ i ∈ (atF src dst B c).erase g, (P i).eval 0) *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i)))) := by
      funext x
      rw [bondF_update_away τ ha hb W0 x, hZ x, e1 x]
      ring
    rw [e2, integral_mul_const, integral_sP_translate j (Z g), zero_mul]
  have e3 : (fun τ : Site3D M → SU2Group ↦
      ∫ x, bondF (Function.update τ c x) a b W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH) = fun _ ↦ (0 : ℝ) := funext hin
  rw [h0, e3, integral_zero]

/-- **A bond that ends at the base of an index that carries the spin one, the other indices at
the base constant**: the integral is zero. -/
theorem TP_eq_zero_of_spinOne_at_base {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) (hHg : H g = sP 2)
    (hc : ∀ j ∈ (atF src dst B (src g)).erase g, ∃ k : ℝ, H j = C k) {u : Site3D M}
    (hu : src g ≠ u) (Y : SU2Group) : TP H src dst W B u (src g) Y = 0 := by
  have hgat : g ∈ atF src dst B (src g) := Finset.mem_filter.mpr ⟨hg, Or.inl rfl⟩
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have h := TP_open H src dst W hne hu Y
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have e1 : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update H j (X * derivative (H j))) src dst W B u (src g) Y = 0 := by
    intro j hj
    obtain ⟨k, hk⟩ := hc j hj
    rw [hk, derivative_C, mul_zero]
    exact TP_update_zero H src dst W (hSB hj) _ _ _
  have e2 : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update H j (derivative (H j))) src dst W B u (othF src dst (src g) j)
        (Y * holF src W (src g) j) = 0 := by
    intro j hj
    obtain ⟨k, hk⟩ := hc j hj
    rw [hk, derivative_C]
    exact TP_update_zero H src dst W (hSB hj) _ _ _
  have eH2 : Function.update H g (sP 2) = H := by
    have e := Function.update_eq_self g H
    rw [hHg] at e
    exact e
  have hc1 : ∀ i ∈ atF src dst B (src g), ∃ k : ℝ, (Function.update H g 1) i = C k := by
    intro i hi
    by_cases hig : i = g
    · refine ⟨1, ?_⟩
      rw [hig, Function.update_self, C_1]
    · rw [Function.update_of_ne hig]
      exact hc i (Finset.mem_erase.mpr ⟨hig, hi⟩)
  have z1 : TP (Function.update H g 1) src dst W B u (src g) Y = 0 :=
    TP_eq_zero_of_const _ src dst W hne hu Y hc1
  have hcX : ∀ i ∈ (atF src dst B (src g)).erase g,
      ∃ k : ℝ, (Function.update H g X) i = C k := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hc i hi
  have hXg : (Function.update H g X) g = sP (0 + 1) := by
    rw [Function.update_self]
    exact sP_one.symm
  have z2 : TP (Function.update H g X) src dst W B u (dst g) (Y * W g) = 0 :=
    TP_eq_zero_of_alone_off _ src dst W hne hgat 0 hXg hcX (fun h ↦ hu h.symm)
      (fun h ↦ hne g hg h.symm) _
  have eo : othF src dst (src g) g = dst g := othF_base src dst rfl
  have ehb : holF src W (src g) g = W g := holF_base src W rfl
  have hgL : TP (Function.update H g (X * derivative (H g))) src dst W B u (src g) Y =
      2 * TP H src dst W B u (src g) Y := by
    rw [hHg, X_mul_derivative_sP_two, TP_update_add H src dst W hg,
      TP_update_smul H src dst W hg, TP_update_smul H src dst W hg, eH2, z1]
    ring
  have hgR : TP (Function.update H g (derivative (H g))) src dst W B u
      (othF src dst (src g) g) (Y * holF src W (src g) g) = 0 := by
    rw [hHg, derivative_sP_two, TP_update_smul H src dst W hg, eo, ehb, z2, mul_zero]
  rw [hgL, hgR, Finset.sum_eq_zero e1, Finset.sum_eq_zero e2] at h
  linarith

/-! ## Section 3. The bonds through an index from its two ends, and the rules at the ends -/

/-- The bond from the base of `g` through `g` and `i` to the other site of `i`, with the member
`m` at `g` and `(P i)'` at `i`. -/
def farM {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (m : ℝ[X])
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (g i : ι) : ℝ :=
  TP (Function.update (Function.update P g m) i (derivative (P i))) src dst W B (src g)
    (othF src dst (dst g) i) (W g * holF src W (dst g) i)

/-- The bond from the other site of `i` through `i`, `g` and `j` to the other site of `j`, with
the member `m` at `g`, `(P i)'` at `i` and `(P j)'` at `j`. -/
def twoM {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (m : ℝ[X])
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (g i j : ι) : ℝ :=
  TP (Function.update (Function.update (Function.update P g m) i (derivative (P i))) j
      (derivative (P j))) src dst W B (othF src dst (dst g) i) (othF src dst (src g) j)
    ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j)

/-- **The rule at the far site of `g`, for the bond along `g` with the spin one at `g`.** -/
theorem threeHalves_far_end {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) :
    5 * PP (Function.update P g (sP 3)) src dst W B -
          PP (Function.update P g X) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          (PP (Function.update (Function.update P g (sP 3)) i (X * derivative (P i)))
              src dst W B +
            PP (Function.update (Function.update P g X) i (X * derivative (P i)))
              src dst W B) =
      2 * ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP 2) P src dst W B g i := by
  have hsd : src g ≠ dst g := hne g hg
  have hds : dst g ≠ src g := fun h ↦ hsd h.symm
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have h := TP_open (Function.update P g (sP 2)) src dst W hne hds (W g)
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have eg1 : Function.update (Function.update P g (sP 2)) g
      (X * derivative ((Function.update P g (sP 2)) g)) =
      Function.update P g (C 2 * sP 2 + C 2 * 1) := by
    rw [Function.update_self, X_mul_derivative_sP_two, Function.update_idem]
  have eg2 : Function.update (Function.update P g (sP 2)) g
      (derivative ((Function.update P g (sP 2)) g)) = Function.update P g (C 2 * X) := by
    rw [Function.update_self, derivative_sP_two, Function.update_idem]
  have eo : othF src dst (dst g) g = src g := othF_far src dst hsd
  have eh : W g * holF src W (dst g) g = 1 := by
    rw [holF_far src W hsd]
    exact mul_inv_cancel (W g)
  have hT2 : TP (Function.update P g (sP 2)) src dst W B (src g) (dst g) (W g) =
      PP (Function.update P g (sP 3)) src dst W B +
        PP (Function.update P g X) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg (sP 2), X_mul_sP_two, PP_update_add P src dst W hg]
  have hT1 : TP (Function.update P g 1) src dst W B (src g) (dst g) (W g) =
      PP (Function.update P g X) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg 1, mul_one]
  have hgL : TP (Function.update P g (C 2 * sP 2 + C 2 * 1)) src dst W B (src g) (dst g)
      (W g) = 2 * PP (Function.update P g (sP 3)) src dst W B +
        4 * PP (Function.update P g X) src dst W B := by
    rw [TP_update_add P src dst W hg, TP_update_smul P src dst W hg,
      TP_update_smul P src dst W hg, hT2, hT1]
    ring
  have hgR : TP (Function.update P g (C 2 * X)) src dst W B (src g) (src g) 1 =
      4 * PP (Function.update P g X) src dst W B := by
    rw [TP_update_smul P src dst W hg, TP_self_one]
    ring
  rw [eg1, eg2, eo, eh, hgL, hgR, hT2] at h
  have hL : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g (sP 2)) i
          (X * derivative ((Function.update P g (sP 2)) i))) src dst W B (src g) (dst g)
          (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (PP (Function.update (Function.update P g (sP 3)) i (X * derivative (P i)))
            src dst W B +
          PP (Function.update (Function.update P g X) i (X * derivative (P i)))
            src dst W B) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hgi : g ≠ i := fun h ↦ hig h.symm
    rw [Function.update_of_ne hig, Function.update_comm hgi,
      ← PP_update_X_mul (Function.update P i (X * derivative (P i))) src dst W hg (sP 2),
      X_mul_sP_two, PP_update_add _ src dst W hg, Function.update_comm hig,
      Function.update_comm hig]
  have hR : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g (sP 2)) i
          (derivative ((Function.update P g (sP 2)) i))) src dst W B (src g)
          (othF src dst (dst g) i) (W g * holF src W (dst g) i) =
      ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP 2) P src dst W B g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    unfold farM
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hL, hR] at h
  linarith

/-- **The rule at the far site of `g`, for the bond along `g` with `1` at `g`.** -/
theorem half_far_end {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) :
    3 * PP (Function.update P g X) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g X) i (X * derivative (P i)))
            src dst W B =
      2 * ∑ i ∈ (atF src dst B (dst g)).erase g, farM 1 P src dst W B g i := by
  have hsd : src g ≠ dst g := hne g hg
  have hds : dst g ≠ src g := fun h ↦ hsd h.symm
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have h := TP_open (Function.update P g 1) src dst W hne hds (W g)
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have eg1 : Function.update (Function.update P g 1) g
      (X * derivative ((Function.update P g 1) g)) = Function.update P g 0 := by
    rw [Function.update_self, derivative_one, mul_zero, Function.update_idem]
  have eg2 : Function.update (Function.update P g 1) g
      (derivative ((Function.update P g 1) g)) = Function.update P g 0 := by
    rw [Function.update_self, derivative_one, Function.update_idem]
  have hT1 : TP (Function.update P g 1) src dst W B (src g) (dst g) (W g) =
      PP (Function.update P g X) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg 1, mul_one]
  rw [eg1, eg2, TP_update_zero P src dst W hg, TP_update_zero P src dst W hg, hT1] at h
  have hL : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g 1) i
          (X * derivative ((Function.update P g 1) i))) src dst W B (src g) (dst g) (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g X) i (X * derivative (P i)))
          src dst W B := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hgi : g ≠ i := fun h ↦ hig h.symm
    rw [Function.update_of_ne hig, Function.update_comm hgi,
      ← PP_update_X_mul (Function.update P i (X * derivative (P i))) src dst W hg 1, mul_one,
      Function.update_comm hig]
  have hR : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g 1) i
          (derivative ((Function.update P g 1) i))) src dst W B (src g)
          (othF src dst (dst g) i) (W g * holF src W (dst g) i) =
      ∑ i ∈ (atF src dst B (dst g)).erase g, farM 1 P src dst W B g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    unfold farM
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hL, hR] at h
  linarith

/-- **The rule at the base of `g`**, for the bond that has left the far site along `i`, with the
spin one at `g`. -/
theorem threeHalves_base_end {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g)) :
    5 * farM (sP 2) P src dst W B g i + 2 * farM 1 P src dst W B g i +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update (Function.update (Function.update P g (sP 2)) i
              (derivative (P i))) j (X * derivative (P j))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      4 * PP (Function.update (Function.update P g X) i (X * derivative (P i))) src dst W B +
        2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoM (sP 2) P src dst W B g i j := by
  have hig : i ≠ g := Finset.ne_of_mem_erase hi
  have hgi : g ≠ i := fun h ↦ hig h.symm
  have hiat : i ∈ atF src dst B (dst g) := Finset.mem_of_mem_erase hi
  have hiB : i ∈ B := (Finset.mem_filter.mp hiat).1
  have hat : src i = dst g ∨ dst i = dst g := (Finset.mem_filter.mp hiat).2
  have hu : src g ≠ othF src dst (dst g) i := othF_not_at src dst hia
  have hgat : g ∈ atF src dst B (src g) := Finset.mem_filter.mpr ⟨hg, Or.inl rfl⟩
  have hjne : ∀ j ∈ (atF src dst B (src g)).erase g, j ≠ i := by
    intro j hj h
    rw [h] at hj
    exact hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ[X],
      F = Function.update (Function.update P g (sP 2)) i (derivative (P i)) := ⟨_, rfl⟩
  have hFg : F g = sP 2 := by
    rw [hF, Function.update_of_ne hgi, Function.update_self]
  have hFj : ∀ j ∈ (atF src dst B (src g)).erase g, F j = P j := by
    intro j hj
    rw [hF, Function.update_of_ne (hjne j hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have eF2 : Function.update F g (sP 2) = F := by
    have e := Function.update_eq_self g F
    rw [hFg] at e
    exact e
  have eF1 : Function.update F g 1 =
      Function.update (Function.update P g 1) i (derivative (P i)) := by
    rw [hF, Function.update_comm hig, Function.update_idem]
  have eFX : Function.update F g X =
      Function.update (Function.update P g X) i (derivative (P i)) := by
    rw [hF, Function.update_comm hig, Function.update_idem]
  have hsym2 : farM (sP 2) P src dst W B g i =
      TP F src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    unfold farM
    rw [hF]
    exact TP_symm _ src dst W B _ _ _
  have hsym1 : farM 1 P src dst W B g i =
      TP (Function.update (Function.update P g 1) i (derivative (P i))) src dst W B
        (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    unfold farM
    exact TP_symm _ src dst W B _ _ _
  have eo : othF src dst (src g) g = dst g := othF_base src dst rfl
  have ehb : holF src W (src g) g = W g := holF_base src W rfl
  have eh : (W g * holF src W (dst g) i)⁻¹ * W g = (holF src W (dst g) i)⁻¹ := by
    rw [mul_inv_rev, inv_mul_cancel_right]
  have hA := TP_back (Function.update P g X) src dst W hiB hat (derivative (P i))
  have h := TP_open F src dst W hne hu ((W g * holF src W (dst g) i)⁻¹)
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have hgL : TP (Function.update F g (X * derivative (F g))) src dst W B
      (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      2 * farM (sP 2) P src dst W B g i + 2 * farM 1 P src dst W B g i := by
    rw [hFg, X_mul_derivative_sP_two, TP_update_add F src dst W hg,
      TP_update_smul F src dst W hg, TP_update_smul F src dst W hg, eF2, eF1, ← hsym2,
      ← hsym1]
  have hgR : TP (Function.update F g (derivative (F g))) src dst W B
      (othF src dst (dst g) i) (othF src dst (src g) g)
      ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) g) =
      2 * PP (Function.update (Function.update P g X) i (X * derivative (P i)))
        src dst W B := by
    rw [hFg, derivative_sP_two, TP_update_smul F src dst W hg, eFX, eo, ehb, eh, hA]
  have hL : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update F j (X * derivative (F j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g (sP 2)) i
            (derivative (P i))) j (X * derivative (P j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hFj j hj, hF]
  have hR : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update F j (derivative (F j))) src dst W B
          (othF src dst (dst g) i) (othF src dst (src g) j)
          ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j) =
      ∑ j ∈ (atF src dst B (src g)).erase g, twoM (sP 2) P src dst W B g i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    unfold twoM
    rw [hFj j hj, hF]
  rw [hgL, hgR, hL, hR, ← hsym2] at h
  linarith

/-! ## Section 4. The identity of the two ends -/

/-- **The identity of the two ends for the spin three halves.** The integrals with `X` at `g`
have left it. -/
theorem threeHalves_two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g)) :
    15 * PP (Function.update P g (sP 3)) src dst W B +
        3 * ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g (sP 3)) i (X * derivative (P i)))
            src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update (Function.update (Function.update P g (sP 2)) i
              (derivative (P i))) j (X * derivative (P j))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP 2) P src dst W B g i +
        2 * ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          twoM (sP 2) P src dst W B g i j := by
  have h1 := threeHalves_far_end P src dst W hne hg
  have h0 := half_far_end P src dst W hne hg
  have h2 : ∑ i ∈ (atF src dst B (dst g)).erase g,
        (5 * farM (sP 2) P src dst W B g i + 2 * farM 1 P src dst W B g i +
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update (Function.update (Function.update P g (sP 2)) i
                (derivative (P i))) j (X * derivative (P j))) src dst W B
              (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (4 * PP (Function.update (Function.update P g X) i (X * derivative (P i)))
            src dst W B +
          2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoM (sP 2) P src dst W B g i j) :=
    Finset.sum_congr rfl fun i hi ↦ threeHalves_base_end P src dst W hne hg hi (hB i hi)
  simp only [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  linarith

/-! ## Section 5. The bounds -/

/-- **The integral with the spin three halves at `g` is at most the sum of the integrals with
`X (P i)'` at an index of the far site.** -/
theorem PP_threeHalves_le_sum_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)))) :
    PP (Function.update P g (sP 3)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP 3)) i (X * derivative (P i)))
          src dst W B := by
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hSB : (atF src dst B (dst g)).erase g ⊆ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hP3 : ∀ i ∈ B, SNN ((Function.update P g (sP 3)) i) := snn_update hP g (SNN.sP_mem 3)
  have hPi : ∀ i ∈ (atF src dst B (dst g)).erase g, (Function.update P g (sP 3)) i = P i :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hq3 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN ((Function.update P g (sP 3)) i - C (s i)) := by
    intro i hi
    rw [hPi i hi]
    exact hq i hi
  have hL := TP_le_const_add_sum_parts src dst W (src g) (src g) 1 s hs
    ((atF src dst B (dst g)).erase g) hSB (Function.update P g (sP 3)) hP3 hq3
  simp only [TP_self_one] at hL
  have hzero : PP (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g (sP 3)) i) src dst W B = 0 := by
    refine PP_eq_zero_of_alone _ src dst W hne hgat 2 ?_ ?_
    · have hgS : g ∉ (atF src dst B (dst g)).erase g := Finset.notMem_erase g _
      have e : (if g ∈ (atF src dst B (dst g)).erase g then C (s g)
          else (Function.update P g (sP 3)) g) = sP 3 := by
        rw [ite_eq_right hgS, Function.update_self]
      exact e
    · intro i hi
      exact ⟨s i, ite_eq_left hi⟩
  have hmono : ∀ i ∈ (atF src dst B (dst g)).erase g,
      PP (Function.update (Function.update P g (sP 3)) i
          ((Function.update P g (sP 3)) i - C (s i))) src dst W B ≤
        PP (Function.update (Function.update P g (sP 3)) i (X * derivative (P i)))
          src dst W B := by
    intro i hi
    rw [hPi i hi]
    exact PP_update_mono (Function.update P g (sP 3)) src dst W hP3 (hSB hi) (hx i hi)
  have hsum := Finset.sum_le_sum hmono
  rw [hzero, ← Finset.mul_sum] at hL
  linarith

/-- **The bond that has left the far site along `i`, with the spin one at `g`,** is at most the
sum of the integrals with `X (P j)'` at an index of the base. -/
theorem farM_spinOne_le_sum_base {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j)))
    (hx : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (X * derivative (P j) - (P j - C (s j)))) :
    farM (sP 2) P src dst W B g i ≤
      ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g (sP 2)) i
            (derivative (P i))) j (X * derivative (P j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
  have hig : i ≠ g := Finset.ne_of_mem_erase hi
  have hgi : g ≠ i := fun h ↦ hig h.symm
  have hiat : i ∈ atF src dst B (dst g) := Finset.mem_of_mem_erase hi
  have hiB : i ∈ B := (Finset.mem_filter.mp hiat).1
  have hu : src g ≠ othF src dst (dst g) i := othF_not_at src dst hia
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hgS : g ∉ (atF src dst B (src g)).erase g := Finset.notMem_erase g _
  have hiS : i ∉ (atF src dst B (src g)).erase g := fun h ↦
    hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ[X],
      F = Function.update (Function.update P g (sP 2)) i (derivative (P i)) := ⟨_, rfl⟩
  have hsymP : farM (sP 2) P src dst W B g i =
      TP F src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    unfold farM
    rw [hF]
    exact TP_symm _ src dst W B _ _ _
  have hFsnn : ∀ k ∈ B, SNN (F k) := by
    rw [hF]
    exact snn_update (snn_update hP g (SNN.sP_mem 2)) i (hP i hiB).deriv_mem
  have hFg : F g = sP 2 := by
    rw [hF, Function.update_of_ne hgi, Function.update_self]
  have hjne : ∀ j ∈ (atF src dst B (src g)).erase g, j ≠ i := by
    intro j hj h
    rw [h] at hj
    exact hiS hj
  have hFj : ∀ j ∈ (atF src dst B (src g)).erase g, F j = P j := by
    intro j hj
    rw [hF, Function.update_of_ne (hjne j hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hq' : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (F j - C (s j)) := by
    intro j hj
    rw [hFj j hj]
    exact hq j hj
  have hL := TP_le_const_add_sum_parts src dst W (othF src dst (dst g) i) (src g)
    ((W g * holF src W (dst g) i)⁻¹) s hs ((atF src dst B (src g)).erase g) hSB F hFsnn hq'
  obtain ⟨Fc, hFc⟩ : ∃ Fc : ι → ℝ[X], Fc = fun k ↦
      if k ∈ (atF src dst B (src g)).erase g then C (s k) else F k := ⟨_, rfl⟩
  rw [← hFc] at hL
  have hFcS : ∀ j ∈ (atF src dst B (src g)).erase g, Fc j = C (s j) := by
    intro j hj
    rw [hFc]
    exact ite_eq_left hj
  have hFcg : Fc g = sP 2 := by
    rw [hFc]
    exact (ite_eq_right hgS).trans hFg
  have hz : TP Fc src dst W B (othF src dst (dst g) i) (src g)
      (W g * holF src W (dst g) i)⁻¹ = 0 :=
    TP_eq_zero_of_spinOne_at_base Fc src dst W hne hg hFcg
      (fun j hj ↦ ⟨s j, hFcS j hj⟩) hu _
  have hmono : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update F j (F j - C (s j))) src dst W B (othF src dst (dst g) i) (src g)
          (W g * holF src W (dst g) i)⁻¹ ≤
        TP (Function.update F j (X * derivative (P j))) src dst W B (othF src dst (dst g) i)
          (src g) (W g * holF src W (dst g) i)⁻¹ := by
    intro j hj
    rw [hFj j hj]
    exact TP_update_mono F src dst W hFsnn (hSB hj) (hx j hj) _ _ _
  have hsum := Finset.sum_le_sum hmono
  rw [hsymP]
  subst hF
  linarith

/-- **THE STATEMENT FOR A FAMILY. Nine times the integral with the spin three halves at `g` is
at most the sum of the bonds through `g` from its two ends, with the spin one left at `g`.** -/
theorem nine_PP_threeHalves_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j)))
    (hxa : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (X * derivative (P j) - (P j - C (s j)))) :
    9 * PP (Function.update P g (sP 3)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        twoM (sP 2) P src dst W B g i j := by
  have hid := threeHalves_two_ends P src dst W hne hg hB
  have ha := PP_threeHalves_le_sum_far P src dst W hne hP hg s hs hq hx
  have hb : ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP 2) P src dst W B g i ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g (sP 2)) i
            (derivative (P i))) j (X * derivative (P j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ :=
    Finset.sum_le_sum fun i hi ↦
      farM_spinOne_le_sum_base P src dst W hne hP hg hi (hB i hi) s hs hqa hxa
  linarith

/-! ## Section 6. The links of the slice -/

/-- The integral with the spin one at `g`, `(P i)'` at `i`, `(P j)'` at `j` and the bond from
the other site of `i` to the other site of `j` through `i`, `g` and `j`. -/
def thruTP3 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) (g i j : Link3D M)
    (V : Link3D M → SU2Group) : ℝ :=
  linkTP (Function.update (Function.update (Function.update P g (sP 2)) i (derivative (P i))) j
    (derivative (P j))) (oth (far g) i) (oth g.1 j) (thruWalk g i j) V

theorem continuous_thruTP3 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (g i j : Link3D M) : Continuous fun V : Link3D M → SU2Group ↦ thruTP3 P g i j V :=
  continuous_linkTP _ _ _ _

/-- The bond through an index from its two ends, for the family of the links. -/
theorem twoM_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (g i j : Link3D M) (V : Link3D M → SU2Group) :
    twoM (sP 2) P (fun e : Link3D M ↦ e.1) far V Finset.univ g i j = thruTP3 P g i j V := by
  unfold twoM thruTP3 linkTP
  rw [walkVal_thruWalk]
  rfl

/-- **The spin three halves at a link by the bonds through it from its two ends, at a field of
the slice.** -/
theorem linkPP_threeHalves_two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M) (hPg : P g = sP 3)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j)))
    (hxa : ∀ j ∈ (atS Finset.univ g.1).erase g,
      SNN (X * derivative (P j) - (P j - C (s j))))
    (V : Link3D M → SU2Group) :
    9 * linkPP P V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        thruTP3 P g i j V := by
  have h := nine_PP_threeHalves_le P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hB s hs hq hx hqa hxa
  have eP : Function.update P g (sP 3) = P := by
    rw [← hPg]
    exact Function.update_eq_self g P
  rw [eP] at h
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        thruTP3 P g i j V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        twoM (sP 2) P (fun e : Link3D M ↦ e.1) far V Finset.univ g i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (twoM_link P g i j V).symm
  unfold linkPP
  rw [e]
  exact h

/-- **THE STATEMENT. The spin three halves at a link by the bonds through it from its two ends,
against the weight of the slice and a factor that is not negative.** -/
theorem wmean_linkPP_threeHalves_two_ends_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e)) (g : Link3D M) (hPg : P g = sP 3)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j)))
    (hxa : ∀ j ∈ (atS Finset.univ g.1).erase g,
      SNN (X * derivative (P j) - (P j - C (s j)))) :
    9 * wmean w Φ (fun V ↦ linkPP P V) ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean w Φ (fun V ↦ thruTP3 P g i j V) := by
  have hin : ∀ i : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP3 P g i j V := fun i ↦
    continuous_finsetSum _ fun j _ ↦ continuous_thruTP3 P g i j
  have hmono : wmean w Φ (fun V ↦ 9 * linkPP P V) ≤
      wmean w Φ (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP3 P g i j V) :=
    wmean_mono hw hw0 hΦc hΦ0
      (continuous_const.mul (continuous_linkPP P))
      (continuous_finsetSum _ fun i _ ↦ hin i)
      (fun V ↦ linkPP_threeHalves_two_ends hloop P hP g hPg hB s hs hq hx hqa hxa V)
  have e0 : wmean w Φ (fun V ↦ 9 * linkPP P V) = 9 * wmean w Φ (fun V ↦ linkPP P V) :=
    wmean_const_mul w Φ (fun V ↦ linkPP P V) 9
  have e2 : wmean w Φ (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP3 P g i j V) =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean w Φ (fun V ↦ thruTP3 P g i j V) :=
    (wmean_sum hw hΦc ((atS Finset.univ (far g)).erase g)
      (fun i V ↦ ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP3 P g i j V) hin).trans
      (Finset.sum_congr rfl fun i _ ↦
        wmean_sum hw hΦc ((atS Finset.univ g.1).erase g) (fun j V ↦ thruTP3 P g i j V)
          fun j ↦ continuous_thruTP3 P g i j)
  rw [e0, e2] at hmono
  exact hmono

end

end Aperanton.SpinThreeHalvesByItsTwoEnds4D
