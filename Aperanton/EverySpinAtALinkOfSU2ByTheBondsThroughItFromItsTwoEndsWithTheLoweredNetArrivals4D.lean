/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondOfSU2LoweredByTheBondWithXAtItsLink4D
import Aperanton.SpinThreeHalvesAtALinkOfSU2ByTheBondsThroughItFromItsTwoEnds4D
import Aperanton.SpinOneAtALinkOfTheSliceOfSU2ByTheClosingTermsOfTheWalksOfItsFirstStrand4D

/-!
# Every spin at a link of SU(2), by the bonds through it from its two ends

Namespace `Aperanton.EverySpinByItsTwoEnds4D`.

A family of bonds carries at every index `i` a polynomial `P i` that is a sum of the polynomials
of the spins with coefficients that are not negative; `PP` is the integral over the gauge members
of the factors of the family and `TP` the same with one more bond (root 2100). An index
`g` has the base `src g` and the far site `dst g`, and no other index at the far site of `g` has
an end at its base. `S_n` is the polynomial `sP n` of the spin `n / 2`; `farM`, `twoM` are the
bonds of root 2329.

## The polynomials of the spins

* `sP_first_order`: `(X² − 4) S_{n+1}' = (n + 1) X S_{n+1} − 2 (n + 2) S_n`.
  `sP_second_order`: `(X² − 4) S_n'' + 3 X S_n' = n (n + 2) S_n`. Both by the recursion
  `sP_add_two`. `sP_far_identity`, `sP_near_identity`: the two combinations of them that the
  identity of the two ends reads.

## The characters of two spins at two translates

* `integral_char_translate_mul_conj_char_translate`: for two continuous unitary representations
  of SU(2) with no intertwiner, the Haar mean of `χ_R (x a) · conj (χ_S (x b))` is zero.
  `integral_spinChar_translates_of_ne`: `∫ χ_m (x a) χ_n (x b) dx = 0` for `m ≠ n`.
  `integral_half_mul_sP_translate`: the case `m = 1`, `n ≥ 2`, in the polynomials.
* `TP_eq_zero_of_spin_at_end`: a bond that ends at a site where one index carries a spin from
  one (`sP (j + 2)`) and the other indices are constants: the integral is zero.

## The rules at the two ends, for every member

* `far_end_rule`: the rule of a bond (root 2100, `TP_open`) at the far site of `g`, for the bond
  along `g` with a polynomial `Q` at `g`. `base_end_rule`: the rule at the base of `g` for the
  bond that has left the far site along `i`, with `Q` at `g`.
* `two_ends`: THE IDENTITY OF THE TWO ENDS FOR EVERY SPIN. For every `n`,
  `(n + 2)(n + 4) · PP[S_{n+2} at g] + (n + 2) · Σ_i PP[S_{n+2} at g, X (P i)' at i] +
  Σ_i Σ_j TP[S_{n+1} at g, (P i)' at i, X (P j)' at j; the bond that has left the far site along
  i] = n · Σ_i farM S_{n+1} g i + 2 · Σ_i Σ_j twoM S_{n+1} g i j`. At `n = 1` it is
  `threeHalves_two_ends` of root 2329 (`15`, `3`, `1`); at `n = 0` the coefficients are `8`,
  `2`, `0`.

## The bounds, and the start

* `PP_le_sum_parts_far`, `PP_le_sum_far`: one line at the far site, for a spin from one half at
  `g`. `farM_le_sum_parts_base`: one line at the base among the indices other than `g`, for a
  spin from one at `g` (`1 ≤ n`, the member `S_{n+1}`).
* `sum_lowArr_base_ge`, `lowered_two_ends_start`, `lowered_two_ends_start_one_line`: THE START.
  For `1 ≤ n`, `θ ≤ 1` and the lowered net arrivals of root 2370 at the base of `g`, through the
  indices `j ≠ g`, of the bonds that have left the far site along `i`:
  `(n + 2)(n + 5) · PP[S_{n+2} at g] ≤ (n − 1 + θ) · Σ_i farM S_{n+1} g i + Σ_i Σ_j lowArr_j`.
* `linkPP_spin_two_ends_low`: the same for the links of the slice, at every field, with
  `linkTP`, `linkLow` and the walk `farWalk g i`.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the densities at one link of the
spins two to three (`S_4`, `S_5`, `S_6`) and of the spin three halves (`S_3`), in the sea of the
weight cut at the spin three and in the sea cut at the spin one, by the sums over the walks of
the bonds of this start.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial
open scoped ComplexConjugate

namespace Aperanton.EverySpinByItsTwoEnds4D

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
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_smul PP_update_mono
  PP_update_X_mul TP_self_one TP_le_const_add_sum_parts PP_eq_zero_of_alone)
open Aperanton.SpinOfALinkAtBothItsEnds4D (TP_symm TP_back othF_not_at)
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SpinThreeHalvesByItsTwoEnds4D (farM twoM)
open Aperanton.NetArrivalWithTheWholeTermOfX4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.LoweredNetArrival4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D (farWalk walkVal_farWalk)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol

/-! ## Section 1. Two identities of the polynomials of the spins -/

/-- `(X² − 4) S_{n+1}' = (n + 1) X S_{n+1} − 2 (n + 2) S_n`, written with no difference. -/
theorem sP_first_order : ∀ n : ℕ,
    X * (X * derivative (sP (n + 1))) + C (2 * ((n : ℝ) + 2)) * sP n =
      C 4 * derivative (sP (n + 1)) + C ((n : ℝ) + 1) * (X * sP (n + 1))
  | 0 => by
    have e1 : sP (0 + 1) = X := sP_one
    have ec1 : (2 * (((0 : ℕ) : ℝ) + 2)) = 4 := by norm_num
    have ec2 : (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [e1, sP_zero, derivative_X, ec1, ec2, C_1]
    ring
  | 1 => by
    have s2 : sP (1 + 1) = X * X - 1 := by
      have h : sP (1 + 1) = X * sP 1 - sP 0 := sP_add_two 0
      rw [h, sP_one, sP_zero]
    have d2 : derivative (sP (1 + 1)) = 2 * X := by
      rw [s2, derivative_sub, derivative_mul, derivative_X, derivative_one]
      ring
    have ec1 : (2 * (((1 : ℕ) : ℝ) + 2)) = 6 := by norm_num
    have ec2 : (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
    rw [d2, s2, sP_one, ec1, ec2]
    simp only [map_ofNat]
    ring
  | (n + 2) => by
    have h1 : X * (X * derivative (sP (n + 2))) + C (2 * (((n + 1 : ℕ) : ℝ) + 2)) * sP (n + 1) =
        C 4 * derivative (sP (n + 2)) + C (((n + 1 : ℕ) : ℝ) + 1) * (X * sP (n + 2)) :=
      sP_first_order (n + 1)
    have h0 := sP_first_order n
    have hS3 : sP (n + 3) = X * sP (n + 2) - sP (n + 1) := sP_add_two (n + 1)
    have hS2 : sP (n + 2) = X * sP (n + 1) - sP n := sP_add_two n
    have hD3 : derivative (sP (n + 3)) =
        sP (n + 2) + X * derivative (sP (n + 2)) - derivative (sP (n + 1)) := by
      rw [hS3, derivative_sub, derivative_mul, derivative_X, one_mul]
    change X * (X * derivative (sP (n + 3))) + C (2 * (((n + 2 : ℕ) : ℝ) + 2)) * sP (n + 2) =
      C 4 * derivative (sP (n + 3)) + C (((n + 2 : ℕ) : ℝ) + 1) * (X * sP (n + 3))
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_ofNat,
      map_one, map_natCast] at h0 h1 ⊢
    linear_combination (X ^ 2 - 4) * hD3 - ((n : ℝ[X]) + 3) * X * hS3 + X * h1 - h0 +
      (2 * (n : ℝ[X]) + 4) * hS2

/-- `(X² − 4) S_n'' + 3 X S_n' = n (n + 2) S_n`, written with no difference. -/
theorem sP_second_order : ∀ n : ℕ,
    X * (X * derivative (derivative (sP n))) + C 3 * (X * derivative (sP n)) =
      C 4 * derivative (derivative (sP n)) + C ((n : ℝ) * ((n : ℝ) + 2)) * sP n
  | 0 => by
    rw [sP_zero]
    simp
  | 1 => by
    have ec : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2) = 3 := by norm_num
    rw [sP_one, derivative_X, derivative_one, ec]
    ring
  | (n + 2) => by
    have hO1 := sP_second_order (n + 1)
    have hO0 := sP_second_order n
    have hF0 := sP_first_order n
    have hS2 : sP (n + 2) = X * sP (n + 1) - sP n := sP_add_two n
    have hD2 : derivative (sP (n + 2)) =
        sP (n + 1) + X * derivative (sP (n + 1)) - derivative (sP n) := by
      rw [hS2, derivative_sub, derivative_mul, derivative_X, one_mul]
    have hDD2 : derivative (derivative (sP (n + 2))) =
        2 * derivative (sP (n + 1)) + X * derivative (derivative (sP (n + 1))) -
          derivative (derivative (sP n)) := by
      rw [hD2, derivative_sub, derivative_add, derivative_mul, derivative_X, one_mul]
      ring
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_ofNat,
      map_one, map_natCast] at hO0 hO1 hF0 ⊢
    linear_combination (X ^ 2 - 4) * hDD2 + 3 * X * hD2 -
      ((n : ℝ[X]) + 2) * ((n : ℝ[X]) + 4) * hS2 + X * hO1 - hO0 + 2 * hF0

/-- The combination that the sums over the indices of the far site read:
`2 (n + 2) S_{n+2} + 4 S_{n+1}' = X² S_{n+1}' + (n + 3) X S_{n+1}`. -/
theorem sP_far_identity (n : ℕ) :
    C (2 * ((n : ℝ) + 2)) * sP (n + 2) + C 4 * derivative (sP (n + 1)) =
      X * (X * derivative (sP (n + 1))) + C ((n : ℝ) + 3) * (X * sP (n + 1)) := by
  have hF0 := sP_first_order n
  have hx := X_mul_sP_succ n
  simp only [map_add, map_mul, map_ofNat, map_one, map_natCast] at hF0 ⊢
  linear_combination (-1 : ℝ[X]) * hF0 - (2 * (n : ℝ[X]) + 4) * hx

/-- The combination that the integrals with one member at `g` read, with `R = X S_{n+1}'`:
`2 (n + 2)(n + 4) S_{n+2} + 4 R' + 4 (n + 3) S_{n+1}' =
3 X R + X² R' + 3 (n + 3) X S_{n+1} + (n + 3) X² S_{n+1}'`. -/
theorem sP_near_identity (n : ℕ) :
    C (2 * ((n : ℝ) + 2) * ((n : ℝ) + 4)) * sP (n + 2) +
          C 4 * derivative (X * derivative (sP (n + 1))) +
        C (4 * ((n : ℝ) + 3)) * derivative (sP (n + 1)) =
      C 3 * (X * (X * derivative (sP (n + 1)))) +
          X * (X * derivative (X * derivative (sP (n + 1)))) +
        C (3 * ((n : ℝ) + 3)) * (X * sP (n + 1)) +
          C ((n : ℝ) + 3) * (X * (X * derivative (sP (n + 1)))) := by
  have hF0 := sP_first_order n
  have hO1 := sP_second_order (n + 1)
  have hx := X_mul_sP_succ n
  have hR : derivative (X * derivative (sP (n + 1))) =
      derivative (sP (n + 1)) + X * derivative (derivative (sP (n + 1))) := by
    rw [derivative_mul, derivative_X, one_mul]
  rw [hR]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one,
    map_natCast] at hF0 hO1 ⊢
  linear_combination (-(2 * ((n : ℝ[X]) + 2) * ((n : ℝ[X]) + 4))) * hx -
    ((n : ℝ[X]) + 4) * hF0 - X * hO1

/-! ## Section 2. The characters of two spins at two translates -/

/-- For two continuous unitary representations of SU(2) with no intertwiner, the Haar mean of
the character of the first at a translate times the conjugate of the character of the second at
a translate is zero. -/
theorem integral_char_translate_mul_conj_char_translate {d₁ d₂ : ℕ}
    (R : ContUnitaryRep SU2Group d₁) (S : ContUnitaryRep SU2Group d₂)
    (hno : ∀ N : Matrix (Fin d₁) (Fin d₂) ℂ, (∀ h : SU2Group, R.ρ h * N = N * S.ρ h) → N = 0)
    (a b : SU2Group) :
    ∫ g, R.char (g * a) * conj (S.char (g * b)) ∂μH = 0 := by
  have hexpand : ∀ g : SU2Group, R.char (g * a) * conj (S.char (g * b)) =
      ∑ i : Fin d₁, ∑ j : Fin d₁, ∑ k : Fin d₂, ∑ l : Fin d₂,
        (R.ρ g i j * conj (S.ρ g k l)) * (R.ρ a j i * conj (S.ρ b l k)) := by
    intro g
    simp only [ContUnitaryRep.char, R.ρ_mul g a, S.ρ_mul g b, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  have hint4 : ∀ (i j : Fin d₁) (k l : Fin d₂), Integrable
      (fun g : SU2Group ↦ (R.ρ g i j * conj (S.ρ g k l)) * (R.ρ a j i * conj (S.ρ b l k)))
      μH := fun i j k l ↦
    (continuous_integrable_probHaar
      ((R.ρ_cont i j).mul (Complex.continuous_conj.comp (S.ρ_cont k l)))).mul_const _
  have hint3 : ∀ (i j : Fin d₁) (k : Fin d₂), Integrable
      (fun g : SU2Group ↦ ∑ l : Fin d₂,
        (R.ρ g i j * conj (S.ρ g k l)) * (R.ρ a j i * conj (S.ρ b l k))) μH :=
    fun i j k ↦ integrable_finsetSum _ fun l _ ↦ hint4 i j k l
  have hint2 : ∀ i j : Fin d₁, Integrable
      (fun g : SU2Group ↦ ∑ k : Fin d₂, ∑ l : Fin d₂,
        (R.ρ g i j * conj (S.ρ g k l)) * (R.ρ a j i * conj (S.ρ b l k))) μH :=
    fun i j ↦ integrable_finsetSum _ fun k _ ↦ hint3 i j k
  have hint1 : ∀ i : Fin d₁, Integrable
      (fun g : SU2Group ↦ ∑ j : Fin d₁, ∑ k : Fin d₂, ∑ l : Fin d₂,
        (R.ρ g i j * conj (S.ρ g k l)) * (R.ρ a j i * conj (S.ρ b l k))) μH :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hint2 i j
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint1 i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hint2 i j)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hint3 i j k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun l _ ↦ hint4 i j k l)]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, schur_matrix_coeff_orthog R S hno i j k l, zero_mul]

/-- **The characters of two different spins at two translates are orthogonal.** -/
theorem integral_spinChar_translates_of_ne {m n : ℕ} (hmn : m ≠ n) (a b : SU2Group) :
    ∫ x, spinChar m (x * a) * spinChar n (x * b) ∂μH = 0 := by
  have hno : ∀ N : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ,
      (∀ h : SU2Group, (spinRep m).ρ h * N = N * (spinRep n).ρ h) → N = 0 := fun N hN ↦
    Aperanton.PeterWeylSU2.schur_intertwiner_zero (Aperanton.PeterWeylSU2.su2SpinRep m)
      (Aperanton.PeterWeylSU2.su2SpinRep n)
      (Aperanton.PeterWeylSU2.su2SpinRep_isSubspaceIrreducible m)
      (Aperanton.PeterWeylSU2.su2SpinRep_isSubspaceIrreducible n)
      (Aperanton.PeterWeylSU2.not_isEquivRep_of_ne_dim _ _ (by omega)) N hN
  have h := integral_char_translate_mul_conj_char_translate (spinRep m) (spinRep n) hno a b
  simp only [spinRep_char, Complex.conj_ofReal] at h
  have h2 : ∫ g, ((spinChar m (g * a) * spinChar n (g * b) : ℝ) : ℂ) ∂μH = 0 := by
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change ((spinChar m (g * a) * spinChar n (g * b) : ℝ) : ℂ) =
      ((spinChar m (g * a) : ℝ) : ℂ) * ((spinChar n (g * b) : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

/-- The Haar mean of the character at a translate times the polynomial of a spin from one at
another translate is zero. -/
theorem integral_half_mul_sP_translate (j : ℕ) (A Z : SU2Group) :
    ∫ x, χ (x * A) * (sP (j + 2)).eval (χ (x * Z)) ∂μH = 0 := by
  have h := integral_spinChar_translates_of_ne (m := 1) (n := j + 2) (by omega) A Z
  have e : (fun x : SU2Group ↦ χ (x * A) * (sP (j + 2)).eval (χ (x * Z))) =
      fun x ↦ spinChar 1 (x * A) * spinChar (j + 2) (x * Z) := by
    funext x
    rw [spinChar_one, eval_sP]
  rw [e]
  exact h

/-- **A bond that ends at a site where one index carries a spin from one and the other indices
are constants**: the integral is zero. -/
theorem TP_eq_zero_of_spin_at_end {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {c : Site3D M} {g : ι} (hg : g ∈ atF src dst B c) (j : ℕ)
    (hPg : P g = sP (j + 2))
    (hc : ∀ i ∈ (atF src dst B c).erase g, ∃ k : ℝ, P i = C k) {a : Site3D M}
    (hca : c ≠ a) (W0 : SU2Group) : TP P src dst W B a c W0 = 0 := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a c W0 * polyF P src dst W B τ :=
    (continuous_bondF a c W0).mul (continuous_polyF P src dst W B)
  have h0 : TP P src dst W B a c W0 =
      ∫ τ, (∫ x, bondF (Function.update τ c x) a c W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_site c c0
  have hin : ∀ τ : Site3D M → SU2Group,
      ∫ x, bondF (Function.update τ c x) a c W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH = 0 := by
    intro τ
    obtain ⟨Z, hZ⟩ : ∃ Z : ι → SU2Group, ∀ x : SU2Group,
        polyF P src dst W B (Function.update τ c x) =
          polyProd (atF src dst B c) Z P x *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i)) :=
      ⟨_, fun x ↦ polyF_update P src dst W hne c τ x⟩
    have e1 : ∀ x : SU2Group, polyProd (atF src dst B c) Z P x =
        (sP (j + 2)).eval (χ (x * Z g)) *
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
    have e2 : (fun x : SU2Group ↦ bondF (Function.update τ c x) a c W0 *
        polyF P src dst W B (Function.update τ c x)) =
        fun x ↦ (χ (x * (W0⁻¹ * (τ a)⁻¹ * W0)) * (sP (j + 2)).eval (χ (x * Z g))) *
          ((∏ i ∈ (atF src dst B c).erase g, (P i).eval 0) *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i))) := by
      funext x
      rw [bondF_update_end hca τ W0 x, hZ x, e1 x]
      ring
    rw [e2, integral_mul_const, integral_half_mul_sP_translate j _ (Z g), zero_mul]
  have e3 : (fun τ : Site3D M → SU2Group ↦
      ∫ x, bondF (Function.update τ c x) a c W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH) = fun _ ↦ (0 : ℝ) := funext hin
  rw [h0, e3, integral_zero]

/-! ## Section 3. The rules at the two ends of an index, for every member -/

/-- **The rule at the far site of `g`, for the bond along `g` with a member `Q` at `g`.** -/
theorem far_end_rule {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) (Q : ℝ[X]) :
    3 * PP (Function.update P g (X * Q)) src dst W B +
          PP (Function.update P g (X * (X * derivative Q))) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g (X * Q)) i (X * derivative (P i)))
            src dst W B =
      4 * PP (Function.update P g (derivative Q)) src dst W B +
        2 * ∑ i ∈ (atF src dst B (dst g)).erase g, farM Q P src dst W B g i := by
  have hsd : src g ≠ dst g := hne g hg
  have hds : dst g ≠ src g := fun h ↦ hsd h.symm
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have h := TP_open (Function.update P g Q) src dst W hne hds (W g)
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have eg1 : Function.update (Function.update P g Q) g
      (X * derivative ((Function.update P g Q) g)) =
      Function.update P g (X * derivative Q) := by
    rw [Function.update_self, Function.update_idem]
  have eg2 : Function.update (Function.update P g Q) g
      (derivative ((Function.update P g Q) g)) = Function.update P g (derivative Q) := by
    rw [Function.update_self, Function.update_idem]
  have eo : othF src dst (dst g) g = src g := othF_far src dst hsd
  have eh : W g * holF src W (dst g) g = 1 := by
    rw [holF_far src W hsd]
    exact mul_inv_cancel (W g)
  have hT : TP (Function.update P g Q) src dst W B (src g) (dst g) (W g) =
      PP (Function.update P g (X * Q)) src dst W B :=
    (PP_update_X_mul P src dst W hg Q).symm
  have hgL : TP (Function.update P g (X * derivative Q)) src dst W B (src g) (dst g) (W g) =
      PP (Function.update P g (X * (X * derivative Q))) src dst W B :=
    (PP_update_X_mul P src dst W hg (X * derivative Q)).symm
  have hgR : TP (Function.update P g (derivative Q)) src dst W B (src g) (src g) 1 =
      2 * PP (Function.update P g (derivative Q)) src dst W B :=
    TP_self_one _ src dst W B (src g)
  rw [eg1, eg2, eo, eh, hgL, hgR, hT] at h
  have hL : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g Q) i
          (X * derivative ((Function.update P g Q) i))) src dst W B (src g) (dst g) (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (X * Q)) i (X * derivative (P i)))
          src dst W B := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hgi : g ≠ i := fun h ↦ hig h.symm
    rw [Function.update_of_ne hig, Function.update_comm hgi,
      ← PP_update_X_mul (Function.update P i (X * derivative (P i))) src dst W hg Q,
      Function.update_comm hig]
  have hR : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g Q) i
          (derivative ((Function.update P g Q) i))) src dst W B (src g)
          (othF src dst (dst g) i) (W g * holF src W (dst g) i) =
      ∑ i ∈ (atF src dst B (dst g)).erase g, farM Q P src dst W B g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    unfold farM
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hL, hR] at h
  linarith

/-- **The rule at the base of `g`**, for the bond that has left the far site along `i`, with a
member `Q` at `g`. -/
theorem base_end_rule {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    (Q : ℝ[X]) :
    3 * farM Q P src dst W B g i + farM (X * derivative Q) P src dst W B g i +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update (Function.update (Function.update P g Q) i
              (derivative (P i))) j (X * derivative (P j))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      2 * PP (Function.update (Function.update P g (derivative Q)) i (X * derivative (P i)))
          src dst W B +
        2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoM Q P src dst W B g i j := by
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
      F = Function.update (Function.update P g Q) i (derivative (P i)) := ⟨_, rfl⟩
  have hFg : F g = Q := by
    rw [hF, Function.update_of_ne hgi, Function.update_self]
  have hFj : ∀ j ∈ (atF src dst B (src g)).erase g, F j = P j := by
    intro j hj
    rw [hF, Function.update_of_ne (hjne j hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have eFR : ∀ R : ℝ[X], Function.update F g R =
      Function.update (Function.update P g R) i (derivative (P i)) := by
    intro R
    rw [hF, Function.update_comm hig, Function.update_idem]
  have hsym : ∀ R : ℝ[X], farM R P src dst W B g i =
      TP (Function.update (Function.update P g R) i (derivative (P i))) src dst W B
        (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    intro R
    unfold farM
    exact TP_symm _ src dst W B _ _ _
  have eo : othF src dst (src g) g = dst g := othF_base src dst rfl
  have ehb : holF src W (src g) g = W g := holF_base src W rfl
  have eh : (W g * holF src W (dst g) i)⁻¹ * W g = (holF src W (dst g) i)⁻¹ := by
    rw [mul_inv_rev, inv_mul_cancel_right]
  have hA := TP_back (Function.update P g (derivative Q)) src dst W hiB hat (derivative (P i))
  have h := TP_open F src dst W hne hu ((W g * holF src W (dst g) i)⁻¹)
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have h3 : TP F src dst W B (othF src dst (dst g) i) (src g)
      (W g * holF src W (dst g) i)⁻¹ = farM Q P src dst W B g i := by
    rw [hsym Q, hF]
  have hgL : TP (Function.update F g (X * derivative (F g))) src dst W B
      (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      farM (X * derivative Q) P src dst W B g i := by
    rw [hFg, eFR, ← hsym]
  have hgR : TP (Function.update F g (derivative (F g))) src dst W B
      (othF src dst (dst g) i) (othF src dst (src g) g)
      ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) g) =
      PP (Function.update (Function.update P g (derivative Q)) i (X * derivative (P i)))
        src dst W B := by
    rw [hFg, eFR, eo, ehb, eh, hA]
  have hL : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update F j (X * derivative (F j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g Q) i
            (derivative (P i))) j (X * derivative (P j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hFj j hj, hF]
  have hR : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update F j (derivative (F j))) src dst W B
          (othF src dst (dst g) i) (othF src dst (src g) j)
          ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j) =
      ∑ j ∈ (atF src dst B (src g)).erase g, twoM Q P src dst W B g i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    unfold twoM
    rw [hFj j hj, hF]
  rw [hgL, hgR, hL, hR, h3] at h
  linarith

/-- The sum over the indices of the far site of `PP` with a member at `g` and `X (P i)'` at
`i` is additive in the member. -/
theorem sum_far_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {g : ι}
    (hg : g ∈ B) (A₁ A₂ : ℝ[X]) :
    ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (A₁ + A₂)) i (X * derivative (P i)))
          src dst W B =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g A₁) i (X * derivative (P i)))
            src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g A₂) i (X * derivative (P i)))
            src dst W B := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hgi : g ≠ i := fun h ↦ Finset.ne_of_mem_erase hi h.symm
  rw [Function.update_comm hgi (A₁ + A₂) (X * derivative (P i)) P,
    Function.update_comm hgi A₁ (X * derivative (P i)) P,
    Function.update_comm hgi A₂ (X * derivative (P i)) P]
  exact PP_update_add (Function.update P i (X * derivative (P i))) src dst W hg A₁ A₂

/-- The same sum takes a constant factor of the member out. -/
theorem sum_far_smul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {g : ι}
    (hg : g ∈ B) (k : ℝ) (A : ℝ[X]) :
    ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (C k * A)) i (X * derivative (P i)))
          src dst W B =
      k * ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g A) i (X * derivative (P i))) src dst W B := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hgi : g ≠ i := fun h ↦ Finset.ne_of_mem_erase hi h.symm
  rw [Function.update_comm hgi (C k * A) (X * derivative (P i)) P,
    Function.update_comm hgi A (X * derivative (P i)) P]
  exact PP_update_smul (Function.update P i (X * derivative (P i))) src dst W hg k A

/-! ## Section 4. The identity of the two ends -/

/-- **THE IDENTITY OF THE TWO ENDS FOR EVERY SPIN.** The integrals with a lower spin at `g` and
no bond have left it. -/
theorem two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g)) (n : ℕ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 4) * PP (Function.update P g (sP (n + 2))) src dst W B +
          ((n : ℝ) + 2) * ∑ i ∈ (atF src dst B (dst g)).erase g,
            PP (Function.update (Function.update P g (sP (n + 2))) i (X * derivative (P i)))
              src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update (Function.update (Function.update P g (sP (n + 1))) i
              (derivative (P i))) j (X * derivative (P j))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      (n : ℝ) * ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP (n + 1)) P src dst W B g i +
        2 * ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          twoM (sP (n + 1)) P src dst W B g i j := by
  have h1 := far_end_rule P src dst W hne hg (sP (n + 1))
  have h2 := far_end_rule P src dst W hne hg (X * derivative (sP (n + 1)))
  have h3 : ∑ i ∈ (atF src dst B (dst g)).erase g,
        (3 * farM (sP (n + 1)) P src dst W B g i +
            farM (X * derivative (sP (n + 1))) P src dst W B g i +
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update (Function.update (Function.update P g (sP (n + 1))) i
                (derivative (P i))) j (X * derivative (P j))) src dst W B
              (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (2 * PP (Function.update (Function.update P g (derivative (sP (n + 1)))) i
              (X * derivative (P i))) src dst W B +
          2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoM (sP (n + 1)) P src dst W B g i j) :=
    Finset.sum_congr rfl fun i hi ↦
      base_end_rule P src dst W hne hg hi (hB i hi) (sP (n + 1))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have ha := congrArg (fun A : ℝ[X] ↦ ∑ i ∈ (atF src dst B (dst g)).erase g,
    PP (Function.update (Function.update P g A) i (X * derivative (P i))) src dst W B)
    (sP_far_identity n)
  simp only [sum_far_add P src dst W hg, sum_far_smul P src dst W hg] at ha
  have hp := congrArg (fun A : ℝ[X] ↦ PP (Function.update P g A) src dst W B)
    (sP_near_identity n)
  simp only [PP_update_add P src dst W hg, PP_update_smul P src dst W hg] at hp
  linear_combination (1 / 2 : ℝ) * hp + (1 / 2 : ℝ) * ha + h3 + (1 / 2 : ℝ) * h2 +
    (((n : ℝ) + 3) / 2) * h1

/-! ## Section 5. One line at the far site, and one line at the base -/

/-- **One line at the far site.** The integral with a spin from one half at `g` is at most the
sum of the integrals with `P i − s i` at an index of the far site. -/
theorem PP_le_sum_parts_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) (k : ℕ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i))) :
    PP (Function.update P g (sP (k + 1))) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP (k + 1))) i (P i - C (s i)))
          src dst W B := by
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hSB : (atF src dst B (dst g)).erase g ⊆ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hP3 : ∀ i ∈ B, SNN ((Function.update P g (sP (k + 1))) i) :=
    snn_update hP g (SNN.sP_mem (k + 1))
  have hPi : ∀ i ∈ (atF src dst B (dst g)).erase g,
      (Function.update P g (sP (k + 1))) i = P i :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hq3 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN ((Function.update P g (sP (k + 1))) i - C (s i)) := by
    intro i hi
    rw [hPi i hi]
    exact hq i hi
  have hL := TP_le_const_add_sum_parts src dst W (src g) (src g) 1 s hs
    ((atF src dst B (dst g)).erase g) hSB (Function.update P g (sP (k + 1))) hP3 hq3
  simp only [TP_self_one] at hL
  have hzero : PP (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g (sP (k + 1))) i) src dst W B = 0 := by
    refine PP_eq_zero_of_alone _ src dst W hne hgat k ?_ ?_
    · have hgS : g ∉ (atF src dst B (dst g)).erase g := Finset.notMem_erase g _
      have e : (if g ∈ (atF src dst B (dst g)).erase g then C (s g)
          else (Function.update P g (sP (k + 1))) g) = sP (k + 1) := by
        rw [ite_eq_right hgS, Function.update_self]
      exact e
    · intro i hi
      exact ⟨s i, ite_eq_left hi⟩
  have hcongr : ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP (k + 1))) i
          ((Function.update P g (sP (k + 1))) i - C (s i))) src dst W B =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP (k + 1))) i (P i - C (s i)))
          src dst W B :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hPi i hi]
  rw [hzero, ← Finset.mul_sum, hcongr] at hL
  linarith

/-- **One line at the far site, with `X (P i)'`.** -/
theorem PP_le_sum_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) (k : ℕ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)))) :
    PP (Function.update P g (sP (k + 1))) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP (k + 1))) i (X * derivative (P i)))
          src dst W B := by
  have h := PP_le_sum_parts_far P src dst W hne hP hg k s hs hq
  have hSB : (atF src dst B (dst g)).erase g ⊆ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hP3 : ∀ i ∈ B, SNN ((Function.update P g (sP (k + 1))) i) :=
    snn_update hP g (SNN.sP_mem (k + 1))
  have hmono : ∀ i ∈ (atF src dst B (dst g)).erase g,
      PP (Function.update (Function.update P g (sP (k + 1))) i (P i - C (s i)))
          src dst W B ≤
        PP (Function.update (Function.update P g (sP (k + 1))) i (X * derivative (P i)))
          src dst W B :=
    fun i hi ↦ PP_update_mono (Function.update P g (sP (k + 1))) src dst W hP3 (hSB hi)
      (hx i hi)
  have hsum := Finset.sum_le_sum hmono
  linarith

/-- **One line at the base among the indices other than `g`.** The bond that has left the far
site along `i`, with a spin from one at `g`, is at most the sum of the integrals with
`P j − s j` at an index `j ≠ g` of the base. -/
theorem farM_le_sum_parts_base {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    {n : ℕ} (hn : 1 ≤ n) (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) :
    farM (sP (n + 1)) P src dst W B g i ≤
      ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g (sP (n + 1))) i
            (derivative (P i))) j (P j - C (s j))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
  have hig : i ≠ g := Finset.ne_of_mem_erase hi
  have hgi : g ≠ i := fun h ↦ hig h.symm
  have hiat : i ∈ atF src dst B (dst g) := Finset.mem_of_mem_erase hi
  have hiB : i ∈ B := (Finset.mem_filter.mp hiat).1
  have hu : src g ≠ othF src dst (dst g) i := othF_not_at src dst hia
  have hgat : g ∈ atF src dst B (src g) := Finset.mem_filter.mpr ⟨hg, Or.inl rfl⟩
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hgS : g ∉ (atF src dst B (src g)).erase g := Finset.notMem_erase g _
  have hiS : i ∉ (atF src dst B (src g)).erase g := fun h ↦
    hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ[X],
      F = Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)) := ⟨_, rfl⟩
  have hsymP : farM (sP (n + 1)) P src dst W B g i =
      TP F src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    unfold farM
    rw [hF]
    exact TP_symm _ src dst W B _ _ _
  have hFsnn : ∀ k ∈ B, SNN (F k) := by
    rw [hF]
    exact snn_update (snn_update hP g (SNN.sP_mem (n + 1))) i (hP i hiB).deriv_mem
  have hFg : F g = sP (n + 1) := by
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
  have hFcg : Fc g = sP (n - 1 + 2) := by
    have e : n - 1 + 2 = n + 1 := by omega
    rw [hFc, e]
    exact (ite_eq_right hgS).trans hFg
  have hz : TP Fc src dst W B (othF src dst (dst g) i) (src g)
      (W g * holF src W (dst g) i)⁻¹ = 0 :=
    TP_eq_zero_of_spin_at_end Fc src dst W hne hgat (n - 1) hFcg
      (fun j hj ↦ ⟨s j, hFcS j hj⟩) hu _
  have hcongr : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update F j (F j - C (s j))) src dst W B (othF src dst (dst g) i) (src g)
          (W g * holF src W (dst g) i)⁻¹ =
      ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update F j (P j - C (s j))) src dst W B (othF src dst (dst g) i) (src g)
          (W g * holF src W (dst g) i)⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hFj j hj]
  rw [hz, hcongr] at hL
  rw [hsymP]
  subst hF
  linarith

/-! ## Section 6. The start with the lowered net arrivals at the base -/

/-- The lowered net arrivals at the base through the indices other than `g`, of the bond that
has left the far site along `i`, are at least twice the bonds gone on, less the bonds with
`X (P j)'`, plus `1 − θ` times the bond itself. -/
theorem sum_lowArr_base_ge {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    {n : ℕ} (hn : 1 ≤ n) (s μ : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * (P j - C (s j)) - C (μ j) * X)) :
    2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoM (sP (n + 1)) P src dst W B g i j -
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update (Function.update (Function.update P g (sP (n + 1))) i
                (derivative (P i))) j (X * derivative (P j))) src dst W B
              (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ +
        (1 - θ) * farM (sP (n + 1)) P src dst W B g i ≤
      ∑ j ∈ (atF src dst B (src g)).erase g,
        lowArr (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
          src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹
          s μ j := by
  have hiB : i ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hjne : ∀ j ∈ (atF src dst B (src g)).erase g, j ≠ i := by
    intro j hj h
    rw [h] at hj
    exact hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
  have hpart := farM_le_sum_parts_base P src dst W hne hP hg hi hia hn s hs hq
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ[X],
      F = Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)) := ⟨_, rfl⟩
  rw [← hF] at hpart ⊢
  have hFsnn : ∀ k ∈ B, SNN (F k) := by
    rw [hF]
    exact snn_update (snn_update hP g (SNN.sP_mem (n + 1))) i (hP i hiB).deriv_mem
  have hFj : ∀ j ∈ (atF src dst B (src g)).erase g, F j = P j := by
    intro j hj
    rw [hF, Function.update_of_ne (hjne j hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hterm : ∀ j ∈ (atF src dst B (src g)).erase g,
      2 * twoM (sP (n + 1)) P src dst W B g i j -
            TP (Function.update F j (X * derivative (P j))) src dst W B
              (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ +
          (1 - θ) * TP (Function.update F j (P j - C (s j))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ ≤
        lowArr F src dst W B (othF src dst (dst g) i) (src g)
          (W g * holF src W (dst g) i)⁻¹ s μ j := by
    intro j hj
    have hjB : j ∈ B := hSB hj
    have hlow := lowered_part_le F src dst W hFsnn hjB (P j - C (s j)) (μ j) (hθ j hj)
      (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹
    have he := lowArr_eq F src dst W hjB (othF src dst (dst g) i) (src g)
      (W g * holF src W (dst g) i)⁻¹ s μ
    rw [hFj j hj, TP_update_sub F src dst W hjB (X * derivative (P j))
      (P j - C (s j) - C (μ j) * X)] at he
    have etw : twoM (sP (n + 1)) P src dst W B g i j =
        TP (Function.update F j (derivative (P j))) src dst W B (othF src dst (dst g) i)
          (othF src dst (src g) j)
          ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j) := by
      unfold twoM
      rw [hF]
    rw [etw, he]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpart h1θ
  linarith

/-- **THE START, with the sum over the indices of the far site kept.** -/
theorem lowered_two_ends_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    {n : ℕ} (hn : 1 ≤ n) (s μ : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * (P j - C (s j)) - C (μ j) * X)) :
    ((n : ℝ) + 2) * ((n : ℝ) + 4) * PP (Function.update P g (sP (n + 2))) src dst W B +
        ((n : ℝ) + 2) * ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g (sP (n + 2))) i (X * derivative (P i)))
            src dst W B ≤
      ((n : ℝ) - 1 + θ) *
          ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP (n + 1)) P src dst W B g i +
        ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          lowArr (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
            src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹
            s μ j := by
  have hid := two_ends P src dst W hne hg hB n
  have hb := Finset.sum_le_sum (s := (atF src dst B (dst g)).erase g) fun i hi ↦
    sum_lowArr_base_ge P src dst W hne hP hg hi (hB i hi) hn s μ hs hqa hθ1 hθ
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hb
  linarith

/-- **THE START. For a spin from three halves at `g`, with one line at the far site.** -/
theorem lowered_two_ends_start_one_line {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    {n : ℕ} (hn : 1 ≤ n) (s μ : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hqf : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hxf : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * (P j - C (s j)) - C (μ j) * X)) :
    ((n : ℝ) + 2) * ((n : ℝ) + 5) * PP (Function.update P g (sP (n + 2))) src dst W B ≤
      ((n : ℝ) - 1 + θ) *
          ∑ i ∈ (atF src dst B (dst g)).erase g, farM (sP (n + 1)) P src dst W B g i +
        ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          lowArr (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
            src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹
            s μ j := by
  have h := lowered_two_ends_start P src dst W hne hP hg hB hn s μ hs hqa hθ1 hθ
  have hline : PP (Function.update P g (sP (n + 2))) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP (n + 2))) i (X * derivative (P i)))
          src dst W B :=
    PP_le_sum_far P src dst W hne hP hg (n + 1) s hs hqf hxf
  have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hline hn2
  linarith

/-! ## Section 7. The links of the slice -/

/-- **THE START FOR THE LINKS OF THE SLICE, at every field.** For a link `g`, a spin from three
halves at `g` (`1 ≤ n`, the member `S_{n+2}`), and `θ ≤ 1`:
`(n + 2)(n + 5) · linkPP[S_{n+2} at g] ≤ (n − 1 + θ) · Σ_i linkTP[S_{n+1} at g, (P i)' at i;
the walk from the other site of i through i and g to the base] + Σ_i Σ_j linkLow_j`. -/
theorem linkPP_spin_two_ends_low {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    {n : ℕ} (hn : 1 ≤ n) (s μ : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hqf : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hxf : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (C θ * (P j - C (s j)) - C (μ j) * X))
    (V : Link3D M → SU2Group) :
    ((n : ℝ) + 2) * ((n : ℝ) + 5) * linkPP (Function.update P g (sP (n + 2))) V ≤
      ((n : ℝ) - 1 + θ) * ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkTP (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) V +
        ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
          linkLow (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) s μ j V := by
  have h := lowered_two_ends_start_one_line P (fun e : Link3D M ↦ e.1) far V
    (B := Finset.univ) (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hB
    hn s μ hs hqf hxf hqa hθ1 hθ
  have eF : ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkTP (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        farM (sP (n + 1)) P (fun e : Link3D M ↦ e.1) far V Finset.univ g i :=
    Finset.sum_congr rfl fun i _ ↦ by
      unfold linkTP farM
      rw [walkVal_farWalk]
      exact (TP_symm _ _ _ _ _ _ _ _).symm
  have eL : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkLow (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s μ j V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        lowArr (Function.update (Function.update P g (sP (n + 1))) i (derivative (P i)))
          (fun e : Link3D M ↦ e.1) far V Finset.univ (oth (far g) i) g.1
          (V g * holL V (far g) i)⁻¹ s μ j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← lowArr_link, walkVal_farWalk]
  unfold linkPP
  rw [eF, eL]
  exact h

end

end Aperanton.EverySpinByItsTwoEnds4D
