/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TimeFollowsFromSpace4D

/-!
# The two-sheet reading of one side of a cut whose frame is free, from the ways of its flux

Namespace `Aperanton.TwoSheetReadingOfOneSideOfACutWhoseFrameIsFreeFromTheWaysOfItsFlux`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Of the module `TimeFollowsFromSpace4D`: the ways `Side d κ` of one side of a cut, the chance
`chance` of a kind of flux, the hypotheses `FrameIsFree` and `DifferInKind`, the parts `part_` of
an eigenvector with `sum_part` and `sum_ways`, and the bound `way_at_most`; the eigenvalues of a
Hermitian matrix of Mathlib.

## What it proves

1. `sum_sq_eigenvalues_le`: THE TWO-SHEET FORM OF WHAT AN EDGE HIDES. For a positive semidefinite
   matrix `ρ` on the ways of one side of a cut whose frame is free, with irreducible turns, kinds
   that differ in kind and at least one way for every flux: the sum of the squares of the
   eigenvalues of `ρ` is at most `∑ J, chance ρ J ^ 2 / ∏ l, d J l`.
2. `sum_sq_eigenvalues_le_sum_chance_div`: with the trace one it is at most
   `∑ J, chance ρ J / ∏ l, d J l`, the mean of one over the number of the ways.
3. `sum_sq_eigenvalues_le_sum_sq_chance_of_one_way`: where `d J l = 1` for every kind and every
   cut link the bound is `∑ J, chance ρ J ^ 2`.
4. `sum_sq_eigenvalues_le_inv_of_ways_ge`, `log_le_neg_log_sum_sq_eigenvalues`: with the trace
   one, if every kind that has a chance has at least `D` ways, the sum of the squares is at most
   `1 / D`, and `log D ≤ -log (∑ i, λ i ^ 2)`.

## The row

`edge_hides_the_flux` of the module `TimeFollowsFromSpace4D` bounds the entropy of the side from
below by `∑ J, chance ρ J * ∑ l, log (d J l)`. The swap defect of the library is a reading on two
sheets, `-log` of a sum of squares of normalised levels. Here the bound of the edge is in that
form: `-log (∑ i, λ i ^ 2) ≥ -log (∑ J, chance ρ J ^ 2 / ∏ l, d J l)`.

## The constants

For one cut link and the kinds `no flux` (one way) and `flux of spin one half` (two ways) with
the chances `1 - q` and `q`: the bound of statement 1 is `(1 - q) ^ 2 + q ^ 2 / 2`; at `q = 1` it
is `1 / 2` and the reading on two sheets is at least `log 2 = 0.693`; at `q = 1 / 2` it is `3 / 8`
and the reading is at least `0.981`, of which `log 2 = 0.693` is the share of the kinds alone
(statement 3) and `0.288` the share of the ways. With `n` cut links that each carry flux of two
ways for certain, `D = 2 ^ n` and the reading is at least `n log 2`.

## The controls

Where every `d J l` is `1` statement 3 holds the chances of the kinds and no more: for flux with
one way to point the ways add nothing to the bound. The hypothesis `0 < d J l` is used where the
bound of `way_at_most` is divided by the number of the ways. Statement 4 asks `D` ways of the
kinds that have a chance, not of every kind.

## The field it works towards

The cold boxes at unbounded couplings, `UnboundedCold` of the module `UnboundedColdCouplings4D`
for the reading `swapDefect4D`, a reading on two sheets: this module puts the bound of an edge in
the form of such a reading, for one side of a cut. It names no lattice measure and no box.

## The proofs

Statement 1: the sum over the kinds of the parts of an eigenvector is one (`sum_part`); for each
kind `λ i * part * ways ≤ chance * part` (`way_at_most`), which is multiplied by `λ i ≥ 0` and
summed with `∑ i, λ i * part = chance` (`sum_ways`). Statement 2: a chance is at most one.
Statement 4: `chance / ways ≤ chance / D`, and the sum of the chances is one; the sum of the
squares is positive since the sum of the eigenvalues is the trace.
-/

open Matrix BigOperators Aperanton.TimeFromSpace
open scoped ComplexOrder

namespace Aperanton.TwoSheetReadingOfOneSideOfACutWhoseFrameIsFreeFromTheWaysOfItsFlux

variable {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [Fintype L] [DecidableEq L]
  {𝒥 : Type*} [Fintype 𝒥] [DecidableEq 𝒥] {d : 𝒥 → L → ℕ} {κ : 𝒥 → Type*} [∀ J, Fintype (κ J)]
  [∀ J, DecidableEq (κ J)]

/-- **THE TWO-SHEET FORM OF WHAT AN EDGE HIDES.** For one side of a cut whose frame is free, with
irreducible turns, kinds that differ in kind and at least one way for every flux: the sum of the
squares of the eigenvalues is at most the sum over the kinds of the square of the chance of the
kind over the number of the ways its flux points. -/
theorem sum_sq_eigenvalues_le {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R) (hd : ∀ J l, 0 < d J l)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (free : FrameIsFree R ρ) :
    ∑ i, pos.isHermitian.eigenvalues i ^ 2 ≤
      ∑ J, chance ρ J ^ 2 / ((∏ l, d J l : ℕ) : ℝ) := by
  have hD : ∀ J, (0 : ℝ) < ((∏ l, d J l : ℕ) : ℝ) := fun J ↦
    Nat.cast_pos.mpr (Finset.prod_pos fun l _ ↦ hd J l)
  have hlam : ∀ i, 0 ≤ pos.isHermitian.eigenvalues i := fun i ↦ pos.eigenvalues_nonneg i
  calc ∑ i, pos.isHermitian.eigenvalues i ^ 2
      = ∑ i, ∑ J, pos.isHermitian.eigenvalues i ^ 2 * part_ pos.isHermitian i J :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, sum_part, mul_one]
    _ = ∑ J, ∑ i, pos.isHermitian.eigenvalues i ^ 2 * part_ pos.isHermitian i J :=
        Finset.sum_comm
    _ ≤ ∑ J, chance ρ J ^ 2 / ((∏ l, d J l : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun J _ ↦ ?_
        rw [le_div_iff₀ (hD J), Finset.sum_mul]
        calc ∑ i, pos.isHermitian.eigenvalues i ^ 2 * part_ pos.isHermitian i J *
              ((∏ l, d J l : ℕ) : ℝ)
            ≤ ∑ i, pos.isHermitian.eigenvalues i *
                (chance ρ J * part_ pos.isHermitian i J) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              calc pos.isHermitian.eigenvalues i ^ 2 * part_ pos.isHermitian i J *
                    ((∏ l, d J l : ℕ) : ℝ)
                  = pos.isHermitian.eigenvalues i *
                      (pos.isHermitian.eigenvalues i * part_ pos.isHermitian i J *
                        ((∏ l, d J l : ℕ) : ℝ)) := by ring
                _ ≤ pos.isHermitian.eigenvalues i *
                      (chance ρ J * part_ pos.isHermitian i J) :=
                    mul_le_mul_of_nonneg_left (way_at_most irr kinds pos free i J) (hlam i)
          _ = chance ρ J * ∑ i, pos.isHermitian.eigenvalues i * part_ pos.isHermitian i J := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = chance ρ J ^ 2 := by
              rw [sum_ways pos.isHermitian J]
              ring

/-- With the trace one: the sum of the squares of the eigenvalues is at most the mean, over the
kinds, of one over the number of the ways. -/
theorem sum_sq_eigenvalues_le_sum_chance_div {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R) (hd : ∀ J l, 0 < d J l)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (one : ρ.trace = 1)
    (free : FrameIsFree R ρ) :
    ∑ i, pos.isHermitian.eigenvalues i ^ 2 ≤ ∑ J, chance ρ J / ((∏ l, d J l : ℕ) : ℝ) := by
  refine (sum_sq_eigenvalues_le irr kinds hd pos free).trans (Finset.sum_le_sum fun J _ ↦ ?_)
  have h0 := chance_nonneg pos J
  have h1 : chance ρ J ≤ 1 :=
    calc chance ρ J ≤ ∑ K, chance ρ K :=
          Finset.single_le_sum (fun K _ ↦ chance_nonneg pos K) (Finset.mem_univ J)
      _ = 1 := sum_chance one
  have hD : (0 : ℝ) < ((∏ l, d J l : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun l _ ↦ hd J l)
  exact div_le_div_of_nonneg_right (by nlinarith) hD.le

/-- **WHERE EVERY FLUX HAS ONE WAY TO POINT.** If `d J l = 1` for every kind and every cut link,
the bound holds the chances of the kinds and nothing else. -/
theorem sum_sq_eigenvalues_le_sum_sq_chance_of_one_way {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R) (hone : ∀ J l, d J l = 1)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (free : FrameIsFree R ρ) :
    ∑ i, pos.isHermitian.eigenvalues i ^ 2 ≤ ∑ J, chance ρ J ^ 2 := by
  have h := sum_sq_eigenvalues_le irr kinds (fun J l ↦ by rw [hone J l]; exact Nat.one_pos) pos free
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun J _ ↦ ?_))
  rw [Finset.prod_congr rfl fun l _ ↦ hone J l, Finset.prod_const_one, Nat.cast_one, div_one]

/-- **EVERY WAY DIVIDES THE TWO SHEETS.** With the trace one: if every kind that has a chance has
at least `D` ways for its flux, the sum of the squares of the eigenvalues is at most `1 / D`. -/
theorem sum_sq_eigenvalues_le_inv_of_ways_ge {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R) (hd : ∀ J l, 0 < d J l)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (one : ρ.trace = 1)
    (free : FrameIsFree R ρ) {D : ℝ} (hD : 0 < D)
    (many : ∀ J, 0 < chance ρ J → D ≤ ((∏ l, d J l : ℕ) : ℝ)) :
    ∑ i, pos.isHermitian.eigenvalues i ^ 2 ≤ 1 / D := by
  refine (sum_sq_eigenvalues_le_sum_chance_div irr kinds hd pos one free).trans ?_
  calc ∑ J, chance ρ J / ((∏ l, d J l : ℕ) : ℝ) ≤ ∑ J, chance ρ J / D := by
        refine Finset.sum_le_sum fun J _ ↦ ?_
        rcases (chance_nonneg pos J).lt_or_eq with h | h
        · exact div_le_div_of_nonneg_left h.le hD (many J h)
        · rw [← h]
          simp
    _ = 1 / D := by rw [← Finset.sum_div, sum_chance one]

/-- **THE TWO-SHEET READING OF ONE SIDE IS AT LEAST THE LOGARITHM OF THE NUMBER OF THE WAYS.** With
the trace one: if every kind that has a chance has at least `D` ways for its flux, then
`log D ≤ -log (∑ i, λ i ^ 2)`, the eigenvalues `λ` of the side. -/
theorem log_le_neg_log_sum_sq_eigenvalues {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R) (hd : ∀ J l, 0 < d J l)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (one : ρ.trace = 1)
    (free : FrameIsFree R ρ) {D : ℝ} (hD : 0 < D)
    (many : ∀ J, 0 < chance ρ J → D ≤ ((∏ l, d J l : ℕ) : ℝ)) :
    Real.log D ≤ -Real.log (∑ i, pos.isHermitian.eigenvalues i ^ 2) := by
  have h := sum_sq_eigenvalues_le_inv_of_ways_ge irr kinds hd pos one free hD many
  have hpos : 0 < ∑ i, pos.isHermitian.eigenvalues i ^ 2 := by
    rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (pos.isHermitian.eigenvalues i)).lt_or_eq
      with h0 | h0
    · exact h0
    · exfalso
      have hz : ∀ i, pos.isHermitian.eigenvalues i = 0 := fun i ↦
        (pow_eq_zero_iff two_ne_zero).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            sq_nonneg (pos.isHermitian.eigenvalues j)).mp h0.symm i (Finset.mem_univ i))
      have ht := pos.isHermitian.trace_eq_sum_eigenvalues
      rw [one] at ht
      simp [hz] at ht
  have hl := Real.log_le_log hpos h
  rw [one_div, Real.log_inv] at hl
  linarith

end Aperanton.TwoSheetReadingOfOneSideOfACutWhoseFrameIsFreeFromTheWaysOfItsFlux
