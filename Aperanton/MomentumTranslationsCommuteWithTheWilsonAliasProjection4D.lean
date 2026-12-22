/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D

/-!
# Signed translations at the two Wilson resolutions

Use finite cyclic translations for the first and second harmonics. Projecting the fine
frequency to the parent by reduction commutes with both directions of translation.
-/
namespace Aperanton.MomentumTranslationsCommuteWithTheWilsonAliasProjection4D

open Finset Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D

set_option autoImplicit false
noncomputable section

def forward (N : ℕ) [NeZero N] (k : ℕ) : Fin N ≃ Fin N :=
  Equiv.addRight (⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩ : Fin N)

def move (N : ℕ) [NeZero N] (neg : Bool) (k : ℕ) :=
  if neg then (forward N k).symm else forward N k

def twist (N : ℕ) (neg : Bool) : ℂ :=
  if neg then star ((complexPhases N).e 2) else (complexPhases N).e 2

variable {N : ℕ} [NeZero N]

theorem forward_val (k : ℕ) (p : Fin N) :
    (forward N k p).val = (p.val + k) % N := by
  change (p + (⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩ : Fin N)).val = _
  rw [Fin.val_add]
  exact Nat.add_mod_mod _ _ _

theorem match_pos (k : ℕ) (q p : Fin N) :
    (p.val + k) % N = q.val % N ↔ q = move N false k p := by
  change _ ↔ q = forward N k p
  rw [Nat.mod_eq_of_lt q.isLt, Fin.ext_iff, forward_val, eq_comm]

theorem match_neg (k : ℕ) (q p : Fin N) :
    p.val % N = (q.val + k) % N ↔ q = move N true k p := by
  change _ ↔ q = (forward N k).symm p
  rw [Equiv.eq_symm_apply, Fin.ext_iff, forward_val, Nat.mod_eq_of_lt p.isLt, eq_comm]

theorem move_zero (neg : Bool) (p : Fin N) : move N neg 0 p = p := by
  have h (q : Fin N) : forward N 0 q = q := by
    rw [Fin.ext_iff, forward_val, Nat.add_zero, Nat.mod_eq_of_lt q.isLt]
  cases neg
  · exact h p
  · change (forward N 0).symm p = p
    rw [Equiv.symm_apply_eq, h]

def parentFreq (p : Fin (2 * N)) : Fin N := ⟨p.val % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem forward_parent (k : ℕ) (p : Fin (2 * N)) :
    parentFreq (forward (2 * N) k p) = forward N k (parentFreq p) := by
  apply Fin.ext
  rw [forward_val]
  change (forward (2 * N) k p).val % N = (p.val % N + k) % N
  rw [forward_val, Nat.mod_mod_of_dvd _ (dvd_mul_left N 2), Nat.mod_add_mod]

theorem move_parent (neg : Bool) (k : ℕ) (p : Fin (2 * N)) :
    parentFreq (move (2 * N) neg k p) = move N neg k (parentFreq p) := by
  cases neg
  · exact forward_parent k p
  · change parentFreq ((forward (2 * N) k).symm p) = (forward N k).symm (parentFreq p)
    rw [Equiv.eq_symm_apply, ← forward_parent, Equiv.apply_symm_apply]

theorem forward_phase (k : ℕ) (p : Fin N) :
    oddPhase N (forward N k p).val = oddPhase N p.val * (complexPhases N).e 2 ^ k := by
  have L := complexPhases_law N (NeZero.pos N)
  rw [forward_val, oddPhase, L.e_add, ← L.e_two_mul_mod, oddPhase, L.e_add,
    Nat.mul_add, L.e_add, L.e_mul 2 k]
  ring

theorem move_phase (neg : Bool) (k : ℕ) (p : Fin N) :
    oddPhase N (move N neg k p).val = oddPhase N p.val * twist N neg ^ k := by
  cases neg
  · exact forward_phase k p
  · let q := (forward N k).symm p
    have h : oddPhase N p.val = oddPhase N q.val * (complexPhases N).e 2 ^ k := by
      simpa only [q, Equiv.apply_symm_apply] using forward_phase k q
    have h1 : (complexPhases N).e 2 * star ((complexPhases N).e 2) = 1 :=
      (complexPhases_law N (NeZero.pos N)).e_cj 2
    change oddPhase N q.val = oddPhase N p.val * star ((complexPhases N).e 2) ^ k
    rw [h, mul_assoc, ← mul_pow, h1, one_pow, mul_one]

end
end Aperanton.MomentumTranslationsCommuteWithTheWilsonAliasProjection4D
