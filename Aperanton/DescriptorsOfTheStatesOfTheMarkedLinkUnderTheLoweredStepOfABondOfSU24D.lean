/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DerivativesOfTheSpinCharactersOfSU2AndTheConeOfTheirSumsWithCoefficientsNotNegative4D

/-!
# Descriptors of the states of the marked link under the lowered step of a bond of SU(2)

Namespace `Aperanton.StatesOfTheMarkedLink4D`.

When the marked link `g` carries the spin three halves, two or five halves, its member runs,
under the lowered step of a bond, through sums of spin characters with coefficients that are
not negative. With `e_k` for the character of the spin `k / 2`, every state that is reached is a
multiple, by a scale that is not negative, of one of ten kinds; here the kinds, the state that
goes on after a passage, the state of the branch and the polynomials are written down as data,
with no vector and no table, so that the module of the chain of the members and the module of
the potentials stand on one text.

* `Desc`: `flat c` (`c e_0`), `one a` (`a e_1`), `two a c` (`a e_2 + c e_0`), `three a`
  (`a e_3`), `fourN a` (`a (4 e_3 + 2 e_1)`), `four a` (`a e_4`), `fiveN a`
  (`a (5 e_4 + 3 e_2 + θ e_0)`), `fiveNN a` (`a (16 e_1 + 20 e_3)`), `fiveB a`
  (`a (12 e_3 + 12 e_1)`), `five a` (`a e_5`).
* `nxD θ`: the state that goes on: `one a ↦ flat (a · 4 / (4 − θ))`, `two a c ↦ one (2 a)`,
  `three a ↦ two (3 a) (θ a)`, `fourN a ↦ two (12 a) (6 θ a)`, `four a ↦ fourN a`,
  `fiveN a ↦ fiveNN a`, `fiveNN a ↦ two (60 a) ((6 + 9 θ) a)`,
  `fiveB a ↦ two (36 a) ((6 + 6 θ) a)`, `five a ↦ fiveN a`; a flat state goes on to `flat 0`.
* `brD θ`: the state of the branch: `three a ↦ one (2 a)`, `fourN a ↦ one ((8 − 2 θ) a)`,
  `four a ↦ two (6 a) (4 a)`, `fiveN a ↦ two (27 a) (20 a)`,
  `fiveNN a ↦ one ((40 − 16 θ) a)`, `fiveB a ↦ one ((24 − 12 θ) a)`, `five a ↦ fiveB a`; the
  others branch to `flat 0`.
* `polyD θ`: the polynomial of a state; `validD`: the scales are not negative; `heightD`: the
  highest spin, as the index of its character.
* `validD_nxD`, `validD_brD`: for `0 ≤ θ ≤ 1` (for the branch: `θ ≤ 1`) the two maps keep
  the states with scales that are not negative. `heightD_nxD_le`, `heightD_brD_le`: they do
  not raise the height.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the coefficients are those of the lowered step
at the vectors of the seven coefficients of a sum of spin characters, for `0 ≤ θ ≤ 2 / 9`: the
constant taken off the member that goes on is `(1 − θ) t` at `e_3`, at `4 e_3 + 2 e_1` and at
`e_5`, and `(d₀ − θ t) / 4` at `16 e_1 + 20 e_3` and at `12 e_3 + 12 e_1` (`t` the constant of
the derivative, `d₀` the constant of the second-derivative term), which leaves `θ a`, `6 θ a`,
`θ a`, `(6 + 9 θ) a` and `(6 + 6 θ) a`; at `e_1` it is `−θ t / (4 − θ)`, which leaves
`4 a / (4 − θ)`. At `θ = 1 / 25`: `0.04`, `0.24`, `6.36`, `6.24`, `100 / 99`.

THE CONTROLS: the data hold no statement on a member of a chain: that the lowered step at the
vector of a state is the vector of `nxD` and of `brD` is a statement of the module of the
chain; a flat state goes on and branches to `flat 0`, the zero polynomial.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the densities of the spins two,
five halves and three at a link, whose potentials run through these states.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.StatesOfTheMarkedLink4D

open Aperanton.ConeOfTheSpinCharacters4D

noncomputable section

/-- **A state of the marked link**: a kind and its scales. -/
inductive Desc : Type
  /-- The constant `c`. -/
  | flat (c : ℝ)
  /-- `a` times the character of the spin one half. -/
  | one (a : ℝ)
  /-- `a` times the character of the spin one, plus the constant `c`. -/
  | two (a c : ℝ)
  /-- `a` times the character of the spin three halves. -/
  | three (a : ℝ)
  /-- `a (4 e_3 + 2 e_1)`: the state that goes on from the spin two. -/
  | fourN (a : ℝ)
  /-- `a` times the character of the spin two. -/
  | four (a : ℝ)
  /-- `a (5 e_4 + 3 e_2 + θ e_0)`: the state that goes on from the spin five halves. -/
  | fiveN (a : ℝ)
  /-- `a (16 e_1 + 20 e_3)`: the state that goes on from `fiveN`. -/
  | fiveNN (a : ℝ)
  /-- `a (12 e_3 + 12 e_1)`: the state of the branch of the spin five halves. -/
  | fiveB (a : ℝ)
  /-- `a` times the character of the spin five halves. -/
  | five (a : ℝ)

/-- The state that goes on after a passage. -/
def nxD (θ : ℝ) : Desc → Desc
  | .flat _ => .flat 0
  | .one a => .flat (a * (4 / (4 - θ)))
  | .two a _ => .one (2 * a)
  | .three a => .two (3 * a) (θ * a)
  | .fourN a => .two (12 * a) (6 * θ * a)
  | .four a => .fourN a
  | .fiveN a => .fiveNN a
  | .fiveNN a => .two (60 * a) ((6 + 9 * θ) * a)
  | .fiveB a => .two (36 * a) ((6 + 6 * θ) * a)
  | .five a => .fiveN a

/-- The state of the branch. -/
def brD (θ : ℝ) : Desc → Desc
  | .flat _ => .flat 0
  | .one _ => .flat 0
  | .two _ _ => .flat 0
  | .three a => .one (2 * a)
  | .fourN a => .one ((8 - 2 * θ) * a)
  | .four a => .two (6 * a) (4 * a)
  | .fiveN a => .two (27 * a) (20 * a)
  | .fiveNN a => .one ((40 - 16 * θ) * a)
  | .fiveB a => .one ((24 - 12 * θ) * a)
  | .five a => .fiveB a

/-- The polynomial of a state. -/
def polyD (θ : ℝ) : Desc → ℝ[X]
  | .flat c => C c
  | .one a => C a * X
  | .two a c => C a * sP 2 + C c
  | .three a => C a * sP 3
  | .fourN a => C a * (4 * sP 3 + 2 * X)
  | .four a => C a * sP 4
  | .fiveN a => C a * (5 * sP 4 + 3 * sP 2 + C θ)
  | .fiveNN a => C a * (16 * X + 20 * sP 3)
  | .fiveB a => C a * (12 * sP 3 + 12 * X)
  | .five a => C a * sP 5

/-- The scales of a state are not negative. -/
def validD : Desc → Prop
  | .flat c => 0 ≤ c
  | .one a => 0 ≤ a
  | .two a c => 0 ≤ a ∧ 0 ≤ c
  | .three a => 0 ≤ a
  | .fourN a => 0 ≤ a
  | .four a => 0 ≤ a
  | .fiveN a => 0 ≤ a
  | .fiveNN a => 0 ≤ a
  | .fiveB a => 0 ≤ a
  | .five a => 0 ≤ a

/-- The highest spin of a state, as the index of its character. -/
def heightD : Desc → ℕ
  | .flat _ => 0
  | .one _ => 1
  | .two _ _ => 2
  | .three _ => 3
  | .fourN _ => 3
  | .four _ => 4
  | .fiveN _ => 4
  | .fiveNN _ => 3
  | .fiveB _ => 3
  | .five _ => 5

/-- **The state that goes on has scales that are not negative.** -/
theorem validD_nxD {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (d : Desc) (hd : validD d) :
    validD (nxD θ d) := by
  cases d with
  | flat c =>
    change (0 : ℝ) ≤ 0
    exact le_refl 0
  | one a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ a * (4 / (4 - θ))
    exact mul_nonneg ha (div_nonneg (by norm_num) (by linarith [h1]))
  | two a c =>
    have ha : 0 ≤ a ∧ 0 ≤ c := hd
    change 0 ≤ 2 * a
    exact mul_nonneg (by norm_num) ha.1
  | three a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 3 * a ∧ 0 ≤ θ * a
    exact ⟨mul_nonneg (by norm_num) ha, mul_nonneg h0 ha⟩
  | fourN a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 12 * a ∧ 0 ≤ 6 * θ * a
    exact ⟨mul_nonneg (by norm_num) ha, mul_nonneg (mul_nonneg (by norm_num) h0) ha⟩
  | four a => exact hd
  | fiveN a => exact hd
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 60 * a ∧ 0 ≤ (6 + 9 * θ) * a
    exact ⟨mul_nonneg (by norm_num) ha, mul_nonneg (by linarith [h0]) ha⟩
  | fiveB a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 36 * a ∧ 0 ≤ (6 + 6 * θ) * a
    exact ⟨mul_nonneg (by norm_num) ha, mul_nonneg (by linarith [h0]) ha⟩
  | five a => exact hd

/-- **The state of the branch has scales that are not negative.** -/
theorem validD_brD {θ : ℝ} (h1 : θ ≤ 1) (d : Desc) (hd : validD d) :
    validD (brD θ d) := by
  cases d with
  | flat c =>
    change (0 : ℝ) ≤ 0
    exact le_refl 0
  | one a =>
    change (0 : ℝ) ≤ 0
    exact le_refl 0
  | two a c =>
    change (0 : ℝ) ≤ 0
    exact le_refl 0
  | three a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 2 * a
    exact mul_nonneg (by norm_num) ha
  | fourN a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ (8 - 2 * θ) * a
    exact mul_nonneg (by linarith [h1]) ha
  | four a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 6 * a ∧ 0 ≤ 4 * a
    exact ⟨mul_nonneg (by norm_num) ha, mul_nonneg (by norm_num) ha⟩
  | fiveN a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ 27 * a ∧ 0 ≤ 20 * a
    exact ⟨mul_nonneg (by norm_num) ha, mul_nonneg (by norm_num) ha⟩
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ (40 - 16 * θ) * a
    exact mul_nonneg (by linarith [h1]) ha
  | fiveB a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ (24 - 12 * θ) * a
    exact mul_nonneg (by linarith [h1]) ha
  | five a => exact hd

/-- The state that goes on is not higher. -/
theorem heightD_nxD_le (θ : ℝ) (d : Desc) : heightD (nxD θ d) ≤ heightD d := by
  cases d with
  | flat c => exact Nat.le_refl 0
  | one a => exact Nat.zero_le 1
  | two a c => exact Nat.le_succ 1
  | three a => exact Nat.le_succ 2
  | fourN a => exact Nat.le_succ 2
  | four a => exact Nat.le_succ 3
  | fiveN a => exact Nat.le_succ 3
  | fiveNN a => exact Nat.le_succ 2
  | fiveB a => exact Nat.le_succ 2
  | five a => exact Nat.le_succ 4

/-- The state of the branch is not higher. -/
theorem heightD_brD_le (θ : ℝ) (d : Desc) : heightD (brD θ d) ≤ heightD d := by
  cases d with
  | flat c => exact Nat.le_refl 0
  | one a => exact Nat.zero_le 1
  | two a c => exact Nat.zero_le 2
  | three a => exact Nat.le_add_left 1 2
  | fourN a => exact Nat.le_add_left 1 2
  | four a => exact Nat.le_add_left 2 2
  | fiveN a => exact Nat.le_add_left 2 2
  | fiveNN a => exact Nat.le_add_left 1 2
  | fiveB a => exact Nat.le_add_left 1 2
  | five a => exact Nat.le_add_left 3 2

end

end Aperanton.StatesOfTheMarkedLink4D
