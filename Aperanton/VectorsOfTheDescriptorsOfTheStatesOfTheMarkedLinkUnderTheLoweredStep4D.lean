/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DescriptorsOfTheStatesOfTheMarkedLinkUnderTheLoweredStepOfABondOfSU24D
import Aperanton.SevenCoefficientsOfASumOfSpinCharactersOfSU2AndTheDataOfTheLoweredNetArrival4D

/-!
# The vectors of the descriptors of the states of the marked link under the lowered step

Namespace `Aperanton.VectorsOfTheStatesOfTheMarkedLink4D`.

A state of the marked link is a descriptor `d : Desc` (a kind and its scales; module
`DescriptorsOfTheStatesOfTheMarkedLinkUnderTheLoweredStepOfABondOfSU24D`), with the state
`nxD θ d` that goes on, the state `brD θ d` of the branch and the polynomial `polyD θ d`. A
member of a family of bonds is a vector of seven coefficients (module
`SevenCoefficientsOfASumOfSpinCharactersOfSU2AndTheDataOfTheLoweredNetArrival4D`), with the
vector `nxV θ a` that goes on under the lowered step and the vector `bkV θ a` of its branch.

* `vecD θ d`: the vector of a state: `c e₀`, `a e₁`, `a e₂ + c e₀`, `a e₃`, `a (4 e₃ + 2 e₁)`,
  `a e₄`, `a (5 e₄ + 3 e₂ + θ e₀)`, `a (16 e₁ + 20 e₃)`, `a (12 e₃ + 12 e₁)`, `a e₅`.
* `nonneg_vecD`: the vector of a state with scales that are not negative is not negative
  (`0 ≤ θ`). `polyV_vecD`: its polynomial is the polynomial of the state.
* `nxV_vecD`: THE STEP. For `0 ≤ θ ≤ 2/9` and scales that are not negative, the vector that
  goes on from the vector of a state is the vector of the state that goes on.
* `bkV_vecD`: THE BRANCH. For `0 ≤ θ ≤ 1` and scales that are not negative, the vector of the
  branch of the vector of a state is the vector of the state of the branch.
* `flatV_vecD_flat`: the vector of a constant state is flat.
* `rhoV_of_le_right`: the value `(1 − θ) t` of `ρ` when the second member of the minimum is the
  smaller.

The bound `2/9`: the state `a (16 e₁ + 20 e₃)` has `t = 36 a` and `d₀ = 120 a`, and the step
takes `ρ = (d₀ − θ t)/4`, which gives the constant `(6 + 9 θ) a`, as long as
`(d₀ − θ t)/4 ≤ (1 − θ) t`, that is `27 θ ≤ 6`; above `2/9` the step takes `ρ = (1 − θ) t` and
the constant is `36 θ a`. The state `a (12 e₃ + 12 e₁)` asks `18 θ ≤ 6`.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the states of the marked link in
the sums over the walks of the bonds with a spin from three halves to three at one link.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.VectorsOfTheStatesOfTheMarkedLink4D

open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.StatesOfTheMarkedLink4D
open Aperanton.SevenCoefficientsOfTheLoweredRule4D

noncomputable section

/-- **The vector of a state of the marked link.** -/
def vecD (θ : ℝ) : Desc → Vec
  | .flat c => ⟨c, 0, 0, 0, 0, 0, 0⟩
  | .one a => ⟨0, a, 0, 0, 0, 0, 0⟩
  | .two a c => ⟨c, 0, a, 0, 0, 0, 0⟩
  | .three a => ⟨0, 0, 0, a, 0, 0, 0⟩
  | .fourN a => ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩
  | .four a => ⟨0, 0, 0, 0, a, 0, 0⟩
  | .fiveN a => ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩
  | .fiveNN a => ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩
  | .fiveB a => ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩
  | .five a => ⟨0, 0, 0, 0, 0, a, 0⟩

/-- The vector of a constant state is flat. -/
theorem flatV_vecD_flat (θ c : ℝ) : flatV (vecD θ (.flat c)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The vector of a state with scales that are not negative is not negative.** -/
theorem nonneg_vecD {θ : ℝ} (h0 : 0 ≤ θ) (d : Desc) (hd : validD d) : (vecD θ d).Nonneg := by
  cases d with
  | flat c =>
    have hc : 0 ≤ c := hd
    exact ⟨hc, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | one a =>
    have ha : 0 ≤ a := hd
    exact ⟨le_rfl, ha, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | two a c =>
    have hac : 0 ≤ a ∧ 0 ≤ c := hd
    exact ⟨hac.2, le_rfl, hac.1, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | three a =>
    have ha : 0 ≤ a := hd
    exact ⟨le_rfl, le_rfl, le_rfl, ha, le_rfl, le_rfl, le_rfl⟩
  | fourN a =>
    have ha : 0 ≤ a := hd
    change (0 : ℝ) ≤ 0 ∧ 0 ≤ 2 * a ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 4 * a ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 0
    exact ⟨le_rfl, by linarith, le_rfl, by linarith, le_rfl, le_rfl, le_rfl⟩
  | four a =>
    have ha : 0 ≤ a := hd
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, ha, le_rfl, le_rfl⟩
  | fiveN a =>
    have ha : 0 ≤ a := hd
    change 0 ≤ θ * a ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 3 * a ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 5 * a ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 0
    exact ⟨mul_nonneg h0 ha, le_rfl, by linarith, le_rfl, by linarith, le_rfl, le_rfl⟩
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    change (0 : ℝ) ≤ 0 ∧ 0 ≤ 16 * a ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 20 * a ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 0
    exact ⟨le_rfl, by linarith, le_rfl, by linarith, le_rfl, le_rfl, le_rfl⟩
  | fiveB a =>
    have ha : 0 ≤ a := hd
    change (0 : ℝ) ≤ 0 ∧ 0 ≤ 12 * a ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 12 * a ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 0
    exact ⟨le_rfl, by linarith, le_rfl, by linarith, le_rfl, le_rfl, le_rfl⟩
  | five a =>
    have ha : 0 ≤ a := hd
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ha, le_rfl⟩

/-- **The polynomial of the vector of a state is the polynomial of the state.** -/
theorem polyV_vecD (θ : ℝ) (d : Desc) : polyV (vecD θ d) = polyD θ d := by
  cases d with
  | flat c =>
    simp only [polyV, vecD, polyD, map_zero]
    ring
  | one a =>
    simp only [polyV, vecD, polyD, map_zero]
    ring
  | two a c =>
    simp only [polyV, vecD, polyD, map_zero]
    ring
  | three a =>
    simp only [polyV, vecD, polyD, map_zero]
    ring
  | fourN a =>
    simp only [polyV, vecD, polyD, map_zero, map_mul, map_ofNat]
    ring
  | four a =>
    simp only [polyV, vecD, polyD, map_zero]
    ring
  | fiveN a =>
    simp only [polyV, vecD, polyD, map_zero, map_mul, map_ofNat]
    ring
  | fiveNN a =>
    simp only [polyV, vecD, polyD, map_zero, map_mul, map_ofNat]
    ring
  | fiveB a =>
    simp only [polyV, vecD, polyD, map_zero, map_mul, map_ofNat]
    ring
  | five a =>
    simp only [polyV, vecD, polyD, map_zero]
    ring

/-- The value of `ρ` when `θ t ≤ d₀` and the second member of the minimum is the smaller. -/
theorem rhoV_of_le_right {θ : ℝ} {a : Vec} (h1 : θ * tV a ≤ d0V a)
    (h2 : (1 - θ) * tV a ≤ (d0V a - θ * tV a) / 4) : rhoV θ a = (1 - θ) * tV a := by
  unfold rhoV
  rw [ite_eq_left h1, min_eq_right h2]

/-- **THE STEP. The vector that goes on from the vector of a state is the vector of the state
that goes on**, for `0 ≤ θ ≤ 2/9` and scales that are not negative. -/
theorem nxV_vecD {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2 / 9) (d : Desc) (hd : validD d) :
    nxV θ (vecD θ d) = vecD θ (nxD θ d) := by
  have h1 : θ ≤ 1 := by linarith
  cases d with
  | flat c => exact nxV_constV θ c
  | one a =>
    have ha : 0 ≤ a := hd
    have h4 : (4 : ℝ) - θ ≠ 0 := by
      have h : (0 : ℝ) < 4 - θ := by linarith
      exact h.ne'
    have hinv : (4 - θ) * (4 - θ)⁻¹ = 1 := mul_inv_cancel₀ h4
    change nxV θ ⟨0, a, 0, 0, 0, 0, 0⟩ = (⟨a * (4 / (4 - θ)), 0, 0, 0, 0, 0, 0⟩ : Vec)
    rcases (mul_nonneg h0 ha).eq_or_lt with h | h
    · have e1 : θ * tV ⟨0, a, 0, 0, 0, 0, 0⟩ ≤ d0V ⟨0, a, 0, 0, 0, 0, 0⟩ := by
        simp only [tV, d0V]
        linarith
      have e2 : (d0V ⟨0, a, 0, 0, 0, 0, 0⟩ - θ * tV ⟨0, a, 0, 0, 0, 0, 0⟩) / 4 ≤
          (1 - θ) * tV ⟨0, a, 0, 0, 0, 0, 0⟩ := by
        simp only [tV, d0V]
        linarith
      rw [nxV_eq, rhoV_of_le e1 e2]
      simp only [tV, d0V]
      congr 1
      · linear_combination (-a) * hinv + ((4 - θ)⁻¹ - 1 / 4) * h
      all_goals ring
    · have e : d0V ⟨0, a, 0, 0, 0, 0, 0⟩ < θ * tV ⟨0, a, 0, 0, 0, 0, 0⟩ := by
        simp only [tV, d0V]
        linarith
      rw [nxV_eq, rhoV_of_lt e]
      simp only [tV, d0V]
      congr 1
      · linear_combination (-a) * hinv
      all_goals ring
  | two a c =>
    change nxV θ ⟨c, 0, a, 0, 0, 0, 0⟩ = (⟨0, 2 * a, 0, 0, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨c, 0, a, 0, 0, 0, 0⟩ ≤ d0V ⟨c, 0, a, 0, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith
    have e2 : (d0V ⟨c, 0, a, 0, 0, 0, 0⟩ -
          θ * tV ⟨c, 0, a, 0, 0, 0, 0⟩) / 4 ≤
        (1 - θ) * tV ⟨c, 0, a, 0, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith
    rw [nxV_eq, rhoV_of_le e1 e2]
    simp only [tV, d0V]
    congr 1
    all_goals ring
  | three a =>
    have ha : 0 ≤ a := hd
    change nxV θ ⟨0, 0, 0, a, 0, 0, 0⟩ = (⟨θ * a, 0, 3 * a, 0, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨0, 0, 0, a, 0, 0, 0⟩ ≤ d0V ⟨0, 0, 0, a, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_of_le_one_left ha h1]
    have e2 : (1 - θ) * tV ⟨0, 0, 0, a, 0, 0, 0⟩ ≤
        (d0V ⟨0, 0, 0, a, 0, 0, 0⟩ -
          θ * tV ⟨0, 0, 0, a, 0, 0, 0⟩) / 4 := by
      simp only [tV, d0V]
      linarith [mul_nonneg h0 ha]
    rw [nxV_eq, rhoV_of_le_right e1 e2]
    simp only [tV]
    congr 1
    all_goals ring
  | fourN a =>
    have ha : 0 ≤ a := hd
    change nxV θ ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ = (⟨6 * θ * a, 0, 12 * a, 0, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ ≤ d0V ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_of_le_one_left ha h1]
    have e2 : (1 - θ) * tV ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ ≤
        (d0V ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ -
          θ * tV ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩) / 4 := by
      simp only [tV, d0V]
      linarith [mul_nonneg h0 ha]
    rw [nxV_eq, rhoV_of_le_right e1 e2]
    simp only [tV]
    congr 1
    all_goals ring
  | four a =>
    change nxV θ ⟨0, 0, 0, 0, a, 0, 0⟩ = (⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨0, 0, 0, 0, a, 0, 0⟩ ≤ d0V ⟨0, 0, 0, 0, a, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith
    have e2 : (d0V ⟨0, 0, 0, 0, a, 0, 0⟩ -
          θ * tV ⟨0, 0, 0, 0, a, 0, 0⟩) / 4 ≤
        (1 - θ) * tV ⟨0, 0, 0, 0, a, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith
    rw [nxV_eq, rhoV_of_le e1 e2]
    simp only [tV, d0V]
    congr 1
    all_goals ring
  | fiveN a =>
    change nxV θ ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ = (⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ ≤ d0V ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith
    have e2 : (d0V ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ -
          θ * tV ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩) / 4 ≤
        (1 - θ) * tV ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith
    rw [nxV_eq, rhoV_of_le e1 e2]
    simp only [tV, d0V]
    congr 1
    all_goals ring
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    change nxV θ ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ = (⟨(6 + 9 * θ) * a, 0, 60 * a, 0, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ ≤ d0V ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_of_le_one_left ha h1]
    have e2 : (d0V ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ -
          θ * tV ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩) / 4 ≤
        (1 - θ) * tV ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_mul_of_nonneg_right h2 ha]
    rw [nxV_eq, rhoV_of_le e1 e2]
    simp only [tV, d0V]
    congr 1
    all_goals ring
  | fiveB a =>
    have ha : 0 ≤ a := hd
    change nxV θ ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ = (⟨(6 + 6 * θ) * a, 0, 36 * a, 0, 0, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ ≤ d0V ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_of_le_one_left ha h1]
    have e2 : (d0V ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ -
          θ * tV ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩) / 4 ≤
        (1 - θ) * tV ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_mul_of_nonneg_right h2 ha]
    rw [nxV_eq, rhoV_of_le e1 e2]
    simp only [tV, d0V]
    congr 1
    all_goals ring
  | five a =>
    have ha : 0 ≤ a := hd
    change nxV θ ⟨0, 0, 0, 0, 0, a, 0⟩ = (⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ : Vec)
    have e1 : θ * tV ⟨0, 0, 0, 0, 0, a, 0⟩ ≤ d0V ⟨0, 0, 0, 0, 0, a, 0⟩ := by
      simp only [tV, d0V]
      linarith [mul_le_of_le_one_left ha h1]
    have e2 : (1 - θ) * tV ⟨0, 0, 0, 0, 0, a, 0⟩ ≤
        (d0V ⟨0, 0, 0, 0, 0, a, 0⟩ -
          θ * tV ⟨0, 0, 0, 0, 0, a, 0⟩) / 4 := by
      simp only [tV, d0V]
      linarith [mul_nonneg h0 ha]
    rw [nxV_eq, rhoV_of_le_right e1 e2]
    simp only [tV]
    congr 1
    all_goals ring

/-- **THE BRANCH. The vector of the branch of the vector of a state is the vector of the state
of the branch**, for `0 ≤ θ ≤ 1` and scales that are not negative. -/
theorem bkV_vecD {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (d : Desc) (hd : validD d) :
    bkV θ (vecD θ d) = vecD θ (brD θ d) := by
  cases d with
  | flat c => exact bkV_constV θ c
  | one a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, a, 0, 0, 0, 0, 0⟩ = (⟨0, 0, 0, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_right (by linarith [mul_nonneg h0 ha]), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    congr 1 <;> ring
  | two a c =>
    have hac : 0 ≤ a ∧ 0 ≤ c := hd
    change bkV θ ⟨c, 0, a, 0, 0, 0, 0⟩ = (⟨0, 0, 0, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith), max_eq_right (by linarith [hac.1]),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    congr 1 <;> ring
  | three a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, 0, 0, a, 0, 0, 0⟩ = (⟨0, 2 * a, 0, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    congr 1 <;> ring
  | fourN a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, 2 * a, 0, 4 * a, 0, 0, 0⟩ = (⟨0, (8 - 2 * θ) * a, 0, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith [mul_le_of_le_one_left ha h1]), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    congr 1 <;> ring
  | four a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, 0, 0, 0, a, 0, 0⟩ = (⟨4 * a, 0, 6 * a, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    congr 1 <;> ring
  | fiveN a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨θ * a, 0, 3 * a, 0, 5 * a, 0, 0⟩ = (⟨20 * a, 0, 27 * a, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    congr 1 <;> ring
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, 16 * a, 0, 20 * a, 0, 0, 0⟩ =
      (⟨0, (40 - 16 * θ) * a, 0, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith [mul_le_of_le_one_left ha h1]), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    congr 1 <;> ring
  | fiveB a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ =
      (⟨0, (24 - 12 * θ) * a, 0, 0, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith [mul_le_of_le_one_left ha h1]), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    congr 1 <;> ring
  | five a =>
    have ha : 0 ≤ a := hd
    change bkV θ ⟨0, 0, 0, 0, 0, a, 0⟩ = (⟨0, 12 * a, 0, 12 * a, 0, 0, 0⟩ : Vec)
    simp only [bkV, muV]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    congr 1 <;> ring

end

end Aperanton.VectorsOfTheStatesOfTheMarkedLink4D
