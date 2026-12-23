/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AreaLawWithALogarithmForACentreFluxFromColdCubes4D
import Aperanton.CubicColdBoxEquivalence4D
import Aperanton.ColdSetStructure4D

/-!
# The area law with a logarithm for a centre flux, from one cold box

Namespace `Aperanton.AreaLawWithALogarithmForACentreFluxFromOneColdBox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The swap defect `swapDefect4D G (charPlaq G R) β N₀` of the Wilson weight, whose bar `1/80` is
the cold box of the chain of the gap (`InterfaceICrit`, `MassGapChain`); the cubic defect
`cubicDefect` (`CubicColdBoxCriterion4D`); the sectors `sector` of a family of central twists in
the plane of the time axis and a space axis `b` (root 221), on the boxes `sideOf N s` of sides
`2 ^ (s μ) * N`. The one hypothesis on the theory is ONE cold box:
`swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80` at one coupling `β ≥ 0` and one side `N₀`.

## What it proves

`coldRate i = (35/1156) · (17/20) ^ (2 ^ (i + 1))`.

* `swapDefect4D_dyadic_le_of_cold_box`: along the doublings of the cold side the swap defect at
  the side `2 ^ i N₀` is at most `(17/20) ^ (2 ^ i) / 68` and at most `1/80`.
* `cubicDefect_dyadic_le_of_cold_box`, `cubicDefect_above_le_of_cold_box`: the cubic defect at
  the side `2 ^ (i + 1) N₀` is at most `coldRate i`; for `N = 2 ^ (i + 1) N₀` and every `j` the
  cubic defect at the side `2 ^ j N` is at most `coldRate i`.
* `fluxRatio_squareBox_le_pow_of_cold_box`: THE AREA LAW WITH THE LOGARITHM FROM ONE COLD BOX. On
  the box `squareBox b k m` over the side `N = 2 ^ (i + 1) N₀` (the two sides of the plane
  `R = 2 ^ k N`, the two other sides `M = 2 ^ m N`, `k ≤ m`), where
  `4 ^ m · coldRate i ≤ 15/16`: for a character `ψ ≠ 0`,
  `sector ψ / sector 0 ≤ ((7/1156) · 4 ^ m · (17/20) ^ (2 ^ (i + 1))) ^ (4 ^ k)`, that is
  `((7/1156) (M/N)² (17/20) ^ (N/N₀)) ^ ((R/N)²)`.
* `four_pow_mul_coldRate_le`: for `m ≤ 2` the condition `4 ^ m · coldRate i ≤ 15/16` holds at
  every `i`.
* `neg_log_fluxRatio_squareBox_ge_of_cold_box`: with `F = - log (sector ψ / sector 0)`:
  `F ≥ 4 ^ k · (2 ^ (i + 1) · log (20/17) + log (1156/7) - m · log 4)`, that is
  `(R/N)² · ((N/N₀) log (20/17) + log (1156/7) - 2 log (M/N))`: the free energy of the flux is
  at least the area of its plane in units of `N²` times a bracket that grows with `N/N₀` and
  falls with the logarithm of the sides across the plane.

The constants `35/1156`, `7/1156`, `17/20`, `15/16` depend on no group, coupling or side.

## The proofs

The doubling law of the swap defect under the bar `1/80` (`interfaceICrit_swapDefect4D_char`)
and its dyadic decay `68 A(β, 2 ^ i N₀) ≤ (17/20) ^ (2 ^ i)` (`Psychrotes.dyadic_decay`); the
bound of the cubic defect of the doubled cube by `140` times the square of the swap defect
(`cubicDefect_two_mul_le_140_swapDefect_sq`, root 560), where `140 / 68² = 35/1156`; the area
law from cold cubes (`fluxRatio_squareBox_le_pow`) at `ε = coldRate i`.
-/

set_option autoImplicit false

open MeasureTheory
open SwapDefectSpine (Box bump boxDefect)
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D
open Aperanton.FluxUnderTheDefectOnABoxWithUnequalSides4D
open Aperanton.DefectOfABoxWithUnequalSidesFromTheCubes4D
open Aperanton.AreaLawWithALogarithmForACentreFluxFromColdCubes4D

namespace Aperanton.AreaLawWithALogarithmForACentreFluxFromOneColdBox4D

noncomputable section

/-! ## The rate of the cubic defect above a cold box -/

/-- The bound of the cubic defect at the side `2 ^ (i + 1) N₀` above a cold box of side `N₀`:
`140 · ((17/20) ^ (2 ^ i) / 68)²`. -/
def coldRate (i : ℕ) : ℝ := 35 / 1156 * (17 / 20 : ℝ) ^ (2 ^ (i + 1))

lemma coldRate_pos (i : ℕ) : 0 < coldRate i := by
  unfold coldRate
  positivity

lemma coldRate_eq (i : ℕ) : coldRate i = 140 * ((17 / 20 : ℝ) ^ (2 ^ i) / 68) ^ 2 := by
  have e2 : (17 / 20 : ℝ) ^ (2 ^ (i + 1)) = ((17 / 20 : ℝ) ^ (2 ^ i)) ^ 2 := by
    rw [pow_succ, pow_mul]
  unfold coldRate
  rw [e2]
  ring

lemma coldRate_antitone {i j : ℕ} (hij : i ≤ j) : coldRate j ≤ coldRate i := by
  unfold coldRate
  have h : (17 / 20 : ℝ) ^ (2 ^ (j + 1)) ≤ (17 / 20 : ℝ) ^ (2 ^ (i + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hij 1))
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma coldRate_zero : coldRate 0 = 7 / 320 := by
  unfold coldRate
  norm_num

/-- Where the sides across the plane are at most four times the side `N`, the condition of the
area law holds above every cold box. -/
lemma four_pow_mul_coldRate_le {m : ℕ} (hm : m ≤ 2) (i : ℕ) : 4 ^ m * coldRate i ≤ 15 / 16 := by
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hm
  have hr : coldRate i ≤ 7 / 320 := by
    rw [← coldRate_zero]
    exact coldRate_antitone (Nat.zero_le i)
  calc 4 ^ m * coldRate i ≤ 4 ^ 2 * (7 / 320) :=
        mul_le_mul h4 hr (coldRate_pos i).le (by norm_num)
    _ ≤ 15 / 16 := by norm_num

section ColdBox

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ## The cubes above one cold box -/

/-- Along the doublings of a cold side the swap defect is at most `(17/20) ^ (2 ^ i) / 68`, and
at most the bar `1/80`. -/
theorem swapDefect4D_dyadic_le_of_cold_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} {N₀ : ℕ}
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (i : ℕ) :
    0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ i * N₀) ∧
      swapDefect4D G (charPlaq G R) β (2 ^ i * N₀) ≤ (17 / 20 : ℝ) ^ (2 ^ i) / 68 ∧
      swapDefect4D G (charPlaq G R) β (2 ^ i * N₀) ≤ 1 / 80 := by
  have IC : InterfaceICrit (swapDefect4D G (charPlaq G R)) := interfaceICrit_swapDefect4D_char G R
  have h0 := IC.hA_nonneg β (2 ^ i * N₀)
  have hd := Aperanton.Psychrotes.dyadic_decay IC hcold i
  have hpow : (17 / 20 : ℝ) ^ (2 ^ i) ≤ 17 / 20 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero i two_ne_zero)
  refine ⟨h0, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 68)]
    linarith
  · linarith

/-- The cubic defect at the side `2 ^ (i + 1) N₀` above a cold box of side `N₀`. -/
theorem cubicDefect_dyadic_le_of_cold_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (i : ℕ) :
    cubicDefect G R β (2 ^ (i + 1) * N₀) ≤ coldRate i := by
  obtain ⟨h0, hq, h80⟩ := swapDefect4D_dyadic_le_of_cold_box G R hcold i
  have hM : 0 < 2 ^ i * N₀ := Nat.mul_pos (pow_pos two_pos i) hN₀
  have h := cubicDefect_two_mul_le_140_swapDefect_sq G R hβ hM h80
  have e : 2 ^ (i + 1) * N₀ = 2 * (2 ^ i * N₀) := by ring
  have hsq : swapDefect4D G (charPlaq G R) β (2 ^ i * N₀) ^ 2 ≤
      ((17 / 20 : ℝ) ^ (2 ^ i) / 68) ^ 2 := pow_le_pow_left₀ h0 hq 2
  rw [e, coldRate_eq]
  linarith

/-- Above a cold box of side `N₀`, every cube of a side `2 ^ j N` with `N = 2 ^ (i + 1) N₀` has
its cubic defect at most `coldRate i`. -/
theorem cubicDefect_above_le_of_cold_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (i : ℕ)
    {N : ℕ} (hN : N = 2 ^ (i + 1) * N₀) (j : ℕ) :
    cubicDefect G R β (2 ^ j * N) ≤ coldRate i := by
  have e : 2 ^ j * N = 2 ^ (i + j + 1) * N₀ := by
    rw [hN]
    ring
  rw [e]
  exact (cubicDefect_dyadic_le_of_cold_box G R hβ hN₀ hcold (i + j)).trans
    (coldRate_antitone (Nat.le_add_right i j))

/-! ## The area law from one cold box -/

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **THE AREA LAW WITH THE LOGARITHM FROM ONE COLD BOX.** One box of side `N₀` cold at the bar
`1/80` at the coupling `β ≥ 0`. On the box over the side `N = 2 ^ (i + 1) N₀` whose plane has the
sides `2 ^ k N` and whose two other sides are `2 ^ m N`, `k ≤ m`, with
`4 ^ m · coldRate i ≤ 15/16`: for a character `ψ ≠ 0`,
`sector ψ / sector 0 ≤ ((7/1156) · 4 ^ m · (17/20) ^ (2 ^ (i + 1))) ^ (4 ^ k)`. -/
theorem fluxRatio_squareBox_le_pow_of_cold_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (i : ℕ)
    (N : ℕ) [NeZero N] (hN : N = 2 ^ (i + 1) * N₀) (b : Fin 3) (k m : ℕ) (hkm : k ≤ m)
    (hsmall : 4 ^ m * coldRate i ≤ 15 / 16)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (hτ0 : τ 0 = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ ψ /
        sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ 0 ≤
      (7 / 1156 * 4 ^ m * (17 / 20 : ℝ) ^ (2 ^ (i + 1))) ^ (4 ^ k) := by
  have h := fluxRatio_squareBox_le_pow G R hβ N b k m hkm (coldRate_pos i).le
    (fun j _ ↦ cubicDefect_above_le_of_cold_box G R hβ hN₀ hcold i hN j) hsmall hτc hadd hsupp
    hτ0 hψ
  have e : 4 ^ m * coldRate i / 5 = 7 / 1156 * 4 ^ m * (17 / 20 : ℝ) ^ (2 ^ (i + 1)) := by
    unfold coldRate
    ring
  rw [e] at h
  exact h

/-- **The free energy of the flux against the area, from one cold box.** With
`F = - log (sector ψ / sector 0)` on the box of plane sides `2 ^ k N` and other sides `2 ^ m N`
over `N = 2 ^ (i + 1) N₀`:
`F ≥ 4 ^ k · (2 ^ (i + 1) · log (20/17) + log (1156/7) - m · log 4)`. -/
theorem neg_log_fluxRatio_squareBox_ge_of_cold_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (i : ℕ)
    (N : ℕ) [NeZero N] (hN : N = 2 ^ (i + 1) * N₀) (b : Fin 3) (k m : ℕ) (hkm : k ≤ m)
    (hsmall : 4 ^ m * coldRate i ≤ 15 / 16)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (hτ0 : τ 0 = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0)
    (hpos : 0 < sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ ψ /
      sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ 0) :
    (4 : ℝ) ^ k *
        (2 ^ (i + 1) * Real.log (20 / 17) + Real.log (1156 / 7) - m * Real.log 4) ≤
      -Real.log (sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ ψ /
        sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ 0) := by
  have h := fluxRatio_squareBox_le_pow_of_cold_box G R hβ hN₀ hcold i N hN b k m hkm hsmall
    hτc hadd hsupp hτ0 hψ
  have hbase : Real.log (7 / 1156 * 4 ^ m * (17 / 20 : ℝ) ^ (2 ^ (i + 1))) =
      Real.log (7 / 1156) + m * Real.log 4 + (2 ^ (i + 1) : ℕ) * Real.log (17 / 20) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlog := Real.log_le_log hpos h
  rw [Real.log_pow, hbase] at hlog
  push_cast at hlog
  have h1 : Real.log (20 / 17) = -Real.log (17 / 20) := by
    rw [← Real.log_inv]
    norm_num
  have h2 : Real.log (1156 / 7) = -Real.log (7 / 1156) := by
    rw [← Real.log_inv]
    norm_num
  rw [h1, h2]
  have e : (4 : ℝ) ^ k *
      (2 ^ (i + 1) * -Real.log (17 / 20) + -Real.log (7 / 1156) - m * Real.log 4) =
      -((4 : ℝ) ^ k *
        (Real.log (7 / 1156) + m * Real.log 4 + 2 ^ (i + 1) * Real.log (17 / 20))) := by
    ring
  rw [e]
  linarith

end ColdBox

end

end Aperanton.AreaLawWithALogarithmForACentreFluxFromOneColdBox4D
