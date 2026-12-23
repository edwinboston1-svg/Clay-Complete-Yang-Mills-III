/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D
import Aperanton.FluxUnderTheDefectOnABoxWithUnequalSides4D
import Aperanton.DefectOfABoxWithUnequalSidesFromTheCubes4D

/-!
# The area law with a logarithm for a centre flux, from cold cubes

Namespace `Aperanton.AreaLawWithALogarithmForACentreFluxFromColdCubes4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The sectors `sector` of a family of central twists in the plane of the time axis and a space
axis `b` (root 221), on the boxes `sideOf N s` of sides `2 ^ (s μ) * N`; the cubic defect
`cubicDefect G R β L = 16 log Z(L⁴) - log Z((2L)⁴)` of the Wilson weight `charPlaq G R`
(`CubicColdBoxCriterion4D`). The one hypothesis on the theory is a bound `ε` of the cubic defect
on finitely many cubes at ONE coupling `β ≥ 0`.

## What it proves

`planeUp b s k` is the box `s` with both sides of the plane raised by `k` doublings;
`coldTheta s a ε = 2 ^ (∑ s) · ε / (15 · 16 ^ a)` is the volume of `s` in units of the cube of
exponent `a`, times `ε / 15`; `areaBase Θ = (exp (2Θ) - 1) · exp (3Θ)`.

* `fluxRatio_le_pow_of_cold_cubes`: THE AREA LAW FROM COLD CUBES. For a box `s` and its raised
  box `planeUp b s k`, all of whose sides (one more doubling of the time side included) lie
  between the cubes of exponents `a` and `a + n`, cubic defects at most `ε` on the cubes
  between them, and a character `ψ ≠ 0`:
  `sector ψ / sector 0` at `planeUp b s k` is at most `areaBase (coldTheta s a ε) ^ (4 ^ k)`.
* `fluxRatio_le_three_theta_pow`: where `coldTheta s a ε ≤ 1/16` the base is at most
  `3 · coldTheta s a ε`.
* `fluxRatio_squareBox_le_pow`: THE AREA LAW WITH THE LOGARITHM. On the box `squareBox b k m`
  (the two sides of the plane `R = 2 ^ k N`, the two other sides `M = 2 ^ m N`, `k ≤ m`), with
  `cubicDefect ≤ ε` on the cubes of sides `N, 2N, …, 2 ^ m N` and `4 ^ m · ε ≤ 15/16`:
  `sector ψ / sector 0 ≤ (4 ^ m · ε / 5) ^ (4 ^ k)`, that is `((M/N)² ε / 5) ^ ((R/N)²)`.
* `neg_log_fluxRatio_squareBox_ge`: with `F = - log (sector ψ / sector 0)`:
  `F ≥ 4 ^ k · (log 5 + log (1/ε) - m · log 4) = (R/N)² · (log 5 + log (1/ε) - 2 log (M/N))`.
  For `ε = exp (-N / L)` the bracket is `N / L - 2 log (M/N) + log 5`: the free energy of the
  flux is at least the area of its plane in units of `N²` times a bracket that a side
  `N` of the order of `L log (M/L)` keeps positive.

The exponent `4 ^ k` is the ratio of the areas of the plane; the constants `15`, `5`, `3`,
`1/16` depend on no group, coupling or side.

## The proofs

Root 2181 at fixed sides across the plane: `sector ψ (planeUp) ≤ (sector ψ s) ^ (4 ^ k)`. At
the box `s`: `sector ψ ≤ fluxSum · sector 0 ≤ (exp D - 1) · Z`, the flux under the defect `D` of
the box (the root of the flux on a box with unequal sides). The defects of `s` and of the raised
box and the comparison `4 ^ k log Z(s) - log Z(planeUp)` are at most the volume of the box in
units of the smallest cube times `ε / 15` (the root of the defect of a box with unequal sides).
No bound of the flux under a doubling of a side across the plane is used.
-/

set_option autoImplicit false

open MeasureTheory
open SwapDefectSpine (Box bump boxDefect)
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D
open Aperanton.FluxUnderTheDefectOnABoxWithUnequalSides4D
open Aperanton.DefectOfABoxWithUnequalSidesFromTheCubes4D

namespace Aperanton.AreaLawWithALogarithmForACentreFluxFromColdCubes4D

noncomputable section

/-! ## Part 1. Real numbers -/

/-- `exp x ≤ 1 / (1 - x)` for `x < 1`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have hpos := Real.exp_pos x
  have h2 : 1 - x ≤ (Real.exp x)⁻¹ := by
    have h := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h
    linarith
  rw [le_div_iff₀ h1]
  calc Real.exp x * (1 - x) ≤ Real.exp x * (Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_left h2 hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- The base of the area law: `(exp (2Θ) - 1) · exp (3Θ)`. -/
def areaBase (Θ : ℝ) : ℝ := (Real.exp (2 * Θ) - 1) * Real.exp (3 * Θ)

lemma areaBase_nonneg {Θ : ℝ} (hΘ : 0 ≤ Θ) : 0 ≤ areaBase Θ := by
  unfold areaBase
  have h := Real.add_one_le_exp (2 * Θ)
  exact mul_nonneg (by linarith) (Real.exp_pos _).le

/-- For `0 ≤ Θ ≤ 1/16` the base is at most `3Θ`. -/
lemma areaBase_le_three_mul {Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ 1 / 16) : areaBase Θ ≤ 3 * Θ := by
  unfold areaBase
  have hE := Real.exp_pos (2 * Θ)
  have h1 : (1 - 2 * Θ) * Real.exp (2 * Θ) ≤ 1 := by
    have h := Real.add_one_le_exp (-(2 * Θ))
    have h' : (1 - 2 * Θ) * Real.exp (2 * Θ) ≤ Real.exp (-(2 * Θ)) * Real.exp (2 * Θ) :=
      mul_le_mul_of_nonneg_right (by linarith) hE.le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
  have hA : Real.exp (2 * Θ) - 1 ≤ 2 * Θ * Real.exp (2 * Θ) := by nlinarith [h1]
  have hB : Real.exp (2 * Θ) * Real.exp (3 * Θ) = Real.exp (5 * Θ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hC : Real.exp (5 * Θ) ≤ 16 / 11 := by
    have h5 : Real.exp (5 * Θ) ≤ Real.exp (5 / 16) := Real.exp_le_exp.mpr (by linarith)
    have h6 := exp_le_inv_one_sub (x := 5 / 16) (by norm_num)
    have h7 : (1 : ℝ) / (1 - 5 / 16) = 16 / 11 := by norm_num
    linarith
  calc (Real.exp (2 * Θ) - 1) * Real.exp (3 * Θ)
      ≤ 2 * Θ * Real.exp (2 * Θ) * Real.exp (3 * Θ) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ = 2 * Θ * Real.exp (5 * Θ) := by rw [mul_assoc (2 * Θ), hB]
    _ ≤ 2 * Θ * (16 / 11) := mul_le_mul_of_nonneg_left hC (by linarith)
    _ ≤ 3 * Θ := by linarith

/-- From `n log Z₀ - log Z_k ≤ n Θ`: `Z₀ ^ n / Z_k ≤ (exp Θ) ^ n`. -/
lemma pow_div_le_exp_pow {Z0 Zk Θ : ℝ} (hZ0 : 0 < Z0) (hZk : 0 < Zk) (n : ℕ)
    (h : (n : ℝ) * Real.log Z0 - Real.log Zk ≤ (n : ℝ) * Θ) :
    Z0 ^ n / Zk ≤ Real.exp Θ ^ n := by
  have h1 : Z0 ^ n / Zk = Real.exp ((n : ℝ) * Real.log Z0 - Real.log Zk) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hZ0, Real.exp_log hZk]
  rw [h1, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr h

/-- The ratio of the raised box from its parts. -/
lemma ratio_le_of_parts {w w0k wψ0 Z0 Zk fk a g e : ℝ} (n : ℕ)
    (hw : w ≤ wψ0 ^ n) (hwψ0 : 0 ≤ wψ0) (hwψ0le : wψ0 ≤ a * Z0) (ha : 0 ≤ a)
    (hZk : 0 < Zk) (hZkeq : Zk = w0k * (1 + fk)) (hfk : 0 < 1 + fk)
    (hG : Z0 ^ n / Zk ≤ g ^ n) (hF : 1 + fk ≤ e ^ n) (hg : 0 ≤ g) :
    w / w0k ≤ (a * g * e) ^ n := by
  have h1 : w ≤ a ^ n * Z0 ^ n :=
    calc w ≤ wψ0 ^ n := hw
      _ ≤ (a * Z0) ^ n := pow_le_pow_left₀ hwψ0 hwψ0le n
      _ = a ^ n * Z0 ^ n := mul_pow a Z0 n
  have h2 : w / w0k = w * (1 + fk) / Zk := by
    rw [hZkeq, mul_div_mul_right _ _ hfk.ne']
  have hp1 : 0 ≤ a ^ n := pow_nonneg ha n
  have hp2 : 0 ≤ g ^ n := pow_nonneg hg n
  calc w / w0k = w * (1 + fk) / Zk := h2
    _ ≤ a ^ n * Z0 ^ n * (1 + fk) / Zk :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hfk.le) hZk.le
    _ = a ^ n * (Z0 ^ n / Zk) * (1 + fk) := by ring
    _ ≤ a ^ n * g ^ n * e ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hG hp1) hF hfk.le (mul_nonneg hp1 hp2)
    _ = (a * g * e) ^ n := by rw [mul_pow, mul_pow]

/-! ## Part 2. The box with both sides of the plane raised -/

/-- The box `s` with the time side and the space side `b` raised by `k` doublings. -/
def planeUp (b : Fin 3) (s : Box 4) (k : ℕ) : Box 4 := bump (bump s 0 k) (Fin.succ b) k

lemma sum_planeUp (b : Fin 3) (s : Box 4) (k : ℕ) :
    ∑ μ, planeUp b s k μ = ∑ μ, s μ + (k + k) := by
  unfold planeUp
  rw [sum_bump, sum_bump, add_assoc]

lemma planeUp_zero (b : Fin 3) (s : Box 4) (k : ℕ) : planeUp b s k 0 = s 0 + k := by
  unfold planeUp
  rw [bump_apply_of_ne _ (Fin.succ_ne_zero b).symm, bump_apply_self]

lemma planeUp_succ_self (b : Fin 3) (s : Box 4) (k : ℕ) :
    planeUp b s k (Fin.succ b) = s (Fin.succ b) + k := by
  unfold planeUp
  rw [bump_apply_self, bump_apply_of_ne _ (Fin.succ_ne_zero b)]

lemma planeUp_succ_of_ne (b : Fin 3) (s : Box 4) (k : ℕ) {c : Fin 3} (h : c ≠ b) :
    planeUp b s k (Fin.succ c) = s (Fin.succ c) := by
  unfold planeUp
  rw [bump_apply_of_ne _ (fun h' ↦ h (Fin.succ_injective _ h')),
    bump_apply_of_ne _ (Fin.succ_ne_zero c)]

lemma le_planeUp (b : Fin 3) (s : Box 4) (k : ℕ) (μ : Fin 4) : s μ ≤ planeUp b s k μ :=
  (le_bump s 0 k μ).trans (le_bump (bump s 0 k) (Fin.succ b) k μ)

/-- The time side of the raised box. -/
lemma sideOf_planeUp_zero (N : ℕ) (b : Fin 3) (s : Box 4) (k : ℕ) :
    sideOf N (planeUp b s k) 0 = 2 ^ k * sideOf N s 0 := by
  change 2 ^ (planeUp b s k 0) * N = 2 ^ k * (2 ^ (s 0) * N)
  rw [planeUp_zero, pow_add]
  ring

/-- The space sides of the raised box. -/
lemma spaceSides_planeUp (N : ℕ) (b : Fin 3) (s : Box 4) (k : ℕ) :
    spaceSides N (planeUp b s k) =
      Function.update (spaceSides N s) b (2 ^ k * spaceSides N s b) := by
  funext c
  by_cases hc : c = b
  · rw [hc, Function.update_self]
    change 2 ^ (planeUp b s k (Fin.succ b)) * N = 2 ^ k * (2 ^ (s (Fin.succ b)) * N)
    rw [planeUp_succ_self, pow_add]
    ring
  · rw [Function.update_of_ne hc]
    change 2 ^ (planeUp b s k (Fin.succ c)) * N = 2 ^ (s (Fin.succ c)) * N
    rw [planeUp_succ_of_ne b s k hc]

/-- The box with the two sides of the plane at the exponent `k` and the two other sides at the
exponent `m`. -/
def squareBox (b : Fin 3) (k m : ℕ) : Box 4 := cons4 k (fun c ↦ if c = b then k else m)

lemma squareBox_zero (b : Fin 3) (k m : ℕ) : squareBox b k m 0 = k := rfl

lemma squareBox_succ (b : Fin 3) (k m : ℕ) (c : Fin 3) :
    squareBox b k m (Fin.succ c) = if c = b then k else m := rfl

lemma planeUp_squareBox (b : Fin 3) (k m : ℕ) :
    planeUp b (squareBox b 0 m) k = squareBox b k m := by
  funext μ
  refine Fin.cases ?_ (fun c ↦ ?_) μ
  · rw [planeUp_zero, squareBox_zero, squareBox_zero, zero_add]
  · by_cases hc : c = b
    · rw [hc, planeUp_succ_self, squareBox_succ, squareBox_succ, ite_eq_left rfl, ite_eq_left rfl,
        zero_add]
    · rw [planeUp_succ_of_ne b _ k hc, squareBox_succ, squareBox_succ, ite_eq_right hc,
        ite_eq_right hc]

lemma sum_ite_ne_const (b : Fin 3) (m : ℕ) : ∑ c : Fin 3, (if c = b then 0 else m) = m + m := by
  have h : ∀ c : Fin 3, (if c = b then 0 else m) + (if c = b then m else 0) = m := by
    intro c
    by_cases hc : c = b
    · rw [ite_eq_left hc, ite_eq_left hc, zero_add]
    · rw [ite_eq_right hc, ite_eq_right hc, add_zero]
  have h1 : ∑ c : Fin 3, ((if c = b then 0 else m) + (if c = b then m else 0)) = 3 * m := by
    simp only [h]
    simp
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ c : Fin 3, (if c = b then m else 0) = m := by simp
  omega

lemma sum_squareBox_zero (b : Fin 3) (m : ℕ) : ∑ μ, squareBox b 0 m μ = m + m := by
  rw [Fin.sum_univ_succ, squareBox_zero, zero_add]
  simp only [squareBox_succ]
  exact sum_ite_ne_const b m

/-- The volume of a box in units of the cube of exponent `a`, times `ε / 15`. -/
def coldTheta (s : Box 4) (a : ℕ) (ε : ℝ) : ℝ := 2 ^ (∑ μ, s μ) * (ε / (15 * 16 ^ a))

lemma coldTheta_nonneg (s : Box 4) (a : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ coldTheta s a ε := by
  unfold coldTheta
  exact mul_nonneg (by positivity) (div_nonneg hε (by positivity))

lemma coldTheta_squareBox (b : Fin 3) (m : ℕ) (ε : ℝ) :
    coldTheta (squareBox b 0 m) 0 ε = 4 ^ m * ε / 15 := by
  have h44 : (2 : ℝ) ^ (m + m) = 4 ^ m := by
    rw [pow_add, ← mul_pow]
    norm_num
  unfold coldTheta
  rw [sum_squareBox_zero, h44, pow_zero]
  ring

/-! ## Part 3. The area law -/

section AreaLaw

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The sector at the raised box is at most the power `4 ^ k` of the sector at the box: root 2181
on the boxes `sideOf N s`. -/
theorem sector_sideOf_planeUp_le_pow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (b : Fin 3) (s : Box 4) (k : ℕ)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (sideOf N (planeUp b s k)) τ ψ ≤
      (sector G (charPlaq G R) β (sideOf N s) τ ψ) ^ (4 ^ k) := by
  have h := sector_plane_iterate_le_pow G R hβ b hτc hadd hsupp ψ k (sideOf N s 0)
    (spaceSides N s) (sideOf N (planeUp b s k) 0) (spaceSides N (planeUp b s k))
    (sideOf_planeUp_zero N b s k) (spaceSides_planeUp N b s k)
  rw [sector_congr_sides G (sideOf_eq_cons4 N (planeUp b s k)) (charPlaq G R) β τ ψ,
    sector_congr_sides G (sideOf_eq_cons4 N s) (charPlaq G R) β τ ψ]
  exact h

/-- **THE AREA LAW FROM COLD CUBES.** At a coupling `β ≥ 0`, for a box `s` and the box
`planeUp b s k` with both sides of the plane raised by `k` doublings, all of whose sides (one
more doubling of the time side included) lie between the cubes of exponents `a` and `a + n`,
cubic defects at most `ε` on the cubes between them, a family of central twists in the plane and
a character `ψ ≠ 0`: the ratio of the sector of `ψ` to the sector of the trivial character at
the raised box is at most `areaBase (coldTheta s a ε) ^ (4 ^ k)`. -/
theorem fluxRatio_le_pow_of_cold_cubes {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (b : Fin 3) (s : Box 4) (k a n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : ∀ μ, a ≤ s μ) (hhigh : ∀ μ, bump (planeUp b s k) 0 1 μ ≤ a + n)
    (hcold : ∀ j, j < n → cubicDefect G R β (2 ^ (a + j) * N) ≤ ε)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (hτ0 : τ 0 = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (sideOf N (planeUp b s k)) τ ψ /
        sector G (charPlaq G R) β (sideOf N (planeUp b s k)) τ 0 ≤
      areaBase (coldTheta s a ε) ^ (4 ^ k) := by
  have hs := continuous_charPlaq G R
  have h4 : ((4 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k + k) := by
    push_cast
    rw [pow_add, ← mul_pow]
    norm_num
  -- the boxes
  have hst : ∀ μ, s μ ≤ planeUp b s k μ := le_planeUp b s k
  have hlowt : ∀ μ, a ≤ planeUp b s k μ := fun μ ↦ (hlow μ).trans (hst μ)
  have hhighs : ∀ μ, bump s 0 1 μ ≤ a + n := fun μ ↦ (bump_mono hst 0 1 μ).trans (hhigh μ)
  have hhight : ∀ μ, planeUp b s k μ ≤ a + n :=
    fun μ ↦ (le_bump (planeUp b s k) 0 1 μ).trans (hhigh μ)
  have hsum := sum_planeUp b s k
  -- the defect of the box, the defect of the raised box, the comparison of the two boxes
  have hD0 : boxDefect (logZBox G R β N) 0 s ≤ 2 * coldTheta s a ε :=
    (boxDefect_logZBox_le_of_cold_cubes G R hβ N hε a n hcold 0 s hlow hhighs).trans
      (le_of_eq (by unfold coldTheta; ring))
  have hDk : boxDefect (logZBox G R β N) 0 (planeUp b s k) ≤
      ((4 ^ k : ℕ) : ℝ) * (2 * coldTheta s a ε) := by
    have h := boxDefect_logZBox_le_of_cold_cubes G R hβ N hε a n hcold 0 (planeUp b s k)
      hlowt hhigh
    rw [hsum] at h
    exact h.trans (le_of_eq (by rw [h4]; unfold coldTheta; ring))
  have hΓ : ((4 ^ k : ℕ) : ℝ) * logZBox G R β N s - logZBox G R β N (planeUp b s k) ≤
      ((4 ^ k : ℕ) : ℝ) * coldTheta s a ε := by
    have h := scaled_logZBox_sub_le_of_cold_cubes G R hβ N hε a n hcold s (planeUp b s k)
      (k + k) hlow hhight hsum
    rw [h4]
    exact h.trans (le_of_eq (by unfold coldTheta; ring))
  -- the flux sums of the two boxes
  have hnn_s : ∀ χ : AddChar A ℂ, 0 ≤ sector G (charPlaq G R) β (sideOf N s) τ χ :=
    fun χ ↦ sector_sideOf_nonneg G R hβ N s hτc hadd χ
  have hFs := one_add_fluxSum_pos G hs β (sideOf N s) τ hτ0
  have hFt := one_add_fluxSum_pos G hs β (sideOf N (planeUp b s k)) τ hτ0
  have hfs : 1 + fluxSum G (charPlaq G R) β (sideOf N s) τ ≤
      Real.exp (2 * coldTheta s a ε) :=
    (Real.log_le_iff_le_exp hFs).mp
      ((log_one_add_fluxSum_le_boxDefect G R hβ N s hτc hadd hτ0).trans hD0)
  have hft : 1 + fluxSum G (charPlaq G R) β (sideOf N (planeUp b s k)) τ ≤
      Real.exp (2 * coldTheta s a ε) ^ (4 ^ k) := by
    rw [← Real.exp_nat_mul]
    exact (Real.log_le_iff_le_exp hFt).mp
      ((log_one_add_fluxSum_le_boxDefect G R hβ N (planeUp b s k) hτc hadd hτ0).trans hDk)
  -- the partition functions
  have hZs := wilsonPartition4D_pos G hs β (sideOf N s)
  have hZt := wilsonPartition4D_pos G hs β (sideOf N (planeUp b s k))
  have hG : wilsonPartition4D G (charPlaq G R) β (sideOf N s) ^ (4 ^ k) /
      wilsonPartition4D G (charPlaq G R) β (sideOf N (planeUp b s k)) ≤
      Real.exp (coldTheta s a ε) ^ (4 ^ k) := pow_div_le_exp_pow hZs hZt (4 ^ k) hΓ
  -- the sector of the box under the partition function
  have hw00 := sector_zero_pos G hs β (sideOf N s) τ
  have hratio := sector_div_le_fluxSum G hs β (sideOf N s) τ hnn_s hψ
  have hW0le := sector_zero_le_partition_of_nonneg G (charPlaq G R) β (sideOf N s) hτ0 hnn_s
  have hfs0 := fluxSum_nonneg_of_nonneg G hs β (sideOf N s) τ hnn_s
  have hwψ : sector G (charPlaq G R) β (sideOf N s) τ ψ ≤
      (Real.exp (2 * coldTheta s a ε) - 1) *
        wilsonPartition4D G (charPlaq G R) β (sideOf N s) :=
    calc sector G (charPlaq G R) β (sideOf N s) τ ψ
        ≤ fluxSum G (charPlaq G R) β (sideOf N s) τ *
            sector G (charPlaq G R) β (sideOf N s) τ 0 := (div_le_iff₀ hw00).mp hratio
      _ ≤ fluxSum G (charPlaq G R) β (sideOf N s) τ *
            wilsonPartition4D G (charPlaq G R) β (sideOf N s) :=
          mul_le_mul_of_nonneg_left hW0le hfs0
      _ ≤ (Real.exp (2 * coldTheta s a ε) - 1) *
            wilsonPartition4D G (charPlaq G R) β (sideOf N s) :=
          mul_le_mul_of_nonneg_right (by linarith) hZs.le
  have ha : 0 ≤ Real.exp (2 * coldTheta s a ε) - 1 := by
    have h := Real.add_one_le_exp (2 * coldTheta s a ε)
    have h0 := coldTheta_nonneg s a hε
    linarith
  have hmain := ratio_le_of_parts (4 ^ k)
    (sector_sideOf_planeUp_le_pow G R hβ N b s k hτc hadd hsupp ψ) (hnn_s ψ) hwψ ha hZt
    (wilsonPartition4D_eq_sector_mul G hs β (sideOf N (planeUp b s k)) τ hτ0) hFt hG hft
    (Real.exp_pos _).le
  have hbase : (Real.exp (2 * coldTheta s a ε) - 1) * Real.exp (coldTheta s a ε) *
      Real.exp (2 * coldTheta s a ε) = areaBase (coldTheta s a ε) := by
    unfold areaBase
    have e3 : coldTheta s a ε + 2 * coldTheta s a ε = 3 * coldTheta s a ε := by ring
    rw [mul_assoc, ← Real.exp_add, e3]
  rw [hbase] at hmain
  exact hmain

/-- Where `coldTheta s a ε ≤ 1/16` the base of the area law is at most `3 · coldTheta s a ε`. -/
theorem fluxRatio_le_three_theta_pow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (b : Fin 3) (s : Box 4) (k a n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : ∀ μ, a ≤ s μ) (hhigh : ∀ μ, bump (planeUp b s k) 0 1 μ ≤ a + n)
    (hcold : ∀ j, j < n → cubicDefect G R β (2 ^ (a + j) * N) ≤ ε)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (hτ0 : τ 0 = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) (hΘ : coldTheta s a ε ≤ 1 / 16) :
    sector G (charPlaq G R) β (sideOf N (planeUp b s k)) τ ψ /
        sector G (charPlaq G R) β (sideOf N (planeUp b s k)) τ 0 ≤
      (3 * coldTheta s a ε) ^ (4 ^ k) :=
  (fluxRatio_le_pow_of_cold_cubes G R hβ N b s k a n hε hlow hhigh hcold hτc hadd hsupp hτ0
    hψ).trans (pow_le_pow_left₀ (areaBase_nonneg (coldTheta_nonneg s a hε))
      (areaBase_le_three_mul (coldTheta_nonneg s a hε) hΘ) _)

/-- **THE AREA LAW WITH THE LOGARITHM.** On the box whose plane has the sides `2 ^ k N` and whose
two other sides are `2 ^ m N`, `k ≤ m`, with cubic defects at most `ε` on the cubes of the sides
`N, 2N, …, 2 ^ m N` at the coupling `β ≥ 0` and `4 ^ m · ε ≤ 15/16`: for a character `ψ ≠ 0`,
`sector ψ / sector 0 ≤ (4 ^ m · ε / 5) ^ (4 ^ k)`. -/
theorem fluxRatio_squareBox_le_pow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (b : Fin 3) (k m : ℕ) (hkm : k ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hcold : ∀ j, j ≤ m → cubicDefect G R β (2 ^ j * N) ≤ ε) (hsmall : 4 ^ m * ε ≤ 15 / 16)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (hτ0 : τ 0 = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ ψ /
        sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ 0 ≤
      (4 ^ m * ε / 5) ^ (4 ^ k) := by
  have hΘ := coldTheta_squareBox b m ε
  have hhigh : ∀ μ, bump (planeUp b (squareBox b 0 m) k) 0 1 μ ≤ 0 + (m + 1) := by
    rw [planeUp_squareBox]
    intro μ
    refine Fin.cases ?_ (fun c ↦ ?_) μ
    · rw [bump_apply_self, squareBox_zero]
      omega
    · rw [bump_apply_of_ne _ (Fin.succ_ne_zero c), squareBox_succ]
      split_ifs <;> omega
  have hcold' : ∀ j, j < m + 1 → cubicDefect G R β (2 ^ (0 + j) * N) ≤ ε := by
    intro j hj
    rw [zero_add]
    exact hcold j (Nat.lt_succ_iff.mp hj)
  have hΘle : coldTheta (squareBox b 0 m) 0 ε ≤ 1 / 16 := by
    rw [hΘ]
    linarith
  have key := fluxRatio_le_three_theta_pow G R hβ N b (squareBox b 0 m) k 0 (m + 1) hε
    (fun μ ↦ Nat.zero_le _) hhigh hcold' hτc hadd hsupp hτ0 hψ hΘle
  have e : 3 * (4 ^ m * ε / 15) = 4 ^ m * ε / 5 := by ring
  rw [planeUp_squareBox, hΘ, e] at key
  exact key

/-- **The free energy of the flux against the area, with the logarithm.** With
`F = - log (sector ψ / sector 0)` on the box of plane sides `2 ^ k N` and other sides `2 ^ m N`:
`F ≥ 4 ^ k · (log 5 + log (1/ε) - m · log 4)`. -/
theorem neg_log_fluxRatio_squareBox_ge {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (b : Fin 3) (k m : ℕ) (hkm : k ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hcold : ∀ j, j ≤ m → cubicDefect G R β (2 ^ j * N) ≤ ε) (hsmall : 4 ^ m * ε ≤ 15 / 16)
    {τ : A → Fin 4 → G} (hτc : ∀ x (c : Fin 3), τ x (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ x y (c : Fin 3), τ (x + y) (Fin.succ c) = τ x (Fin.succ c) * τ y (Fin.succ c))
    (hsupp : ∀ x (c : Fin 3), c ≠ b → τ x (Fin.succ c) = 1) (hτ0 : τ 0 = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0)
    (hpos : 0 < sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ ψ /
      sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ 0) :
    (4 : ℝ) ^ k * (Real.log 5 + Real.log (1 / ε) - m * Real.log 4) ≤
      -Real.log (sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ ψ /
        sector G (charPlaq G R) β (sideOf N (squareBox b k m)) τ 0) := by
  have h := fluxRatio_squareBox_le_pow G R hβ N b k m hkm hε.le hcold hsmall hτc hadd hsupp
    hτ0 hψ
  have h4m : (0 : ℝ) < 4 ^ m := by positivity
  have hlog := Real.log_le_log hpos h
  rw [Real.log_pow, Real.log_div (mul_pos h4m hε).ne' (by norm_num),
    Real.log_mul h4m.ne' hε.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hinv : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  rw [hinv]
  have e : (4 : ℝ) ^ k * (Real.log 5 + -Real.log ε - m * Real.log 4) =
      -((4 : ℝ) ^ k * (m * Real.log 4 + Real.log ε - Real.log 5)) := by ring
  rw [e]
  linarith

end AreaLaw

end

end Aperanton.AreaLawWithALogarithmForACentreFluxFromColdCubes4D
