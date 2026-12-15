/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
import Aperanton.LatticeSchwingerO4

/-!
# Square-Root Non-Abelian Plaquette Curvature Law `cot(π/8) = √2 + 1` and Task 6 Threshold Fix
(`Aperanton.SquareRootPlaquetteCurvatureAndTask6Fix4D`, `SRPC1`–`SRPC4`)

Implements the exact Task 6 curvature constant and small-field/coupling threshold correction of
`EXECUTION_LEDGER_MASTER_PLAN.md` (`e2245763c3`, lines 306–333; `checks/fibre_hessian_row_t.c`).

`W = 0` on tournament skew-form sum-of-squares, Lagrange cross-product norm identity, Pell
rational bounds for `√2`, and `Real.exp_one_gt_d9` exponential bounds.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`.

## What this file proves (`15` public declarations, `0` cold-box hypotheses)

1. **`SRPC1` (`two_mul_abs_plaqCrossPairing_le_sqrt2_add_one`,
   `two_mul_plaqCrossPairing_sharp_witness`):**
   Proves the bound of `e2245763c3` line 324: for any four tangent vectors
   `z : Fin 4 → Fin 3 → ℝ` and axis `u : Fin 3 → ℝ` with `normSq3 u ≤ 1`,
   `2 * |∑_{0 ≤ i < j < 4} ⟨u, z_i × z_j⟩| ≤ (√2 + 1) * ∑_{l < 4} ‖z_l‖²`, together with an
   explicit `ℝ[√2]` witness `(srpcSharpWitnessU, srpcSharpWitnessZ)` attaining exact equality
   `= (√2 + 1) * 8` (`cot(π/8) = √2 + 1` sharp).
2. **`SRPC2` (`onePlaq_sqrt_curvature_bound`, `lattice6_plaquette_sqrt_curvature_bound`):**
   Establishes `|sin α| ≤ √(2 * ε_sf)` whenever `1 - cos α ≤ ε_sf` (`0 ≤ ε_sf`), yielding the
   one-plaquette bound `(√2 + 1) * √(2 * ε_sf)` and the 6-plaquettes-per-link 4D lattice bound
   `srpcDeltaCurv ε_sf = 6 * (√2 + 1) * √(2 * ε_sf)`.
3. **`SRPC3` (`task6_corrected_sqrt_thresholds`, `task6_corrected_sqrt_thresholds_with_gauge`,
   `task6_fibre_floor_at_one_millionth`):**
   Proves at `ε_sf = 10⁻⁶` (`1 / 1000000`) that `srpcDeltaCurv (10⁻⁶) < 205 / 10000 < 1 / 36`,
   `(1 - 10⁻⁶) * (1 / 9) - srpcDeltaCurv (10⁻⁶) > 1 / 18` (welding directly into `CSHM1b`'s
   `allM0_curved_fibre_one_eighteenth_floor`), for every `β_std ≥ 17000000` (`1.7 × 10⁷`) that
   `96 * (16 * exp(-(3 / 4) * β_std * 10⁻⁶)) < 1 / (80 * exp 1)`, and for any gauge-embedding
   factor `M_gauge ≥ 1` (`∑_e ‖v_edge e‖² ≤ M_gauge * ∑_i (c_fib i)²`) that rescaling
   `ε_sf = 10⁻⁶ / M_gauge²` and `β_std ≥ 1.7 × 10⁷ * M_gauge²` preserves `< 205 / 10000 < 1 / 36`,
   `> 1 / 18`, and `< 1 / (80 * exp 1)`.
4. **`SRPC4` (`cshm_one_twelfth_exceeds_one_thirtysixth_control`):**
   Two-sided control pairing `linkHaar4D SU2Group (cube4 2) Set.univ = 1` with the explicit
   `ε_sf = 1 / 12` (`sin α = √(23 / 144)`) refutation `34 * (1 / 36) < (√2 + 1) * √(23 / 144)`.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `SquareRootPlaquetteCurvatureAndTask6Fix4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.SquareRootPlaquetteCurvatureAndTask6Fix4D

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D Aperanton.Peristrophe

noncomputable section

/-! ## Section 1 (`SRPC1`): Sharp 4-Vector Cross-Product Bound `cot(π/8) = √2 + 1` -/

/-- Three-dimensional Euclidean dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Three-dimensional squared Euclidean norm on `Fin 3 → ℝ`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

/-- Three-dimensional cross product `u × v` on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦
    if a = 0 then u 1 * v 2 - u 2 * v 1
    else if a = 1 then u 2 * v 0 - u 0 * v 2
    else u 0 * v 1 - u 1 * v 0

/-- Six-pair ordered plaquette cross-product pairing `∑_{0 ≤ i < j < 4} ⟨u, z_i × z_j⟩`. -/
def plaqCrossPairing (u : Fin 3 → ℝ) (z : Fin 4 → Fin 3 → ℝ) : ℝ :=
  dot3 u (cross3 (z 0) (z 1)) + dot3 u (cross3 (z 0) (z 2)) +
    dot3 u (cross3 (z 0) (z 3)) + dot3 u (cross3 (z 1) (z 2)) +
    dot3 u (cross3 (z 1) (z 3)) + dot3 u (cross3 (z 2) (z 3))

private lemma normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  linarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]

private lemma lagrange_cross3_le {u : Fin 3 → ℝ} (hu : normSq3 u ≤ 1) (w : Fin 3 → ℝ) :
    normSq3 (cross3 u w) ≤ normSq3 w := by
  have hid : normSq3 u * normSq3 w - normSq3 (cross3 u w) = (dot3 u w) ^ 2 := by
    unfold normSq3 dot3 cross3
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  linarith [hid, sq_nonneg (dot3 u w), mul_le_mul_of_nonneg_right hu (normSq3_nonneg w)]

private lemma tournament_four_sq_le (t0 t1 t2 t3 : ℝ) :
    (t1 + t2 + t3) ^ 2 + (-t0 + t2 + t3) ^ 2 +
      (-t0 - t1 + t3) ^ 2 + (-t0 - t1 - t2) ^ 2 ≤
    (Real.sqrt 2 + 1) ^ 2 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff :
      s2 * ((s2 + 1) ^ 2 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2) -
        ((t1 + t2 + t3) ^ 2 + (-t0 + t2 + t3) ^ 2 +
          (-t0 - t1 + t3) ^ 2 + (-t0 - t1 - t2) ^ 2)) =
      (2 * t0 - s2 * t1 + s2 * t3) ^ 2 + (2 * t2 - s2 * t1 - s2 * t3) ^ 2 := by
    linear_combination (s2 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2) +
      2 * t0 ^ 2 + 2 * t2 ^ 2) * hs2
  have hprod_nn : 0 ≤ s2 * ((s2 + 1) ^ 2 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2) -
      ((t1 + t2 + t3) ^ 2 + (-t0 + t2 + t3) ^ 2 +
        (-t0 - t1 + t3) ^ 2 + (-t0 - t1 - t2) ^ 2)) := by
    linarith [hdiff, sq_nonneg (2 * t0 - s2 * t1 + s2 * t3),
      sq_nonneg (2 * t2 - s2 * t1 - s2 * t3)]
  by_contra hlt
  push Not at hlt
  nlinarith [hs2_pos, hprod_nn]

set_option maxRecDepth 8000 in
private lemma two_mul_plaqCrossPairing_le
    (u : Fin 3 → ℝ) (hu : normSq3 u ≤ 1) (z : Fin 4 → Fin 3 → ℝ) :
    2 * plaqCrossPairing u z ≤
      (Real.sqrt 2 + 1) * ((normSq3 (z 0) + normSq3 (z 1)) +
        (normSq3 (z 2) + normSq3 (z 3))) := by
  set c : ℝ := Real.sqrt 2 + 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  let w0 : Fin 3 → ℝ := fun a ↦ z 1 a + z 2 a + z 3 a
  let w1 : Fin 3 → ℝ := fun a ↦ -z 0 a + z 2 a + z 3 a
  let w2 : Fin 3 → ℝ := fun a ↦ -z 0 a - z 1 a + z 3 a
  let w3 : Fin 3 → ℝ := fun a ↦ -z 0 a - z 1 a - z 2 a
  have hsq_sum : 0 ≤ normSq3 (fun a ↦ c * z 0 a + cross3 u w0 a) +
      normSq3 (fun a ↦ c * z 1 a + cross3 u w1 a) +
      normSq3 (fun a ↦ c * z 2 a + cross3 u w2 a) +
      normSq3 (fun a ↦ c * z 3 a + cross3 u w3 a) := by
    linarith [normSq3_nonneg (fun a ↦ c * z 0 a + cross3 u w0 a),
      normSq3_nonneg (fun a ↦ c * z 1 a + cross3 u w1 a),
      normSq3_nonneg (fun a ↦ c * z 2 a + cross3 u w2 a),
      normSq3_nonneg (fun a ↦ c * z 3 a + cross3 u w3 a)]
  have hsq : ∀ p q : Fin 3 → ℝ, normSq3 (fun a ↦ c * p a + q a) =
      c ^ 2 * normSq3 p + 2 * c * dot3 p q + normSq3 q := by
    intro p q
    simp only [normSq3, dot3]
    ring
  have hcross : dot3 (z 0) (cross3 u w0) + dot3 (z 1) (cross3 u w1) +
      dot3 (z 2) (cross3 u w2) + dot3 (z 3) (cross3 u w3) = -2 * plaqCrossPairing u z := by
    dsimp only [w0, w1, w2, w3]
    simp only [plaqCrossPairing, dot3, cross3, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hexp :
      normSq3 (fun a ↦ c * z 0 a + cross3 u w0 a) +
        normSq3 (fun a ↦ c * z 1 a + cross3 u w1 a) +
        normSq3 (fun a ↦ c * z 2 a + cross3 u w2 a) +
        normSq3 (fun a ↦ c * z 3 a + cross3 u w3 a) =
      c ^ 2 * ((normSq3 (z 0) + normSq3 (z 1)) + (normSq3 (z 2) + normSq3 (z 3))) -
        4 * c * plaqCrossPairing u z +
        (normSq3 (cross3 u w0) + normSq3 (cross3 u w1) +
          normSq3 (cross3 u w2) + normSq3 (cross3 u w3)) := by
    rw [hsq (z 0) (cross3 u w0), hsq (z 1) (cross3 u w1), hsq (z 2) (cross3 u w2),
      hsq (z 3) (cross3 u w3)]
    linear_combination (2 * c) * hcross
  have hlag : normSq3 (cross3 u w0) + normSq3 (cross3 u w1) +
      normSq3 (cross3 u w2) + normSq3 (cross3 u w3) ≤
      normSq3 w0 + normSq3 w1 + normSq3 w2 + normSq3 w3 := by
    linarith [lagrange_cross3_le hu w0, lagrange_cross3_le hu w1,
      lagrange_cross3_le hu w2, lagrange_cross3_le hu w3]
  have htour : normSq3 w0 + normSq3 w1 + normSq3 w2 + normSq3 w3 ≤
      c ^ 2 * ((normSq3 (z 0) + normSq3 (z 1)) + (normSq3 (z 2) + normSq3 (z 3))) := by
    dsimp only [w0, w1, w2, w3, c]
    unfold normSq3 dot3
    linarith [tournament_four_sq_le (z 0 0) (z 1 0) (z 2 0) (z 3 0),
      tournament_four_sq_le (z 0 1) (z 1 1) (z 2 1) (z 3 1),
      tournament_four_sq_le (z 0 2) (z 1 2) (z 2 2) (z 3 2)]
  have hdiv : 0 ≤ 2 * c * (c * ((normSq3 (z 0) + normSq3 (z 1)) +
      (normSq3 (z 2) + normSq3 (z 3))) - 2 * plaqCrossPairing u z) := by
    linarith [hsq_sum, hexp, hlag, htour]
  by_contra hlt
  push Not at hlt
  nlinarith [hc_pos, hdiv]

/-- **`SRPC1a` (`two_mul_abs_plaqCrossPairing_le_sqrt2_add_one`):**
    Sharp one-plaquette cross-product bound (`cot(π/8) = √2 + 1`): for every `u : Fin 3 → ℝ`
    with `normSq3 u ≤ 1` and `z : Fin 4 → Fin 3 → ℝ`,
    `2 * |plaqCrossPairing u z| ≤ (√2 + 1) * ∑_{l=0}^3 normSq3 (z l)`. -/
theorem two_mul_abs_plaqCrossPairing_le_sqrt2_add_one
    (u : Fin 3 → ℝ) (hu : normSq3 u ≤ 1) (z : Fin 4 → Fin 3 → ℝ) :
    2 * |plaqCrossPairing u z| ≤
      (Real.sqrt 2 + 1) * ((normSq3 (z 0) + normSq3 (z 1)) +
        (normSq3 (z 2) + normSq3 (z 3))) := by
  have hpos := two_mul_plaqCrossPairing_le u hu z
  let uneg : Fin 3 → ℝ := fun a ↦ -u a
  have huneg : normSq3 uneg ≤ 1 := by
    have heq : normSq3 uneg = normSq3 u := by unfold normSq3 dot3 uneg; ring
    linarith [heq, hu]
  have hneg0 := two_mul_plaqCrossPairing_le uneg huneg z
  have hneg_eq : plaqCrossPairing uneg z = -plaqCrossPairing u z := by
    unfold plaqCrossPairing dot3 uneg
    ring
  rw [hneg_eq] at hneg0
  rcases le_or_gt 0 (plaqCrossPairing u z) with hge | hlt
  · rw [abs_of_nonneg hge]; exact hpos
  · rw [abs_of_neg hlt]; linarith [hneg0]

/-- Unit axis `u = (0, 0, 1)` for the `SRPC1b` sharp attainment witness. -/
def srpcSharpWitnessU : Fin 3 → ℝ :=
  fun a ↦ if a = 0 then 0 else if a = 1 then 0 else 1

/-- Explicit `ℝ[√2]` 4-vector configuration attaining `(√2 + 1) * ∑ ‖z_l‖²` (`= 8(√2 + 1)`). -/
def srpcSharpWitnessZ : Fin 4 → Fin 3 → ℝ :=
  fun l a ↦
    if l = 0 then (if a = 0 then 1 else if a = 1 then 1 else 0)
    else if l = 1 then (if a = 0 then Real.sqrt 2 else 0)
    else if l = 2 then (if a = 0 then 1 else if a = 1 then -1 else 0)
    else (if a = 0 then 0 else if a = 1 then -Real.sqrt 2 else 0)

/-- **`SRPC1b` (`two_mul_plaqCrossPairing_sharp_witness`):**
    Certifies that `(srpcSharpWitnessU, srpcSharpWitnessZ)` has unit axis norm, nonzero total
    link norm `8`, and `2 * |plaqCrossPairing| = (√2 + 1) * 8`, proving `√2 + 1` is sharp. -/
theorem two_mul_plaqCrossPairing_sharp_witness :
    normSq3 srpcSharpWitnessU = 1 ∧
    ((normSq3 (srpcSharpWitnessZ 0) + normSq3 (srpcSharpWitnessZ 1)) +
      (normSq3 (srpcSharpWitnessZ 2) + normSq3 (srpcSharpWitnessZ 3))) = 8 ∧
    2 * plaqCrossPairing srpcSharpWitnessU srpcSharpWitnessZ = -(8 * (Real.sqrt 2 + 1)) ∧
    2 * |plaqCrossPairing srpcSharpWitnessU srpcSharpWitnessZ| = (Real.sqrt 2 + 1) * 8 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : normSq3 srpcSharpWitnessU = 1 := by
    unfold normSq3 dot3 srpcSharpWitnessU
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hz : ((normSq3 (srpcSharpWitnessZ 0) + normSq3 (srpcSharpWitnessZ 1)) +
      (normSq3 (srpcSharpWitnessZ 2) + normSq3 (srpcSharpWitnessZ 3))) = 8 := by
    unfold normSq3 dot3 srpcSharpWitnessZ
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linear_combination 2 * hs2
  have hp : 2 * plaqCrossPairing srpcSharpWitnessU srpcSharpWitnessZ =
      -(8 * (Real.sqrt 2 + 1)) := by
    unfold plaqCrossPairing dot3 cross3 srpcSharpWitnessU srpcSharpWitnessZ
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linear_combination -2 * hs2
  have hneg : plaqCrossPairing srpcSharpWitnessU srpcSharpWitnessZ < 0 := by
    linarith [hp, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hu, hz, hp, ?_⟩
  rw [abs_of_neg hneg]
  linarith [hp]

/-! ## Section 2 (`SRPC2`): Square-Root Plaquette & 6-Plaquette-per-Link Curvature Law -/

/-- Six-plaquettes-per-link 4D lattice square-root curvature constant `6(√2 + 1)√(2 ε_sf)`. -/
def srpcDeltaCurv (ε_sf : ℝ) : ℝ :=
  6 * (Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf)

/-- **`SRPC2a` (`onePlaq_sqrt_curvature_bound`):**
    Whenever `1 - cos α ≤ ε_sf` (`0 ≤ ε_sf`) and `normSq3 u ≤ 1`,
    `2 * |sin α * plaqCrossPairing u z| ≤ ((√2 + 1) * √(2 * ε_sf)) * ∑ normSq3 (z l)`. -/
theorem onePlaq_sqrt_curvature_bound
    (α : ℝ) (u : Fin 3 → ℝ) (z : Fin 4 → Fin 3 → ℝ) {ε_sf : ℝ}
    (hε0 : 0 ≤ ε_sf) (hcos : 1 - Real.cos α ≤ ε_sf) (hu : normSq3 u ≤ 1) :
    2 * |Real.sin α * plaqCrossPairing u z| ≤
      ((Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf)) *
        ((normSq3 (z 0) + normSq3 (z 1)) + (normSq3 (z 2) + normSq3 (z 3))) := by
  have h1p : 0 ≤ 1 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have h1p_le2 : 1 + Real.cos α ≤ 2 := by linarith [Real.cos_le_one α]
  have hsin_sq : (Real.sin α) ^ 2 ≤ 2 * ε_sf := by
    have hid : (Real.sin α) ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) := by
      linear_combination Real.sin_sq_add_cos_sq α
    rw [hid]
    calc (1 - Real.cos α) * (1 + Real.cos α)
        ≤ ε_sf * (1 + Real.cos α) := mul_le_mul_of_nonneg_right hcos h1p
      _ ≤ ε_sf * 2 := mul_le_mul_of_nonneg_left h1p_le2 hε0
      _ = 2 * ε_sf := by ring
  have habs_sin : |Real.sin α| ≤ Real.sqrt (2 * ε_sf) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsin_sq
  have hplaq := two_mul_abs_plaqCrossPairing_le_sqrt2_add_one u hu z
  rw [abs_mul]
  calc 2 * (|Real.sin α| * |plaqCrossPairing u z|)
      = |Real.sin α| * (2 * |plaqCrossPairing u z|) := by ring
    _ ≤ Real.sqrt (2 * ε_sf) *
          ((Real.sqrt 2 + 1) * ((normSq3 (z 0) + normSq3 (z 1)) +
            (normSq3 (z 2) + normSq3 (z 3)))) :=
        mul_le_mul habs_sin hplaq (by positivity) (Real.sqrt_nonneg _)
    _ = ((Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf)) *
          ((normSq3 (z 0) + normSq3 (z 1)) + (normSq3 (z 2) + normSq3 (z 3))) := by ring

/-- **`SRPC2b` (`lattice6_plaquette_sqrt_curvature_bound`):**
    Summing `SRPC2a` over any finite 4D plaquette set `P` whose link incidence satisfies
    `∑_{p} ∑_{l<4} ‖z_p(p, l)‖² ≤ 6 * ∑_{e} ‖v_edge(e)‖²` yields `srpcDeltaCurv ε_sf`. -/
theorem lattice6_plaquette_sqrt_curvature_bound
    {P E : Type*} [Fintype P] [Fintype E]
    (α : P → ℝ) (u : P → Fin 3 → ℝ) (z_p : P → Fin 4 → Fin 3 → ℝ)
    (v_edge : E → Fin 3 → ℝ) {ε_sf : ℝ} (hε0 : 0 ≤ ε_sf)
    (hcos : ∀ p : P, 1 - Real.cos (α p) ≤ ε_sf)
    (hu : ∀ p : P, normSq3 (u p) ≤ 1)
    (hinc : ∑ p : P, ((normSq3 (z_p p 0) + normSq3 (z_p p 1)) +
        (normSq3 (z_p p 2) + normSq3 (z_p p 3))) ≤
      6 * ∑ e : E, normSq3 (v_edge e)) :
    ∑ p : P, 2 * |Real.sin (α p) * plaqCrossPairing (u p) (z_p p)| ≤
      srpcDeltaCurv ε_sf * ∑ e : E, normSq3 (v_edge e) := by
  have hsum_le : ∑ p : P, 2 * |Real.sin (α p) * plaqCrossPairing (u p) (z_p p)| ≤
      ∑ p : P, ((Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf)) *
        ((normSq3 (z_p p 0) + normSq3 (z_p p 1)) +
          (normSq3 (z_p p 2) + normSq3 (z_p p 3))) :=
    Finset.sum_le_sum fun p _ ↦
      onePlaq_sqrt_curvature_bound (α p) (u p) (z_p p) hε0 (hcos p) (hu p)
  rw [← Finset.mul_sum _ _ ((Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf))] at hsum_le
  have hcoef_nn : 0 ≤ (Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf) :=
    mul_nonneg (by linarith [Real.sqrt_nonneg 2]) (Real.sqrt_nonneg _)
  calc ∑ p : P, 2 * |Real.sin (α p) * plaqCrossPairing (u p) (z_p p)|
      ≤ ((Real.sqrt 2 + 1) * Real.sqrt (2 * ε_sf)) *
          (6 * ∑ e : E, normSq3 (v_edge e)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hinc hcoef_nn)
    _ = srpcDeltaCurv ε_sf * ∑ e : E, normSq3 (v_edge e) := by
        unfold srpcDeltaCurv; ring

/-! ## Section 3 (`SRPC3` & `SRPC4`): Corrected `ε_sf = 10⁻⁶`, `β_std ≥ 1.7 × 10⁷` & Control -/

/-- **`SRPC3a` (`task6_corrected_sqrt_thresholds`):**
    Proves the corrected numerical thresholds of `EXECUTION_LEDGER_MASTER_PLAN.md` (`e2245763c3`,
    lines 330–333): at `ε_sf = 10⁻⁶`, `srpcDeltaCurv (10⁻⁶) < 205 / 10000 < 1 / 36`, the curved
    fibre constant exceeds `1 / 18`, and for all `β_std ≥ 1.7 × 10⁷` the `96`-plaquette `GD2`
    tail is strictly `< 1 / (80 * exp 1)`. -/
theorem task6_corrected_sqrt_thresholds
    {β_std : ℝ} (hβ : (17000000 : ℝ) ≤ β_std) :
    srpcDeltaCurv (1 / 1000000 : ℝ) < 205 / 10000 ∧
    (205 / 10000 : ℝ) < 1 / 36 ∧
    (1 - (1 / 1000000 : ℝ)) * (1 / 9 : ℝ) - srpcDeltaCurv (1 / 1000000 : ℝ) > 1 / 18 ∧
    96 * (16 * Real.exp (-(3 / 4 : ℝ) * β_std * (1 / 1000000 : ℝ))) <
      1 / (80 * Real.exp 1) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_mil : Real.sqrt (2 * (1 / 1000000 : ℝ)) = Real.sqrt 2 * (1 / 1000 : ℝ) := by
    have hpos : 0 ≤ Real.sqrt 2 * (1 / 1000 : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg 2) (by norm_num)
    rw [← Real.sqrt_sq hpos]
    congr 1
    linear_combination (1 / 1000000 : ℝ) * hs2.symm
  have hdel_eq : srpcDeltaCurv (1 / 1000000 : ℝ) = (12 + 6 * Real.sqrt 2) / 1000 := by
    unfold srpcDeltaCurv
    rw [hsqrt_mil]
    linear_combination (6 / 1000 : ℝ) * hs2
  have hs2_lt : Real.sqrt 2 < 17 / 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdel_lt : srpcDeltaCurv (1 / 1000000 : ℝ) < 205 / 10000 := by
    rw [hdel_eq]; linarith [hs2_lt]
  refine ⟨hdel_lt, by norm_num, by linarith [hdel_lt], ?_⟩
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow47 : (122880 : ℝ) ^ 4 < (Real.exp 1) ^ 47 := by
    have hnum : (122880 : ℝ) ^ 4 < (2718 / 1000 : ℝ) ^ 47 := by norm_num
    exact hnum.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  have hexp47 : (Real.exp 1) ^ 47 = (Real.exp (47 / 4 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; norm_num
  rw [hexp47] at hpow47
  have h122_lt : (122880 : ℝ) < Real.exp (47 / 4 : ℝ) := by
    by_contra hge
    push Not at hge
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hge 4
    linarith [hpow47, hp]
  have hprod_lt : (122880 : ℝ) * Real.exp 1 < Real.exp (51 / 4 : ℝ) := by
    have h51 : Real.exp (51 / 4 : ℝ) = Real.exp (47 / 4 : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [h51]
    exact mul_lt_mul_of_pos_right h122_lt (Real.exp_pos 1)
  have hexp_ge : Real.exp (51 / 4 : ℝ) ≤
      Real.exp ((3 / 4 : ℝ) * β_std * (1 / 1000000 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [hβ])
  have hlt : (122880 : ℝ) * Real.exp 1 <
      Real.exp ((3 / 4 : ℝ) * β_std * (1 / 1000000 : ℝ)) :=
    hprod_lt.trans_le hexp_ge
  have hneg : -(3 / 4 : ℝ) * β_std * (1 / 1000000 : ℝ) =
      -((3 / 4 : ℝ) * β_std * (1 / 1000000 : ℝ)) := by ring
  rw [hneg, Real.exp_neg]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : (Real.exp ((3 / 4 : ℝ) * β_std * (1 / 1000000 : ℝ)))⁻¹ <
      ((122880 : ℝ) * Real.exp 1)⁻¹ :=
    inv_strictAnti₀ (by positivity) hlt
  have hrhs_eq : 96 * (16 * ((122880 : ℝ) * Real.exp 1)⁻¹) = 1 / (80 * Real.exp 1) := by
    field_simp [he1_pos.ne']
    ring
  linarith [hinv, hrhs_eq]

/-- **`SRPC3b` (`task6_corrected_sqrt_thresholds_with_gauge`):**
    Discharges `e2245763c3` line 331's gauge-embedding factor (`M_gauge ≥ 1` where
    `∑_e ‖v_edge e‖² ≤ M_gauge * ∑_i (c_fib i)²`; `M_gauge = 1` on orthonormal transverse fibres):
    at `ε_sf = (1 / 1000000) / M_gauge ^ 2` and `β_std ≥ 17000000 * M_gauge ^ 2`,
    `M_gauge * srpcDeltaCurv ε_sf = srpcDeltaCurv (10⁻⁶) < 205 / 10000 < 1 / 36`, the curved
    fibre constant exceeds `1 / 18`, and the `96`-plaquette `GD2` tail is `< 1 / (80 * exp 1)`. -/
theorem task6_corrected_sqrt_thresholds_with_gauge
    {M_gauge β_std : ℝ} (hM : 1 ≤ M_gauge) (hβ : (17000000 : ℝ) * M_gauge ^ 2 ≤ β_std) :
    let ε_sf := (1 / 1000000 : ℝ) / M_gauge ^ 2
    M_gauge * srpcDeltaCurv ε_sf = srpcDeltaCurv (1 / 1000000 : ℝ) ∧
    M_gauge * srpcDeltaCurv ε_sf < 205 / 10000 ∧
    (1 - ε_sf) * (1 / 9 : ℝ) - M_gauge * srpcDeltaCurv ε_sf > 1 / 18 ∧
    96 * (16 * Real.exp (-(3 / 4 : ℝ) * β_std * ε_sf)) < 1 / (80 * Real.exp 1) := by
  intro ε_sf
  have hM_pos : 0 < M_gauge := zero_lt_one.trans_le hM
  have hM_ne : M_gauge ≠ 0 := hM_pos.ne'
  have hsqrt_scale :
      Real.sqrt (2 * ε_sf) = Real.sqrt (2 * (1 / 1000000 : ℝ)) / M_gauge := by
    have hpos : 0 ≤ Real.sqrt (2 * (1 / 1000000 : ℝ)) / M_gauge :=
      div_nonneg (Real.sqrt_nonneg _) hM_pos.le
    rw [← Real.sqrt_sq hpos]
    congr 1
    dsimp only [ε_sf]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hdel_eq : M_gauge * srpcDeltaCurv ε_sf = srpcDeltaCurv (1 / 1000000 : ℝ) := by
    unfold srpcDeltaCurv
    rw [hsqrt_scale]
    field_simp [hM_ne]
  have hε_le : ε_sf ≤ 1 / 1000000 :=
    div_le_self (by norm_num) (one_le_pow₀ hM)
  have hβ_div : (17000000 : ℝ) ≤ β_std / M_gauge ^ 2 :=
    (le_div_iff₀ (pow_pos hM_pos 2)).mpr hβ
  have hbase := task6_corrected_sqrt_thresholds hβ_div
  have hexp_eq : -(3 / 4 : ℝ) * β_std * ε_sf =
      -(3 / 4 : ℝ) * (β_std / M_gauge ^ 2) * (1 / 1000000 : ℝ) := by
    dsimp only [ε_sf]; ring
  refine ⟨hdel_eq, ?_, ?_, ?_⟩
  · rw [hdel_eq]; exact hbase.1
  · rw [hdel_eq]; linarith [hbase.2.2.1, hε_le]
  · rw [hexp_eq]; exact hbase.2.2.2

/-- **`SRPC3c` (`task6_fibre_floor_at_one_millionth`):**
    Welds `SRPC3a` into `CSHM1b` (`allM0_curved_fibre_one_eighteenth_floor`) at the corrected
    threshold `ε_sf = 10⁻⁶` with `δ_curv = srpcDeltaCurv (10⁻⁶)`. -/
theorem task6_fibre_floor_at_one_millionth
    {B Nbr P F₀ : Type*} [Fintype B] [Fintype Nbr] [Fintype P] [Fintype F₀]
    (D₀ Y : P → F₀ → ℝ) (D_nbr : Nbr → P → F₀ → ℝ)
    (nbr : B → Nbr → B) (curl : B → P → ℝ) (c_fib : B → F₀ → ℝ)
    (Q_curv : B → ℝ)
    (hcurl : ∀ (b : B) (p : P),
      curl b p =
        ∑ i : F₀, D₀ p i * c_fib b i +
          ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j)
    (horth : ∀ (r : Nbr) (j i : F₀), ∑ p : P, D_nbr r p j * Y p i = 0)
    (hpsd : ∀ c₀ : F₀ → ℝ,
      (1 / 9 : ℝ) * ∑ i : F₀, (c₀ i) ^ 2 ≤
        ∑ i : F₀, ∑ j : F₀, c₀ i * cshmDualMatrix D₀ Y i j * c₀ j)
    (hcurv : ∀ b : B,
      (1 - (1 / 1000000 : ℝ)) * (∑ p : P, (curl b p) ^ 2) -
        srpcDeltaCurv (1 / 1000000 : ℝ) * (∑ i : F₀, (c_fib b i) ^ 2) ≤ Q_curv b) :
    (1 / 18 : ℝ) * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤ ∑ b : B, Q_curv b := by
  have hth := task6_corrected_sqrt_thresholds (β_std := 17000000) le_rfl
  have hdel : srpcDeltaCurv (1 / 1000000 : ℝ) ≤ 1 / 36 := (hth.1.trans hth.2.1).le
  exact allM0_curved_fibre_one_eighteenth_floor D₀ Y D_nbr nbr curl c_fib Q_curv
    (by norm_num) hdel hcurl horth hpsd hcurv

/-- **`SRPC4` (`cshm_one_twelfth_exceeds_one_thirtysixth_control`):**
    Two-sided control: `linkHaar4D SU2Group (cube4 2) Set.univ = 1` while at `ε_sf = 1 / 12`
    (`1 - cos α = 1 / 12 ⟹ sin² α = 23 / 144`) the sharp 1-plaquette curvature ratio exceeds
    `34 * (1 / 36)` (`> 1 / 36`), confirming `e2245763c3`'s refutation of `(1/12, 1/36)`. -/
theorem cshm_one_twelfth_exceeds_one_thirtysixth_control :
    linkHaar4D SU2Group (cube4 2) Set.univ = 1 ∧
    34 * (1 / 36 : ℝ) < (Real.sqrt 2 + 1) * Real.sqrt (23 / 144 : ℝ) := by
  refine ⟨measure_univ, ?_⟩
  have hs2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs23_gt : (479 / 1200 : ℝ) < Real.sqrt (23 / 144 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 479 / 1200)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod : (1414 / 1000 + 1 : ℝ) * (479 / 1200 : ℝ) <
      (Real.sqrt 2 + 1) * Real.sqrt (23 / 144 : ℝ) := by
    calc (1414 / 1000 + 1 : ℝ) * (479 / 1200 : ℝ)
        < (Real.sqrt 2 + 1) * (479 / 1200 : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith [hs2_gt]) (by norm_num)
      _ < (Real.sqrt 2 + 1) * Real.sqrt (23 / 144 : ℝ) :=
          mul_lt_mul_of_pos_left hs23_gt (by linarith [hs2_gt])
  linarith [hprod]

end

end Aperanton.SquareRootPlaquetteCurvatureAndTask6Fix4D
