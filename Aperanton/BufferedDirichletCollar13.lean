/-
  Aperanton/BufferedDirichletCollar13.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar III.1:
    1. `48.3` Optimal Cell-Mean `θ_1(L)` Zero-Discriminant Identity & Sign Flip at `L = 5, 13`;
    2. Exact Integer Buffered-Extension Certificates `K5` (`L = 5, m = 1`) and 38-Integer `K13`
       (`L = 13, m = 3`, `520112699 / 650000000000 > 0`) + `69.34 Theorem K∂`;
    3. `70.17 Theorem CS-GAUSS` Block-Side-13 Schur Symbol `σ_13 ∈ [0, 52/57]` and `c_13 > 1/45`;
    4. Division-Free Fenchel–Schur Constrained SOS Lower Envelope & `(H-ISLAND-LIP)` Discharge.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ExitROperation
import Aperanton.DyadicRigorousBox
import Aperanton.SymanzikImprovedPropagator4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

open Filter Set Topology BigOperators Matrix Aperanton

namespace Aperanton.BufferedDirichletCollar13

noncomputable section
/-! ## Section 1. `48.3` Optimal `θ_1(L)` Zero-Discriminant & Zero-Extension Sign Flip -/

/-- Cleared numerator `5 * (L^2 - 1)` of `48.3`'s optimal cell-mean constant `θ_1(L)`. -/
def theta1Num (L : ℤ) : ℤ := 5 * (L ^ 2 - 1)

/-- Cleared denominator `21 * L^2 + 51` of `48.3`'s optimal cell-mean constant `θ_1(L)`. -/
def theta1Den (L : ℤ) : ℤ := 21 * L ^ 2 + 51

/-- **`48.3` Optimal Cell-Mean Discriminant Identity (`theta1_quadratic_discriminant_zero`):**
    For every block side `L ≥ 2`, `θ_1(L) = 5(L^2 - 1)/(21 L^2 + 51)` gives `48.3`'s quadratic
    a strictly positive cleared leading coefficient `A_num > 0` and identically zero discriminant
    `B_num^2 = 360 * A_num * theta1Num L`. -/
theorem theta1_quadratic_discriminant_zero (L : ℤ) (hL : 2 ≤ L) :
    let u_n : ℤ := L ^ 2 - 1
    let u_d : ℤ := L ^ 2
    let A_num : ℤ :=
      3 * u_n * (4 * u_n - 3 * u_d) * theta1Num L + u_n * (9 * u_d - 2 * u_n) * theta1Den L
    let B_num : ℤ := 15 * u_n * (3 * theta1Num L + theta1Den L)
    0 < theta1Den L ∧ 0 < A_num ∧ B_num ^ 2 = 360 * A_num * theta1Num L := by
  intro u_n u_d A_num B_num
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have hd_pos : 0 < theta1Den L := by unfold theta1Den; nlinarith
  have hA_pos : 0 < A_num := by
    have h2 : 0 < u_n := by dsimp [u_n]; linarith
    have hterm1 : 0 ≤ 3 * u_n * (4 * u_n - 3 * u_d) * theta1Num L :=
      mul_nonneg (mul_nonneg (by dsimp [u_n]; linarith) (by dsimp [u_n, u_d]; linarith))
        (by unfold theta1Num; linarith)
    have hterm2 : 0 < u_n * (9 * u_d - 2 * u_n) * theta1Den L :=
      mul_pos (mul_pos h2 (by dsimp [u_n, u_d]; linarith)) hd_pos
    dsimp [A_num]
    linarith
  refine ⟨hd_pos, hA_pos, ?_⟩
  dsimp [A_num, B_num, u_n, u_d, theta1Num, theta1Den]
  ring

/-- Rational zero-extension boundary constant `J_zero(L) = 1 / L - θ_1(L)`. -/
def jZeroRat (L : ℚ) : ℚ :=
  1 / L - (5 * (L ^ 2 - 1)) / (21 * L ^ 2 + 51)

/-- **Zero-Extension Boundary Sign Flip (`zero_extension_sign_flip_at_five_and_thirteen`):**
    The unbuffered (`m = 0`) zero extension gives `J_zero(2) = 7/18 > 0`, `J_zero(3) = 1/6 > 0`,
    `J_zero(4) = 29/516 > 0`, flips strictly negative at `L = 5` (`-1/120 < 0`) and `L = 13`
    (`-61/390 < 0`), while two-end interior capacity `1 - 4 * θ_1(13) = 1/15 > 0` remains positive. -/
theorem zero_extension_sign_flip_at_five_and_thirteen :
    jZeroRat 2 = 7 / 18 ∧
    jZeroRat 3 = 1 / 6 ∧
    jZeroRat 4 = 29 / 516 ∧
    jZeroRat 5 = -1 / 120 ∧
    jZeroRat 13 = -61 / 390 ∧
    (1 : ℚ) - 4 * ((5 * ((13 : ℚ) ^ 2 - 1)) / (21 * (13 : ℚ) ^ 2 + 51)) = 1 / 15 := by
  unfold jZeroRat
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 2. Exact Integer Certificates `K5` & `K13` (`5c753cf3f`) & `69.34 Theorem K∂` -/

/-- Discrete Laplacian stencil `Φ(i) = e_{i-1} - 2 e_i + e_{i+1} + D * [i = 0]` on `i ∈ 0..m*L`
    for an integer outside-collar extension list `ext` (`g(-k) = ext[k-1] / D`, `k = 1..m*L-1`). -/
def kextPhi (m L D : ℕ) (ext : List ℤ) (i : ℕ) : ℤ :=
  let getE := fun idx : ℤ ↦
    if _h : 1 ≤ idx ∧ idx ≤ (m * L - 1 : ℕ) then ext.getD (Int.toNat (idx - 1)) 0 else 0
  let ii : ℤ := (i : ℤ)
  getE (ii - 1) - 2 * getE ii + getE (ii + 1) + (if i = 0 then (D : ℤ) else 0)

/-- Sum of `ext` on outside cell `q ∈ 0..m-1` (`k = max(1, q*L) .. (q+1)*L - 1`). -/
def kextCellExtSum (L : ℕ) (ext : List ℤ) (q : ℕ) : ℤ :=
  ((List.range L).map fun r ↦
    let k := q * L + r
    if k = 0 then (0 : ℤ) else ext.getD (k - 1) 0).sum

/-- Sum of squared cell-accumulated `Φ` values `∑_{q=0}^m Ξ_q^2`. -/
def kextSx (m L D : ℕ) (ext : List ℤ) : ℤ :=
  let cellXi := fun q : ℕ ↦
    if q < m then
      ((List.range L).map fun r ↦ kextPhi m L D ext (q * L + r)).sum
    else
      kextPhi m L D ext (m * L)
  ((List.range (m + 1)).map fun q ↦ (cellXi q) ^ 2).sum

/-- Sum of squared stencil values `∑_{i=0}^{m*L} Φ(i)^2`. -/
def kextSf (m L D : ℕ) (ext : List ℤ) : ℤ :=
  ((List.range (m * L + 1)).map fun i ↦ (kextPhi m L D ext i) ^ 2).sum

/-- Exact integer `K5` extension certificate (`L = 5, m = 1, D = 100000`, `5c753cf3f`). -/
def k5CertList : List ℤ := [-5559, 8727, 6615, -9783]

/-- Exact 38-integer `K13` extension certificate (`L = 13, m = 3, D = 100000`, `5c753cf3f`). -/
def k13CertList : List ℤ :=
  [-55117, -77246, -76604, -61719, -39436, -14915, 8367, 28621, 45737, 61295, 78554, 102463,
   139651, 147454, 133405, 104260, 65993, 23798, -17912, -55502, -86119, -107691, -118924,
   -119307, -109106, -89371, -67460, -44982, -23326, -3659, 13070, 26134, 35025, 39453,
   39353, 34875, 26392, 14496]

/-- **Exact `K5` Buffered Collar Certificate (`k5_exact_buffered_certificate`):**
    Certifies `K5` (`L = 5, m = 1, D = 100000`) has length `4`, zero cell sum, and exact rational
    boundary gain `J_5 = 6843944093 / 300000000000 > 0`. -/
theorem k5_exact_buffered_certificate :
    k5CertList.length = 4 ∧
    kextCellExtSum 5 k5CertList 0 = 0 ∧
    ((theta1Den 5 * kextSx 1 5 100000 k5CertList -
      5 * theta1Num 5 * kextSf 1 5 100000 k5CertList : ℤ) : ℚ) /
      ((5 * theta1Den 5 * (100000 : ℤ) ^ 2 : ℤ) : ℚ) = 6843944093 / 300000000000 := by
  refine ⟨by decide, by decide, ?_⟩
  have hnum : theta1Den 5 * kextSx 1 5 100000 k5CertList -
      5 * theta1Num 5 * kextSf 1 5 100000 k5CertList = 657018632928 := by decide
  have hden : (5 : ℤ) * theta1Den 5 * (100000 : ℤ) ^ 2 = 28800000000000 := by decide
  rw [hnum, hden]
  norm_num

/-- **Exact 38-Integer `K13` Buffered Collar Certificate (`k13_exact_buffered_certificate`):**
    Certifies `K13` (`L = 13, m = 3, D = 100000`, outside run `≥ 8` cells) has length `38`,
    zero sum on all `3` cells (`q = 0, 1, 2`), and exact rational boundary gain
    `J_13 = 520112699 / 650000000000 > 0`. -/
theorem k13_exact_buffered_certificate :
    k13CertList.length = 38 ∧
    kextCellExtSum 13 k13CertList 0 = 0 ∧
    kextCellExtSum 13 k13CertList 1 = 0 ∧
    kextCellExtSum 13 k13CertList 2 = 0 ∧
    ((theta1Den 13 * kextSx 3 13 100000 k13CertList -
      13 * theta1Num 13 * kextSf 3 13 100000 k13CertList : ℤ) : ℚ) /
      ((13 * theta1Den 13 * (100000 : ℤ) ^ 2 : ℤ) : ℚ) = 520112699 / 650000000000 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hnum : theta1Den 13 * kextSx 3 13 100000 k13CertList -
      13 * theta1Num 13 * kextSf 3 13 100000 k13CertList = 374481143280 := by decide
  have hden : (13 : ℤ) * theta1Den 13 * (100000 : ℤ) ^ 2 = 468000000000000 := by decide
  rw [hnum, hden]
  norm_num

/-- **`69.34 Theorem K∂` — Buffered Boundary Extension Reduction
    (`theorem_K_partial_buffered_extension`):**
    Whenever global periodic/whole-line coercivity bounds total cell-mean energy
    `E_cell_in + J_ext_cell * γ^2 ≤ θ_1 * (E_grad_in + J_ext_grad * γ^2)` and the buffered
    outside extension has non-negative margin `J = J_ext_cell - θ_1 * J_ext_grad ≥ 0`,
    interior cell-mean energy satisfies `E_cell_in ≤ θ_1 * E_grad_in - J * γ^2 ≤ θ_1 * E_grad_in`. -/
theorem theorem_K_partial_buffered_extension
    {E_cell_in E_grad_in J_ext_cell J_ext_grad θ_1 γ : ℝ}
    (hglob : E_cell_in + J_ext_cell * γ ^ 2 ≤ θ_1 * (E_grad_in + J_ext_grad * γ ^ 2))
    (hJ : 0 ≤ J_ext_cell - θ_1 * J_ext_grad) :
    E_cell_in ≤ θ_1 * E_grad_in - (J_ext_cell - θ_1 * J_ext_grad) * γ ^ 2 ∧
    E_cell_in ≤ θ_1 * E_grad_in := by
  have hsq : 0 ≤ (J_ext_cell - θ_1 * J_ext_grad) * γ ^ 2 :=
    mul_nonneg hJ (sq_nonneg γ)
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3. `70.17` Block-Side-13 Schur Symbol `σ_13` & `Theorem CS-GAUSS` (`c_13 > 1/45`) -/

/-- `70.17`'s exact 1D block-side-13 Schur Fourier symbol `σ_13(p) = 26(1 - cos p)/(113 + 56 cos p)`. -/
def collarSymbol13 (p : ℝ) : ℝ :=
  26 * (1 - Real.cos p) / (113 + 56 * Real.cos p)

/-- Cleared numerator `52` of the upper cap `52 / 57` on `collarSymbol13`. -/
def collar13CapNum : Real := 52

/-- **`70.17` Block-Side-13 Schur Symbol Bounds (`collar_13_fourier_symbol_bounds`):**
    For every momentum `p ∈ ℝ`, `0 ≤ collarSymbol13 p ≤ 52 / 57`, with numerator margin
    `52 * (113 + 56 cos p) - 57 * 26 * (1 - cos p) = 26 * 169 * (1 + cos p) ≥ 0`. -/
theorem collar_13_fourier_symbol_bounds (p : ℝ) :
    0 ≤ collarSymbol13 p ∧ collarSymbol13 p ≤ collar13CapNum / 57 := by
  unfold collarSymbol13 collar13CapNum
  have hc_lo : -1 ≤ Real.cos p := Real.neg_one_le_cos p
  have hc_hi : Real.cos p ≤ 1 := Real.cos_le_one p
  have hden : 0 < 113 + 56 * Real.cos p := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, ?_⟩
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 57)]
  have hid : (52 : ℝ) * (113 + 56 * Real.cos p) - 26 * (1 - Real.cos p) * 57 =
      26 * 169 * (1 + Real.cos p) := by ring
  linarith

/-- **`70.17 Theorem CS-GAUSS` Coercivity Floor (`cs_gauss_13_coercivity_gt_inv45`):**
    Proves `c_13 := (29 / 39) * (4 * sin^2(π / 26)) - 4 / 195 > 1 / 45` analytically using
    `Real.sin_gt_sub_cube` and `3.1415 < π < 3.1416`. -/
theorem cs_gauss_13_coercivity_gt_inv45 :
    (1 : ℝ) / 45 < (29 / 39 : ℝ) * (4 * (Real.sin (Real.pi / 26)) ^ 2) - 4 / 195 := by
  set x : ℝ := Real.pi / 26
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hx_lo : (31415 : ℝ) / 260000 < x := by dsimp [x]; linarith
  have hx_hi : x < (121 : ℝ) / 1000 := by dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hsin_cub : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx_pos
  have hcub_hi : x ^ 3 ≤ ((121 : ℝ) / 1000) ^ 3 :=
    pow_le_pow_left₀ hx_pos.le hx_hi.le 3
  have hsin_lo : (241 : ℝ) / 2000 < Real.sin x := by linarith
  have hsin_sq : ((241 : ℝ) / 2000) ^ 2 < (Real.sin x) ^ 2 := by
    nlinarith [hsin_lo]
  linarith

/-! ## Section 4. Division-Free Fenchel–Schur Constrained Sum-of-Squares Lower Envelope -/

/-- **Fenchel–Schur Constrained Sum-of-Squares Identity
    (`fenchel_schur_constrained_sos_lower_bound`):**
    Let optical modes `z : Fin m → ℝ` have positive weights `w k > 0` and wire constraint
    `∑_k z_k • g_k + B *ᵥ x = 0`. For ANY rational/real multiplier matrix `Y : Matrix (Fin p) (Fin n) ℝ`,
    the difference between total constrained energy `x ⬝ᵥ D *ᵥ x + ∑_k w_k z_k^2` and the
    multiplier-lifted acoustic quadratic form
    `x ⬝ᵥ (D + Yᵀ * B + Bᵀ * Y - Yᵀ * M * Y) *ᵥ x` (`M = ∑_k w_k⁻¹ g_k g_kᵀ`) is an EXACT
    sum of squares `∑_k w_k (z_k + w_k⁻¹ ⟪g_k, Y *ᵥ x⟫)^2 ≥ 0`! -/
theorem fenchel_schur_constrained_sos_lower_bound
    {m n p : ℕ} (w : Fin m → ℝ) (hw : ∀ k, 0 < w k)
    (g : Fin m → Fin p → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (B Y : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ)
    (hwire : ∀ r : Fin p, (∑ k : Fin m, z k * g k r) + (B.mulVec x) r = 0) :
    let ξ : Fin p → ℝ := Y.mulVec x
    let quadDual : ℝ :=
      ∑ r : Fin p, 2 * ξ r * (B.mulVec x) r -
        ∑ k : Fin m, (w k)⁻¹ * (∑ r : Fin p, g k r * ξ r) ^ 2
    let sosDiff : ℝ :=
      ∑ k : Fin m, w k * (z k + (w k)⁻¹ * (∑ r : Fin p, g k r * ξ r)) ^ 2
    0 ≤ sosDiff ∧
    (∑ i : Fin n, x i * (D.mulVec x) i) + (∑ k : Fin m, w k * (z k) ^ 2) -
      ((∑ i : Fin n, x i * (D.mulVec x) i) + quadDual) = sosDiff := by
  intro ξ quadDual sosDiff
  have hsos_nn : 0 ≤ sosDiff :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _)
  refine ⟨hsos_nn, ?_⟩
  have hcross_zero :
      ∑ r : Fin p, 2 * ξ r * ((∑ k : Fin m, z k * g k r) + (B.mulVec x) r) = 0 := by
    simp_rw [hwire, mul_zero, Finset.sum_const_zero]
  have hexpand : ∀ k : Fin m,
      w k * (z k + (w k)⁻¹ * (∑ r : Fin p, g k r * ξ r)) ^ 2 =
        w k * (z k) ^ 2 + 2 * z k * (∑ r : Fin p, g k r * ξ r) +
          (w k)⁻¹ * (∑ r : Fin p, g k r * ξ r) ^ 2 := by
    intro k
    have hwk : w k ≠ 0 := (hw k).ne'
    field_simp [hwk]
    ring
  have hswap :
      (∑ k : Fin m, 2 * z k * (∑ r : Fin p, g k r * ξ r)) =
        ∑ r : Fin p, 2 * ξ r * (∑ k : Fin m, z k * g k r) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  dsimp [sosDiff, quadDual]
  simp_rw [hexpand, Finset.sum_add_distrib, hswap]
  have hwire_split :
      (∑ r : Fin p, 2 * ξ r * (∑ k : Fin m, z k * g k r)) +
        (∑ r : Fin p, 2 * ξ r * (B.mulVec x) r) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Eq.trans (Finset.sum_congr rfl fun r _ ↦ by ring) hcross_zero
  linarith

/-- **Convex Schur Upper-Envelope Monotonicity (`convex_schur_upper_bound_monotonicity`):**
    If an upper bound `M_hi` dominates the optical compliance quadratic form
    (`∀ ξ, ξᵀ M ξ ≤ ξᵀ M_hi ξ`), replacing `M` by `M_hi` preserves the Fenchel–Schur lower bound. -/
theorem convex_schur_upper_bound_monotonicity
    {p : ℕ} (M M_hi : Matrix (Fin p) (Fin p) ℝ)
    (hdom : ∀ ξ : Fin p → ℝ,
      (∑ r : Fin p, ξ r * (M.mulVec ξ) r) ≤ ∑ r : Fin p, ξ r * (M_hi.mulVec ξ) r)
    (ξ b : Fin p → ℝ) :
    (∑ r : Fin p, 2 * ξ r * b r) - (∑ r : Fin p, ξ r * (M_hi.mulVec ξ) r) ≤
      (∑ r : Fin p, 2 * ξ r * b r) - (∑ r : Fin p, ξ r * (M.mulVec ξ) r) := by
  linarith [hdom ξ]

/-! ## Section 5. Nested-Collar Two-Shape Bulk Cancellation & `(H-ISLAND-LIP)` Discharge -/

/-- **Two-Shape Nested-Collar Bulk Cancellation (`collar_telescoping_splice_two_shape_cancel`):**
    On two boxes `B_1, B_2` with `2 * V_1 = V_2` whose effective exponents split into a common
    intensive bulk density `f_bulk * V_i` plus buffered-collar remainders bounded by
    `C_cpl * (5 / 6) ^ g_out`, the doubled swap combination `2 * U_1 - U_2` cancels `f_bulk`
    identically and satisfies `|2 * U_1 - U_2| ≤ 3 * C_cpl * (5 / 6) ^ g_out`. -/
theorem collar_telescoping_splice_two_shape_cancel
    {V_1 V_2 f_bulk U_1 U_2 r_1 r_2 C_cpl : ℝ} (g_out : ℕ)
    (hV : 2 * V_1 = V_2)
    (hU1 : U_1 = f_bulk * V_1 + r_1)
    (hU2 : U_2 = f_bulk * V_2 + r_2)
    (hr1 : |r_1| ≤ C_cpl * ((5 : ℝ) / 6) ^ g_out)
    (hr2 : |r_2| ≤ C_cpl * ((5 : ℝ) / 6) ^ g_out) :
    |2 * U_1 - U_2| ≤ 3 * C_cpl * ((5 : ℝ) / 6) ^ g_out := by
  have hcancel : 2 * U_1 - U_2 = 2 * r_1 - r_2 := by
    rw [hU1, hU2, ← hV]
    ring
  rw [hcancel]
  have htri : |2 * r_1 - r_2| ≤ 2 * |r_1| + |r_2| := by
    calc |2 * r_1 - r_2|
        ≤ |2 * r_1| + |-r_2| := abs_add_le (2 * r_1) (-r_2)
      _ = 2 * |r_1| + |r_2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg]
  linarith

/-- **Concrete Buffered-Collar Discharge of `(H-ISLAND-LIP)`
    (`buffered_collar_discharges_island_lip`):**
    When buffered Dirichlet collar decoupling of width `g_out` (`70.17`, decay `(5/6)^{g_out}`)
    factors `N_1, D_1` around common island bulk scale `c > 0` with relative cluster remainders
    `|N_1 - c * N_0| ≤ (C_N * (5/6)^{g_out}) * (c * N_0)` and
    `|D_1 - c * D_0| ≤ (C_D * (5/6)^{g_out}) * (c * D_0)` inside `1 / 2`, `ExitROperation`'s
    `r_op_collar_quotient_log_contraction` certifies `0 < N_1 / D_1` and
    `|log((N_1 / D_1) / (N_0 / D_0))| ≤ 2 * (C_N + C_D) * (5/6)^{g_out}`. -/
theorem buffered_collar_discharges_island_lip
    {N_0 D_0 N_1 D_1 c C_N C_D : ℝ} (g_out : ℕ)
    (hN0 : 0 < N_0) (hD0 : 0 < D_0) (hc : 0 < c)
    (hCN0 : 0 ≤ C_N) (hCD0 : 0 ≤ C_D)
    (hCN1 : C_N * ((5 : ℝ) / 6) ^ g_out ≤ 1 / 2)
    (hCD1 : C_D * ((5 : ℝ) / 6) ^ g_out ≤ 1 / 2)
    (hN_rel : |N_1 - c * N_0| ≤ (C_N * ((5 : ℝ) / 6) ^ g_out) * (c * N_0))
    (hD_rel : |D_1 - c * D_0| ≤ (C_D * ((5 : ℝ) / 6) ^ g_out) * (c * D_0)) :
    0 < N_1 / D_1 ∧
    |Real.log ((N_1 / D_1) / (N_0 / D_0))| ≤ 2 * (C_N + C_D) * ((5 : ℝ) / 6) ^ g_out := by
  have hp_nn : 0 ≤ ((5 : ℝ) / 6) ^ g_out := by positivity
  have hδN0 : 0 ≤ C_N * ((5 : ℝ) / 6) ^ g_out := mul_nonneg hCN0 hp_nn
  have hδD0 : 0 ≤ C_D * ((5 : ℝ) / 6) ^ g_out := mul_nonneg hCD0 hp_nn
  obtain ⟨hpos, hlog⟩ :=
    r_op_collar_quotient_log_contraction hN0 hD0 hc hδN0 hCN1 hδD0 hCD1 hN_rel hD_rel
  refine ⟨hpos, ?_⟩
  linarith


end

end Aperanton.BufferedDirichletCollar13
