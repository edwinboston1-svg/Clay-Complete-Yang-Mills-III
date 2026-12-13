/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Fourier-Free Open-Patch Balaban Fibre Coercivity, Rational `LDL^T` Soundness, and Coupled
  2-Channel `(β_k, φ_kp(k))` Banach-Tube Crossing
(`Aperanton.FourierFreeBalabanFibreGapAndCert4D`, `FFBF1`–`FFBF4`)

Strict-hygiene repaired edition of `UNB §109` (`0` errors / `0` warnings under
`-DwarningAsError=true` + `-Dweak.linter.mathlibStandardSet=true`, `≤ 100` chars/line):
1. **`FFBF1` (`quadForm_lower_of_ldl_real`, `quadForm_weighted_lower_of_rat_ldl`):**
   Self-contained `ℚ`/`ℝ` `LDL^T` quadratic-form lower bound (`M = γ I + L D L^T` with `D ≥ 0`
   implies `γ ∑_i x_i^2 ≤ x^T M x` and `(γ / G_max) ∑_i G_i x_i^2 ≤ x^T M x`).
2. **`FFBF2` (`schurDualMatrix`, `openPatch_dual_witness_schur_lower_bound`):**
   Proves without matrix inversion that for ANY open-window coboundary split `(D₀, D_ext)` and dual
   witness `Y` satisfying `D_ext^T Y = 0`, `γ_win ∑_i (c₀ i)^2 ≤ c₀^T S_Y c₀` implies
   `γ_win ∑_i (c₀ i)^2 ≤ ∑_p (D₀ c₀ + D_ext c_ext)_p^2` uniformly over **all** `c_ext`.
3. **`FFBF3` (`allTorus_fibre_coercivity_of_patch_bound`):**
   Proves by fiberwise counting over torus plaquettes (`overlap ≤ m_cov`) that a single finite-patch
   bound `γ_win` implies `(γ_win / m_cov) ∑_{b, i} (c_fib b i)^2 ≤ ∑_q (curl q)^2` on **every**
   torus `B = (ℤ/M₀ℤ)^4` with **zero** Bloch–Floquet / Fourier transform.
4. **`FFBF4` (`kpTubeCeiling`, `kpTubeCeiling_step_invariant`,
   `coupled_twoChannel_banachTube_crossing`):**
   Upgrades the 1D schedule step to a concrete 2-channel RG Banach tube `(β, φ) ∈ ℝ × ℝ`.

## Candor (`Law 51`)
`W = 0` on `LDL^T` sum-of-squares, Cauchy/square-completion duality, fiberwise counting, and
monotone 2-channel induction. `(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`) are not proved.
`CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not
proved. Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.FourierFreeBalabanFibreGapAndCert4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators

noncomputable section

/-! ## Section 1 (`FFBF1`): Self-Contained Real & Rational `LDL^T` Quadratic-Form Soundness -/

private lemma sum_diag_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ) (x : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, x i * (if i = j then γ else 0) * x j) = γ * ∑ i : ι, (x i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]; ring
  · intro j _ hji
    have hij : i ≠ j := fun h ↦ hji h.symm
    simp [hij]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_ldl_sq {ι : Type*} [Fintype ι] (L : ι → ι → ℝ) (d x : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, x i * (∑ k : ι, L i k * d k * L j k) * x j) =
      ∑ k : ι, d k * (∑ i : ι, L i k * x i) ^ 2 := by
  have hterm : ∀ k : ι,
      d k * (∑ i : ι, L i k * x i) ^ 2 =
        ∑ i : ι, ∑ j : ι, x i * (L i k * d k * L j k) * x j := fun k ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc ∑ i : ι, ∑ j : ι, x i * (∑ k : ι, L i k * d k * L j k) * x j
      = ∑ i : ι, ∑ j : ι, ∑ k : ι, x i * (L i k * d k * L j k) * x j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, x i * (L i k * d k * L j k) * x j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, x i * (L i k * d k * L j k) * x j := Finset.sum_comm
    _ = ∑ k : ι, d k * (∑ i : ι, L i k * x i) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ (hterm k).symm

/-- **`FFBF1a` (`quadForm_lower_of_ldl_real`):**
    Exact real `LDL^T` quadratic-form lower bound `M = γ I + L D L^T` (`D ≥ 0`). -/
theorem quadForm_lower_of_ldl_real
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L : ι → ι → ℝ) (d : ι → ℝ) (γ : ℝ)
    (hd : ∀ k : ι, 0 ≤ d k)
    (hM : ∀ i j : ι, M i j = (if i = j then γ else 0) + ∑ k : ι, L i k * d k * L j k)
    (x : ι → ℝ) :
    γ * ∑ i : ι, (x i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, x i * M i j * x j := by
  have heq : (∑ i : ι, ∑ j : ι, x i * M i j * x j) =
      γ * ∑ i : ι, (x i) ^ 2 + ∑ k : ι, d k * (∑ i : ι, L i k * x i) ^ 2 := by
    rw [← sum_diag_sq γ x, ← sum_ldl_sq L d x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM i j]; ring
  rw [heq]
  have hnn : 0 ≤ ∑ k : ι, d k * (∑ i : ι, L i k * x i) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd k) (sq_nonneg _)
  linarith

/-- **`FFBF1b` (`quadForm_weighted_lower_of_rat_ldl`):**
    Rational `LDL^T` certificate `M_Q = γ_Q I + L_Q D_Q L_Q^T` (`0 ≤ γ_Q`, `D_Q ≥ 0` in `ℚ`) lifted
    to a Gram-weighted real quadratic bound `(γ_Q / G_max) ∑_i G_i x_i^2 ≤ x^T M_Q x` whenever
    `0 ≤ G_i ≤ G_max` and `0 < G_max` (avoiding irrational `√(j(j+1))` normalizations!). -/
theorem quadForm_weighted_lower_of_rat_ldl
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_Q L_Q : ι → ι → ℚ) (d_Q : ι → ℚ) (γ_Q : ℚ)
    (hγ : 0 ≤ γ_Q) (hd : ∀ k : ι, 0 ≤ d_Q k)
    (hM : ∀ i j : ι, M_Q i j = (if i = j then γ_Q else 0) + ∑ k : ι, L_Q i k * d_Q k * L_Q j k)
    (G_diag : ι → ℝ) {G_max : ℝ} (hGmax : 0 < G_max)
    (hG_le : ∀ i : ι, G_diag i ≤ G_max)
    (x : ι → ℝ) :
    ((γ_Q : ℝ) / G_max) * ∑ i : ι, G_diag i * (x i) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, x i * (M_Q i j : ℝ) * x j := by
  have h1 : (γ_Q : ℝ) * ∑ i : ι, (x i) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, x i * (M_Q i j : ℝ) * x j := by
    refine quadForm_lower_of_ldl_real (fun i j ↦ (M_Q i j : ℝ)) (fun i k ↦ (L_Q i k : ℝ))
      (fun k ↦ (d_Q k : ℝ)) (γ_Q : ℝ) (fun k ↦ by exact_mod_cast hd k) (fun i j ↦ ?_) x
    have hq : (M_Q i j : ℝ) = ((if i = j then γ_Q else 0 : ℚ) : ℝ) +
        ∑ k : ι, (L_Q i k : ℝ) * (d_Q k : ℝ) * (L_Q j k : ℝ) := by
      exact_mod_cast hM i j
    rw [hq]
    by_cases hij : i = j <;> simp [hij]
  have hsum_G : ∑ i : ι, G_diag i * (x i) ^ 2 ≤ G_max * ∑ i : ι, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hG_le i) (sq_nonneg _)
  have hγ_real : (0 : ℝ) ≤ (γ_Q : ℝ) := by exact_mod_cast hγ
  have hdiv : ((γ_Q : ℝ) / G_max) * ∑ i : ι, G_diag i * (x i) ^ 2 ≤
      (γ_Q : ℝ) * ∑ i : ι, (x i) ^ 2 := by
    calc ((γ_Q : ℝ) / G_max) * ∑ i : ι, G_diag i * (x i) ^ 2
        ≤ ((γ_Q : ℝ) / G_max) * (G_max * ∑ i : ι, (x i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_G (div_nonneg hγ_real hGmax.le)
      _ = (γ_Q : ℝ) * ∑ i : ι, (x i) ^ 2 := by
          rw [← mul_assoc, div_mul_cancel₀ (γ_Q : ℝ) hGmax.ne']
  exact hdiv.trans h1

/-! ## Section 2 (`FFBF2`): Inversion-Free Dual-Plaquette Open-Patch Schur Certificate -/

/-- The `F₀ × F₀` symmetric dual-plaquette matrix `S_Y = Y^T D₀ + D₀^T Y - Y^T Y`. -/
def schurDualMatrix {P F₀ : Type*} [Fintype P] (D₀ Y : P → F₀ → ℝ) (i j : F₀) : ℝ :=
  ∑ p : P, (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j)

/-- **`FFBF2` (`openPatch_dual_witness_schur_lower_bound`):**
    For any open-patch coboundary split `(D₀, D_ext)` and dual witness `Y : P → F₀ → ℝ` satisfying
    `D_ext^T Y = 0`, any lower bound `γ_win ∑_i (c₀ i)^2 ≤ c₀^T S_Y c₀` holds uniformly for the
    full open-window plaquette energy `∑_p (D₀ c₀ + D_ext c_ext)_p^2` over **all** `c_ext`. -/
theorem openPatch_dual_witness_schur_lower_bound
    {P F₀ F_ext : Type*} [Fintype P] [Fintype F₀] [Fintype F_ext]
    (D₀ Y : P → F₀ → ℝ) (D_ext : P → F_ext → ℝ) (γ_win : ℝ)
    (horth : ∀ (e : F_ext) (i : F₀), ∑ p : P, D_ext p e * Y p i = 0)
    (hpsd : ∀ c₀ : F₀ → ℝ,
      γ_win * ∑ i : F₀, (c₀ i) ^ 2 ≤
        ∑ i : F₀, ∑ j : F₀, c₀ i * schurDualMatrix D₀ Y i j * c₀ j)
    (c₀ : F₀ → ℝ) (c_ext : F_ext → ℝ) :
    γ_win * ∑ i : F₀, (c₀ i) ^ 2 ≤
      ∑ p : P, (∑ i : F₀, D₀ p i * c₀ i + ∑ e : F_ext, D_ext p e * c_ext e) ^ 2 := by
  let A : P → ℝ := fun p ↦ ∑ i : F₀, D₀ p i * c₀ i
  let E : P → ℝ := fun p ↦ ∑ e : F_ext, D_ext p e * c_ext e
  let Q : P → ℝ := fun p ↦ ∑ i : F₀, Y p i * c₀ i
  have hcross : ∑ p : P, E p * Q p = 0 := by
    calc ∑ p : P, E p * Q p
        = ∑ p : P, ∑ e : F_ext, ∑ i : F₀, c_ext e * (D_ext p e * Y p i) * c₀ i :=
            Finset.sum_congr rfl fun p _ ↦ by
              dsimp only [E, Q]
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ e : F_ext, ∑ p : P, ∑ i : F₀, c_ext e * (D_ext p e * Y p i) * c₀ i := Finset.sum_comm
      _ = ∑ e : F_ext, ∑ i : F₀, ∑ p : P, c_ext e * (D_ext p e * Y p i) * c₀ i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e : F_ext, ∑ i : F₀, c_ext e * (∑ p : P, D_ext p e * Y p i) * c₀ i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            rw [horth e i]; ring
  have hquad :
      (∑ i : F₀, ∑ j : F₀, c₀ i * schurDualMatrix D₀ Y i j * c₀ j) =
        ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) := by
    calc ∑ i : F₀, ∑ j : F₀, c₀ i * schurDualMatrix D₀ Y i j * c₀ j
        = ∑ i : F₀, ∑ j : F₀, ∑ p : P,
            c₀ i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c₀ j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              unfold schurDualMatrix; rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : F₀, ∑ p : P, ∑ j : F₀,
            c₀ i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c₀ j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : P, ∑ i : F₀, ∑ j : F₀,
            c₀ i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c₀ j := Finset.sum_comm
      _ = ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hpt : ∀ i j : F₀,
                c₀ i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c₀ j =
                  (Y p i * c₀ i) * (D₀ p j * c₀ j) +
                    (D₀ p i * c₀ i) * (Y p j * c₀ j) -
                    (Y p i * c₀ i) * (Y p j * c₀ j) := fun _ _ ↦ by ring
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
            dsimp only [A, Q]
            ring
  have hsq_diff :
      (∑ p : P, (A p + E p) ^ 2) - ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) =
        ∑ p : P, (A p + E p - Q p) ^ 2 := by
    have hpt : ∀ p : P,
        (A p + E p) ^ 2 - (2 * A p * Q p - (Q p) ^ 2) =
          (A p + E p - Q p) ^ 2 + 2 * (E p * Q p) := fun _ ↦ by ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ ↦ hpt p,
      Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hnn : 0 ≤ ∑ p : P, (A p + E p - Q p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpsd_c := hpsd c₀
  rw [hquad] at hpsd_c
  dsimp only [A, E] at hsq_diff ⊢
  linarith

/-! ## Section 3 (`FFBF3`): Fourier-Free All-`M₀` Global Torus Fibre Coercivity -/

/-- **`FFBF3` (`allTorus_fibre_coercivity_of_patch_bound`):**
    Summing a local open-patch lower bound `γ_win` across any finite block index set `B` with
    plaquette overlap multiplicity `≤ m_cov` (`0 < m_cov`) establishes global torus fibre coercivity
    `(γ_win / m_cov) ∑_{b, i} (c_fib b i)^2 ≤ ∑_q (curl q)^2` with zero Fourier analysis. -/
theorem allTorus_fibre_coercivity_of_patch_bound
    {B P F₀ QTorus : Type*} [Fintype B] [Fintype P] [Fintype F₀] [Fintype QTorus]
    [DecidableEq QTorus]
    (emb : B → P → QTorus) {m_cov : ℕ} (hm_pos : 0 < m_cov)
    (hcov : ∀ q : QTorus,
      (Finset.univ.filter (fun bp : B × P ↦ emb bp.1 bp.2 = q)).card ≤ m_cov)
    (curl : QTorus → ℝ) (c_fib : B → F₀ → ℝ) (γ_win : ℝ)
    (hpatch : ∀ b : B, γ_win * ∑ i : F₀, (c_fib b i) ^ 2 ≤ ∑ p : P, (curl (emb b p)) ^ 2) :
    (γ_win / (m_cov : ℝ)) * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤
      ∑ q : QTorus, (curl q) ^ 2 := by
  have hm_real : (0 : ℝ) < (m_cov : ℝ) := Nat.cast_pos.mpr hm_pos
  have hsum_b :
      γ_win * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤
        ∑ bp : B × P, (curl (emb bp.1 bp.2)) ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun b _ ↦ hpatch b).trans_eq ?_
    exact (Fintype.sum_prod_type' fun b p ↦ (curl (emb b p)) ^ 2).symm
  have hfib :
      (∑ bp : B × P, (curl (emb bp.1 bp.2)) ^ 2) =
        ∑ q : QTorus,
          ((Finset.univ.filter (fun bp : B × P ↦ emb bp.1 bp.2 = q)).card : ℝ) * (curl q) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun bp : B × P ↦ emb bp.1 bp.2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcongr : ∀ bp ∈ Finset.univ.filter (fun bp : B × P ↦ emb bp.1 bp.2 = q),
        (curl (emb bp.1 bp.2)) ^ 2 = (curl q) ^ 2 := fun bp hbp ↦ by
      rw [(Finset.mem_filter.mp hbp).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcov_le :
      (∑ q : QTorus,
          ((Finset.univ.filter (fun bp : B × P ↦ emb bp.1 bp.2 = q)).card : ℝ) * (curl q) ^ 2) ≤
        (m_cov : ℝ) * ∑ q : QTorus, (curl q) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hc : ((Finset.univ.filter (fun bp : B × P ↦ emb bp.1 bp.2 = q)).card : ℝ) ≤ (m_cov : ℝ) :=
      Nat.cast_le.mpr (hcov q)
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have htot : γ_win * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤
      (m_cov : ℝ) * ∑ q : QTorus, (curl q) ^ 2 :=
    hsum_b.trans (hfib.le.trans hcov_le)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm_real]
  linarith

/-! ## Section 4 (`FFBF4`): Coupled 2-Channel `(β_k, φ_kp(k))` Banach-Tube Invariance & Crossing -/

/-- Monotone UV polymer ceiling `(1 - θ)⁻¹ * (C_pert / β^2 + C_lf * exp(-c_sf * β))`. -/
def kpTubeCeiling (θ C_pert C_lf c_sf β : ℝ) : ℝ :=
  (1 - θ)⁻¹ * (C_pert / β ^ 2 + C_lf * Real.exp (-(c_sf * β)))

/-- Antitonicity of `kpTubeCeiling` on `(0, ∞)`. -/
theorem kpTubeCeiling_anti_on_pos
    {θ C_pert C_lf c_sf β' β : ℝ}
    (hθ_lt : θ < 1) (hCp : 0 ≤ C_pert) (hCl : 0 ≤ C_lf) (hcs : 0 ≤ c_sf)
    (hβ'_pos : 0 < β') (hβ'_le : β' ≤ β) :
    kpTubeCeiling θ C_pert C_lf c_sf β ≤ kpTubeCeiling θ C_pert C_lf c_sf β' := by
  unfold kpTubeCeiling
  have h1θ : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (by linarith)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h1θ
  · have hsq_pos : 0 < β' ^ 2 := sq_pos_of_pos hβ'_pos
    have hsq_le : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'_pos.le hβ'_le 2
    exact div_le_div_of_nonneg_left hCp hsq_pos hsq_le
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCl
    have hm := mul_le_mul_of_nonneg_left hβ'_le hcs
    linarith

/-- **`FFBF4a` (`kpTubeCeiling_step_invariant`):**
    Because asymptotic-freedom steps satisfy `0 < β' ≤ β`, the coupled polymer recursion
    `φ' ≤ θ * φ + C_pert / β^2 + C_lf * exp(-c_sf * β)` preserves `0 ≤ φ ≤ kpTubeCeiling ... β`
    **unconditionally** without any step-size smallness assumption! -/
theorem kpTubeCeiling_step_invariant
    {θ C_pert C_lf c_sf β β' φ φ' : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hCp : 0 ≤ C_pert) (hCl : 0 ≤ C_lf) (hcs : 0 ≤ c_sf)
    (hβ'_pos : 0 < β') (hβ'_le : β' ≤ β)
    (hφ_le : φ ≤ kpTubeCeiling θ C_pert C_lf c_sf β)
    (hφ'_step : φ' ≤ θ * φ + C_pert / β ^ 2 + C_lf * Real.exp (-(c_sf * β))) :
    φ' ≤ kpTubeCeiling θ C_pert C_lf c_sf β' := by
  have hsub_pos : 0 < 1 - θ := by linarith
  set src := C_pert / β ^ 2 + C_lf * Real.exp (-(c_sf * β))
  have h1 : φ' ≤ kpTubeCeiling θ C_pert C_lf c_sf β := by
    unfold kpTubeCeiling at hφ_le ⊢
    have hmul : θ * φ ≤ θ * ((1 - θ)⁻¹ * src) := mul_le_mul_of_nonneg_left hφ_le hθ_nn
    have hcomb : θ * ((1 - θ)⁻¹ * src) + src = (1 - θ)⁻¹ * src := by
      field_simp [hsub_pos.ne']
      ring
    linarith
  exact h1.trans (kpTubeCeiling_anti_on_pos hθ_lt hCp hCl hcs hβ'_pos hβ'_le)

private lemma twoChannel_uv_iterate
    (step : ℝ × ℝ → ℝ × ℝ)
    {θ C_pert C_lf c_sf β_UV b_uv : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hCp : 0 ≤ C_pert) (hCl : 0 ≤ C_lf) (hcs : 0 ≤ c_sf)
    (hβ_pos_step : ∀ p : ℝ × ℝ, β_UV ≤ p.1 → 0 ≤ p.2 →
      p.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p.1 → 0 < (step p).1)
    (hβ_drop : ∀ p : ℝ × ℝ, β_UV ≤ p.1 → 0 ≤ p.2 →
      p.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p.1 →
      (step p).1 ≤ p.1 - b_uv)
    (hφ_step : ∀ p : ℝ × ℝ, β_UV ≤ p.1 → 0 ≤ p.2 →
      p.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p.1 →
      0 ≤ (step p).2 ∧
        (step p).2 ≤ θ * p.2 + C_pert / p.1 ^ 2 + C_lf * Real.exp (-(c_sf * p.1)))
    (hb_nn : 0 ≤ b_uv) :
    ∀ (m : ℕ) (p₀ : ℝ × ℝ),
      0 ≤ p₀.2 → p₀.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p₀.1 →
      (∃ j ≤ m, (step^[j] p₀).1 ≤ β_UV ∧ 0 ≤ (step^[j] p₀).2 ∧
        (step^[j] p₀).2 ≤ kpTubeCeiling θ C_pert C_lf c_sf (step^[j] p₀).1) ∨
      ((step^[m] p₀).1 ≤ p₀.1 - (m : ℝ) * b_uv ∧ 0 ≤ (step^[m] p₀).2 ∧
        (step^[m] p₀).2 ≤ kpTubeCeiling θ C_pert C_lf c_sf (step^[m] p₀).1) := by
  intro m
  induction m with
  | zero =>
      intro p₀ hφ0 hceil0
      right; simp [hφ0, hceil0]
  | succ m ih =>
      intro p₀ hφ0 hceil0
      rcases ih p₀ hφ0 hceil0 with ⟨j, hj_le, hj_uv, hj_nn, hj_c⟩ | ⟨hm_le, hm_nn, hm_c⟩
      · exact Or.inl ⟨j, Nat.le_succ_of_le hj_le, hj_uv, hj_nn, hj_c⟩
      · set pm := step^[m] p₀
        rcases le_or_gt pm.1 β_UV with hle_uv | hgt_uv
        · exact Or.inl ⟨m, Nat.le_succ m, hle_uv, hm_nn, hm_c⟩
        · right
          rw [Function.iterate_succ_apply']
          have hpos' := hβ_pos_step pm hgt_uv.le hm_nn hm_c
          have hdrop' := hβ_drop pm hgt_uv.le hm_nn hm_c
          obtain ⟨hφ_nn', hφ_rec'⟩ := hφ_step pm hgt_uv.le hm_nn hm_c
          have hβ_le_self : (step pm).1 ≤ pm.1 := by linarith
          have hceil' := kpTubeCeiling_step_invariant hθ_nn hθ_lt hCp hCl hcs hpos' hβ_le_self
            hm_c hφ_rec'
          refine ⟨?_, hφ_nn', hceil'⟩
          push_cast; linarith

/-- **`FFBF4b` (`coupled_twoChannel_banachTube_crossing`):**
    Complete 2-channel `(β_k, φ_kp(k))` UV-to-crossover schedule-matched Form-B bridge:
    starting from pure Wilson `(β₀, 0)` with `β₀ ≤ β_UV + m * b_uv`, within `j ≤ m` dyadic `L = 2`
    steps `(β, φ) = step^[j] (β₀, 0)` enters `β ≤ β_UV` with certified polymer ceiling! -/
theorem coupled_twoChannel_banachTube_crossing
    (step : ℝ × ℝ → ℝ × ℝ)
    {θ C_pert C_lf c_sf β_UV b_uv : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hCp : 0 ≤ C_pert) (hCl : 0 ≤ C_lf) (hcs : 0 ≤ c_sf)
    (hb_pos : 0 < b_uv)
    (hβ_pos_step : ∀ p : ℝ × ℝ, β_UV ≤ p.1 → 0 ≤ p.2 →
      p.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p.1 → 0 < (step p).1)
    (hβ_drop : ∀ p : ℝ × ℝ, β_UV ≤ p.1 → 0 ≤ p.2 →
      p.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p.1 →
      (step p).1 ≤ p.1 - b_uv)
    (hφ_step : ∀ p : ℝ × ℝ, β_UV ≤ p.1 → 0 ≤ p.2 →
      p.2 ≤ kpTubeCeiling θ C_pert C_lf c_sf p.1 →
      0 ≤ (step p).2 ∧
        (step p).2 ≤ θ * p.2 + C_pert / p.1 ^ 2 + C_lf * Real.exp (-(c_sf * p.1)))
    (m : ℕ) {β₀ : ℝ} (hβ₀_pos : 0 < β₀) (hβ₀_le : β₀ ≤ β_UV + (m : ℝ) * b_uv) :
    ∃ j ≤ m,
      (step^[j] (β₀, 0)).1 ≤ β_UV ∧
      0 ≤ (step^[j] (β₀, 0)).2 ∧
      (step^[j] (β₀, 0)).2 ≤ kpTubeCeiling θ C_pert C_lf c_sf (step^[j] (β₀, 0)).1 := by
  have hceil0 : (0 : ℝ) ≤ kpTubeCeiling θ C_pert C_lf c_sf β₀ := by
    unfold kpTubeCeiling
    have h1θ : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (by linarith)
    have hsq : 0 < β₀ ^ 2 := sq_pos_of_pos hβ₀_pos
    exact mul_nonneg h1θ (add_nonneg (div_nonneg hCp hsq.le)
      (mul_nonneg hCl (Real.exp_pos _).le))
  rcases twoChannel_uv_iterate step hθ_nn hθ_lt hCp hCl hcs hβ_pos_step hβ_drop hφ_step hb_pos.le
      m (β₀, 0) le_rfl hceil0 with
    ⟨j, hj_le, hj_uv, hj_nn, hj_c⟩ | ⟨hm_le, hm_nn, hm_c⟩
  · exact ⟨j, hj_le, hj_uv, hj_nn, hj_c⟩
  · exact ⟨m, le_rfl, by dsimp at hm_le; linarith, hm_nn, hm_c⟩

end

end Aperanton.FourierFreeBalabanFibreGapAndCert4D
