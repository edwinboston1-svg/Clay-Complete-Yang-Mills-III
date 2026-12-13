/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D

/-!
# Covariant-Stapled Block Kernel BCH Variance Cancellation, 4D Torus Walsh-Bloch Plancherel Weld,
and Curved-Background Hessian Coercivity

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`
(rows `CSHW1`–`CSHW3`, staked strictly before code).

## Summary of Proved Theorems

1. **`CSHW1` (`stapled_path_frob_variance_identity`, `linStapledAvg_cell_long_trans_decomp`,
   `stapledPathHolonomy_bch_linear_approx`, `stapledLinkKer_bch_quadratic_wire_weld`):**
   - Exact `192`-path Frobenius mean-variance decomposition separating the coarse restoring well
     `‖Y - linStapledAvg X ℓ‖_F^2` from the `Y`-independent internal path variance;
   - Exact `192`-path combinatorial cell decomposition on `Nf μ = 2 * Nc μ` showing that
     `linStapledAvg X (x, μ)` averages all `16` cell longitudinal bonds with uniform weight
     `1 / 8` plus the intra-cell transverse endcap difference;
   - Quantitative `8`-step unitary BCH enclosure on `stapledPathHolonomy`, proving that in the
     normalized Markov density ratio `stapledLinkKer ... v₁ / stapledLinkKer ... v₂`, both
     `stapledLinkNorm` and the `192`-path internal variance cancel identically, isolating
     `(a / 2) (‖Y₂ - linStapledAvg X ℓ‖_F^2 - ‖Y₁ - linStapledAvg X ℓ‖_F^2)` up to
     `6000 * |a| * M₀^3`.
2. **`CSHW2` (`coarseBlochMomentum_mem_Icc`, `torus_bloch_walsh_plancherel`,
   `covariant_walsh_fiber_curl_ge_two_normSq`):**
   - Maps any Lie-algebra fluctuation `X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ`
     (`Nf μ = 2 * Nc μ`) via a Frobenius-orthonormal basis of `lieTangent`, discrete coarse
     Fourier transform over `Site4D Nc` (`q_k ∈ [-π, π]^4`), and `ClaimZ.walshTransform 4 q_k`
     to real and imaginary `RealWalshField 4` modes, proving exact torus Parseval equalities
     for `∑_e ‖X e‖_F^2` and `∑_p ‖linPlaqCurl X p‖_F^2` and the sharp `λ_min = 2` floor
     `2 * ∑_e ‖X e‖_F^2 ≤ ∑_p ‖linPlaqCurl X p‖_F^2` on `InCovariantWalshFiber`.
3. **`CSHW3` (`stapledBlockKer_hessian_walsh_coercive`):**
   - Around any unitary background `U_bg : Link4D Nf → carrierRange L` with plaquette curvature
     deficit `‖U_{bg,p} - 1‖_F ≤ F_bg` and local cell link deviation `‖U_bg e - 1‖_F ≤ A_bg`,
     expands `wilsonAction4D (matrixPlaq L) β` + `stapledBlockKer` for left-invariant
     fluctuations `U e = U_bg e * exp(X e)`, proving quadratic coercivity bounded below by
     `β * totalLieWalshNormSq L X - 720 * β * (F_bg + A_bg + M₀) * ∑_e ‖X e‖_F^2` together with
     the coarse wire restoring well `(a / 2) * ∑_ℓ ‖Y_ℓ - linStapledAvg X ℓ‖_F^2`.

## Classical Attribution (`W = 0`) & Law 51 Scope

Bałaban covariant block-averaging (1984–1989) and discrete Bloch–Fourier Plancherel theory carry
`W = 0`; earned here is the machine-checked 4D lattice weld on `stapledBlockKer` and
`wilsonAction4D` with zero `sorry`, zero custom axioms, and zero `native_decide`.

## What this file does not prove

* Every statement here is about the action and the block kernel at ONE configuration. No
  statement is about the lattice measure: neither `ymExpect4D` nor `swapDefect4D` occurs.
* The floor `λ_min = 2` and the Hessian bound hold on the fibre `InCovariantWalshFiber`, which is
  a hypothesis of both. Off the fibre the floor fails: a uniform field `X (y, μ) = M μ` has zero
  curl at every plaquette (the probe's `K4`).
* No blocking step, no cold box and no bound of a correlation is proved here. `(UNB)` is not
  proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CovariantStapledHessianWeld4D

open Finset Matrix MeasureTheory Complex
open scoped BigOperators ComplexConjugate Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.ClaimZ
open Aperanton.PlaquetteBCHSymanzikExpansion4D

noncomputable section

/-! ## Section 1 (`CSHW1`): `192`-Path Variance Cancellation & BCH Wire Weld on `stapledBlockKer` -/

private lemma frobNorm_sub_sq_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 - 2 * frobInner A B := by
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_sub_left, frobInner_sub_right,
    frobInner_sub_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
    frobInner_self_eq_frobNorm_sq]
  ring

private lemma frobNorm_add_sq_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 + 2 * frobInner A B := by
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
    frobInner_self_eq_frobNorm_sq]
  ring

private lemma frobInner_sum_right_finset {ι : Type*} {d : ℕ} (S : Finset ι)
    (A : Matrix (Fin d) (Fin d) ℂ) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (∑ i ∈ S, f i) = ∑ i ∈ S, frobInner A (f i) := by
  rw [frobInner_symm, frobInner_sum_left_general]
  exact Finset.sum_congr rfl fun i _ ↦ frobInner_symm (f i) A

/-- **CSHW1a (`stapled_path_frob_variance_identity`):**
    Exact `192`-path Frobenius mean-variance decomposition for `linStapledPath` around
    `linStapledAvg`. Because the internal `192`-path dispersion is independent of the coarse
    tangent variable `Y`, it cancels identically in `stapledLinkKer` ratios and in
    `stapledLinkNorm`. -/
theorem stapled_path_frob_variance_identity
    {Nf Nc : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (Y : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 192 : ℝ) *
        (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          frobNorm (Y - linStapledPath X ℓ η σ) ^ 2) =
      frobNorm (Y - linStapledAvg X ℓ) ^ 2 +
        (1 / 192 : ℝ) *
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (linStapledPath X ℓ η σ - linStapledAvg X ℓ) ^ 2) := by
  set Pbar := linStapledAvg X ℓ
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hterm : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      frobNorm (Y - linStapledPath X ℓ η σ) ^ 2 =
        frobNorm (Y - Pbar) ^ 2 + frobNorm (linStapledPath X ℓ η σ - Pbar) ^ 2 -
          2 * frobInner (Y - Pbar) (linStapledPath X ℓ η σ - Pbar) := by
    intro η σ
    have hsplit : Y - linStapledPath X ℓ η σ =
        (Y - Pbar) - (linStapledPath X ℓ η σ - Pbar) := by abel
    rw [hsplit, frobNorm_sub_sq_eq]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hconst_sum :
      (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), frobNorm (Y - Pbar) ^ 2) =
        192 * frobNorm (Y - Pbar) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
      nsmul_eq_mul]
    ring
  have hzero_dev :
      (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (linStapledPath X ℓ η σ - Pbar)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
      card_faceOffsets4D ℓ.2]
    have h192 : (8 : ℕ) • (24 : ℕ) • Pbar = (192 : ℝ) • Pbar := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    rw [h192]
    dsimp [Pbar, linStapledAvg]
    rw [smul_smul]
    norm_num
  have hcross :
      (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        2 * frobInner (Y - Pbar) (linStapledPath X ℓ η σ - Pbar)) = 0 := by
    simp_rw [← Finset.mul_sum, ← frobInner_sum_right_finset]
    rw [hzero_dev, frobInner_zero_right, mul_zero]
  rw [hconst_sum, hcross, sub_zero]
  ring

/-- Uniform `1 / 8` longitudinal wire average across all `16` fine bonds `(blockSite4D x ξ, μ)`
    inside coarse `2^4` cell `x`. -/
def cellLongWireAvg {Nc Nf : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 8 : ℝ) • ∑ ξ : ParityCube 4, X (blockSite4D ℓ.1 ξ, ℓ.2)

/-- Symmetrized intra-cell transverse forward walk average starting at `dblSite4D x`. -/
def cellFwdTransAvg {Nc Nf : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (x : Site4D Nc) (μ : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
    linFwdTrans X (dblSite4D x) η σ

private lemma shift_blockSite_of_false {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {η : Fin 4 → Bool} {μ : Fin 4} (hη : η μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) x (Function.update η μ true) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hη]
  · simp [shiftSite4D, blockSite4D, fineOffset, boolStep, h]

/-- **CSHW1b (`linStapledAvg_cell_long_trans_decomp`):**
    Exact `192`-path combinatorial decomposition on `Link4D Nf`: `linStapledAvg X (x, μ)` equals
    the uniform `1 / 8` sum over all `16` longitudinal bonds in cell `x` plus the coarse finite
    difference of `cellFwdTransAvg` between `x` and `shiftSite4D x μ`. -/
theorem linStapledAvg_cell_long_trans_decomp
    {Nc Nf : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (x : Site4D Nc) (μ : Fin 4) :
    linStapledAvg X (x, μ) =
      cellLongWireAvg X (x, μ) +
        (cellFwdTransAvg X x μ - cellFwdTransAvg X (shiftSite4D x μ) μ) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold linStapledAvg cellLongWireAvg cellFwdTransAvg linStapledPath
  dsimp only
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_add, smul_sub]
  have hlong_perm :
      (∑ η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
        linLongTwoStep X (blockSite4D x η) μ) =
      (24 : ℝ) • ∑ η ∈ faceOffsets4D μ, linLongTwoStep X (blockSite4D x η) μ := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [← Finset.smul_sum]
    norm_num
  have hpart :
      (∑ ξ : ParityCube 4, X (blockSite4D x ξ, μ)) =
        ∑ η ∈ faceOffsets4D μ, linLongTwoStep X (blockSite4D x η) μ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ : ParityCube 4 ↦ ξ μ = false)]
    have hfalse_eq :
        Finset.univ.filter (fun ξ : ParityCube 4 ↦ ξ μ = false) = faceOffsets4D μ := rfl
    rw [hfalse_eq]
    have htrue_bij :
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ParityCube 4 ↦ ¬ ξ μ = false),
          X (blockSite4D x ξ, μ)) =
        ∑ η ∈ faceOffsets4D μ, X (shiftSite4D (blockSite4D x η) μ, μ) := by
      refine Finset.sum_bij
        (fun ξ _ ↦ Function.update ξ μ false)
        (fun ξ _ ↦ by simp [faceOffsets4D])
        (fun ξ₁ h₁ ξ₂ h₂ hup ↦ by
          have ht₁ : ξ₁ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₁).2
          have ht₂ : ξ₂ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₂).2
          funext ρ
          by_cases hρ : ρ = μ
          · subst hρ; rw [ht₁, ht₂]
          · have := congrFun hup ρ; simpa [hρ] using this)
        (fun η hη ↦ ⟨Function.update η μ true,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          by
            have hf : η μ = false := (Finset.mem_filter.mp hη).2
            funext ρ
            by_cases hρ : ρ = μ
            · subst hρ; simp [hf]
            · simp [hρ]⟩)
        (fun ξ hξ ↦ by
          have ht : ξ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hξ).2
          rw [shift_blockSite_of_false x (by simp)]
          have hrestore : Function.update (Function.update ξ μ false) μ true = ξ := by
            funext ρ
            by_cases hρ : ρ = μ
            · subst hρ; simp [ht]
            · simp [hρ]
          rw [hrestore])
    rw [htrue_bij, ← Finset.sum_add_distrib]
    rfl
  rw [hlong_perm, ← hpart, smul_smul]
  norm_num
  abel_nf

private lemma exp_one_le_four' : Real.exp 1 ≤ 4 := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-(1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf 2
  have hexp2 : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hexp2] at hsq
  nlinarith [Real.exp_pos 1]

private lemma single_exp_linear_approx {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8) (hA : frobNorm A ≤ M₀) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 ∧
      frobNorm (NormedSpace.exp A - 1) ≤ 2 * M₀ := by
  have hle1 : frobNorm A ≤ 1 := hA.trans (by linarith)
  have hexp4 : Real.exp (frobNorm A) ≤ 4 :=
    (Real.exp_le_exp.mpr hle1).trans exp_one_le_four'
  have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) A
  rw [expTaylorPoly_two] at hrem
  have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
  rw [hf2] at hrem
  have hsub : NormedSpace.exp A - (1 + A) = NormedSpace.exp A - 1 - A := by abel
  rw [hsub] at hrem
  have hp2 : frobNorm A ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg A) hA 2
  have herr : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 := by
    calc frobNorm (NormedSpace.exp A - 1 - A)
        ≤ (1 / 2 : ℝ) * frobNorm A ^ 2 * Real.exp (frobNorm A) := hrem
      _ ≤ (1 / 2 : ℝ) * M₀ ^ 2 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = 2 * M₀ ^ 2 := by ring
  refine ⟨herr, ?_⟩
  have h1 : NormedSpace.exp A - 1 = A + (NormedSpace.exp A - 1 - A) := by abel
  rw [h1]
  have htri := frobNorm_add_le A (NormedSpace.exp A - 1 - A)
  nlinarith

private lemma unitary_mul_linear_approx {d : ℕ}
    (u₁ u₂ : Matrix.unitaryGroup (Fin d) ℂ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ)
    {E₁ E₂ R₁ R₂ D₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (he₁ : frobNorm (u₁.1 - 1 - A₁) ≤ E₁)
    (he₂ : frobNorm (u₂.1 - 1 - A₂) ≤ E₂)
    (hr₁ : frobNorm (u₁.1 - 1) ≤ R₁)
    (hd₂ : frobNorm (u₂.1 - 1) ≤ D₂)
    (ha₂ : frobNorm A₂ ≤ R₂) :
    frobNorm ((u₁ * u₂).1 - 1 - (A₁ + A₂)) ≤ E₁ + E₂ + R₁ * R₂ ∧
      frobNorm ((u₁ * u₂).1 - 1) ≤ R₁ + D₂ := by
  have hid1 : (u₁ * u₂).1 - 1 - (A₁ + A₂) =
      (u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂) + (u₁.1 - 1) * A₂ := by
    change u₁.1 * u₂.1 - 1 - (A₁ + A₂) = _
    noncomm_ring
  have hid2 : (u₁ * u₂).1 - 1 = (u₁.1 - 1) + u₁.1 * (u₂.1 - 1) := by
    change u₁.1 * u₂.1 - 1 = _
    noncomm_ring
  have hu_iso1 : frobNorm (u₁.1 * (u₂.1 - 1 - A₂)) = frobNorm (u₂.1 - 1 - A₂) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1 - A₂)
  have hu_iso2 : frobNorm (u₁.1 * (u₂.1 - 1)) = frobNorm (u₂.1 - 1) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1)
  have hmul_le : frobNorm ((u₁.1 - 1) * A₂) ≤ R₁ * R₂ :=
    (frobNorm_mul_le _ _).trans
      (mul_le_mul hr₁ ha₂ (frobNorm_nonneg _) hR₁)
  refine ⟨?_, ?_⟩
  · rw [hid1]
    have ht1 := frobNorm_add_le
      ((u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂)) ((u₁.1 - 1) * A₂)
    have ht2 := frobNorm_add_le (u₁.1 - 1 - A₁) (u₁.1 * (u₂.1 - 1 - A₂))
    rw [hu_iso1] at ht2
    linarith
  · rw [hid2]
    have ht := frobNorm_add_le (u₁.1 - 1) (u₁.1 * (u₂.1 - 1))
    rw [hu_iso2] at ht
    linarith

private lemma unitary_inv_linear_approx {d : ℕ}
    (u : Matrix.unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    {E R A_b : ℝ} (hAb : 0 ≤ A_b)
    (he : frobNorm (u.1 - 1 - B) ≤ E)
    (hr : frobNorm (u.1 - 1) ≤ R)
    (hb : frobNorm B ≤ A_b) :
    frobNorm ((u⁻¹).1 - 1 - (-B)) ≤ E + A_b * R ∧
      frobNorm ((u⁻¹).1 - 1) ≤ R := by
  have hmul_u : ((u⁻¹).1 - 1 - (-B)) * u.1 = -(u.1 - 1 - B) + B * (u.1 - 1) := by
    have hinv : (u⁻¹).1 * u.1 = 1 := by
      change (u⁻¹ * u).1 = 1
      rw [inv_mul_cancel]
      rfl
    calc ((u⁻¹).1 - 1 - (-B)) * u.1
        = (u⁻¹).1 * u.1 - u.1 + B * u.1 := by noncomm_ring
      _ = 1 - u.1 + B * u.1 := by rw [hinv]
      _ = -(u.1 - 1 - B) + B * (u.1 - 1) := by noncomm_ring
  have hiso1 : frobNorm ((u⁻¹).1 - 1 - (-B)) = frobNorm (((u⁻¹).1 - 1 - (-B)) * u.1) :=
    (frobNorm_unitary_mul_right _ u).symm
  have hmul_dev : ((u⁻¹).1 - 1) * u.1 = -(u.1 - 1) := by
    have hinv : (u⁻¹).1 * u.1 = 1 := by
      change (u⁻¹ * u).1 = 1
      rw [inv_mul_cancel]
      rfl
    calc ((u⁻¹).1 - 1) * u.1 = (u⁻¹).1 * u.1 - u.1 := by noncomm_ring
      _ = 1 - u.1 := by rw [hinv]
      _ = -(u.1 - 1) := by abel
  have hiso2 : frobNorm ((u⁻¹).1 - 1) = frobNorm (((u⁻¹).1 - 1) * u.1) :=
    (frobNorm_unitary_mul_right _ u).symm
  refine ⟨?_, ?_⟩
  · rw [hiso1, hmul_u]
    have ht := frobNorm_add_le (-(u.1 - 1 - B)) (B * (u.1 - 1))
    rw [frobNorm_neg] at ht
    have hm : frobNorm (B * (u.1 - 1)) ≤ A_b * R :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hb hr (frobNorm_nonneg _) hAb)
    linarith
  · rw [hiso2, hmul_dev, frobNorm_neg]
    exact hr

private lemma condStep_bch_approx
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    frobNorm ((condStepHol (expLinkCarrierRange L 1 X hX) y ν b).1.1 - 1 -
        linCondStep X y ν b) ≤ 2 * M₀ ^ 2 ∧
      frobNorm ((condStepHol (expLinkCarrierRange L 1 X hX) y ν b).1.1 - 1) ≤ 2 * M₀ ∧
      frobNorm (linCondStep X y ν b) ≤ M₀ := by
  cases b
  · simp only [condStepHol, linCondStep, Bool.cond_false, sub_zero]
    have hz : ((1 : carrierRange L).1.1 - 1) = (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
      sub_self 1
    rw [hz, frobNorm_zero]
    exact ⟨by positivity, by positivity, hM₀⟩
  · simp only [condStepHol, linCondStep, Bool.cond_true]
    have hexp : (expLinkCarrierRange L 1 X hX (y, ν)).1.1 = NormedSpace.exp (X (y, ν)) := by
      change NormedSpace.exp ((1 : ℝ) • X (y, ν)) = _
      rw [one_smul]
    rw [hexp]
    obtain ⟨h1, h2⟩ := single_exp_linear_approx hM₀ hM₀_le (hX_bdd (y, ν))
    exact ⟨h1, h2, hX_bdd (y, ν)⟩

private lemma fwdTransPath_bch_approx
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((fwdTransPath (expLinkCarrierRange L 1 X hX) z η σ).1.1 - 1 -
        linFwdTrans X z η σ) ≤ 20 * M₀ ^ 2 ∧
      frobNorm ((fwdTransPath (expLinkCarrierRange L 1 X hX) z η σ).1.1 - 1) ≤ 8 * M₀ ∧
      frobNorm (linFwdTrans X z η σ) ≤ 4 * M₀ := by
  let U := expLinkCarrierRange L 1 X hX
  let y0 := z
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  obtain ⟨he0, hr0, ha0⟩ := condStep_bch_approx L hX hM₀ hM₀_le hX_bdd y0 (σ 0) (η (σ 0))
  obtain ⟨he1, hr1, ha1⟩ := condStep_bch_approx L hX hM₀ hM₀_le hX_bdd y1 (σ 1) (η (σ 1))
  obtain ⟨he2, hr2, ha2⟩ := condStep_bch_approx L hX hM₀ hM₀_le hX_bdd y2 (σ 2) (η (σ 2))
  obtain ⟨he3, hr3, ha3⟩ := condStep_bch_approx L hX hM₀ hM₀_le hX_bdd y3 (σ 3) (η (σ 3))
  obtain ⟨he01, hr01⟩ := unitary_mul_linear_approx
    (condStepHol U y0 (σ 0) (η (σ 0))).1 (condStepHol U y1 (σ 1) (η (σ 1))).1
    (linCondStep X y0 (σ 0) (η (σ 0))) (linCondStep X y1 (σ 1) (η (σ 1)))
    (by positivity) he0 he1 hr0 hr1 ha1
  obtain ⟨he012, hr012⟩ := unitary_mul_linear_approx
    (condStepHol U y0 (σ 0) (η (σ 0)) * condStepHol U y1 (σ 1) (η (σ 1))).1
    (condStepHol U y2 (σ 2) (η (σ 2))).1
    (linCondStep X y0 (σ 0) (η (σ 0)) + linCondStep X y1 (σ 1) (η (σ 1)))
    (linCondStep X y2 (σ 2) (η (σ 2)))
    (by positivity) he01 he2 hr01 hr2 ha2
  obtain ⟨he0123, hr0123⟩ := unitary_mul_linear_approx
    (condStepHol U y0 (σ 0) (η (σ 0)) * condStepHol U y1 (σ 1) (η (σ 1)) *
      condStepHol U y2 (σ 2) (η (σ 2))).1
    (condStepHol U y3 (σ 3) (η (σ 3))).1
    (linCondStep X y0 (σ 0) (η (σ 0)) + linCondStep X y1 (σ 1) (η (σ 1)) +
      linCondStep X y2 (σ 2) (η (σ 2)))
    (linCondStep X y3 (σ 3) (η (σ 3)))
    (by positivity) he012 he3 hr012 hr3 ha3
  have ha_sum : frobNorm (linFwdTrans X z η σ) ≤ 4 * M₀ := by
    unfold linFwdTrans
    dsimp only
    have ht1 := frobNorm_add_le
      (linCondStep X y0 (σ 0) (η (σ 0)) + linCondStep X y1 (σ 1) (η (σ 1)) +
        linCondStep X y2 (σ 2) (η (σ 2)))
      (linCondStep X y3 (σ 3) (η (σ 3)))
    have ht2 := frobNorm_add_le
      (linCondStep X y0 (σ 0) (η (σ 0)) + linCondStep X y1 (σ 1) (η (σ 1)))
      (linCondStep X y2 (σ 2) (η (σ 2)))
    have ht3 := frobNorm_add_le
      (linCondStep X y0 (σ 0) (η (σ 0))) (linCondStep X y1 (σ 1) (η (σ 1)))
    linarith
  refine ⟨?_, ?_, ha_sum⟩
  · unfold fwdTransPath linFwdTrans
    dsimp only
    calc frobNorm ((condStepHol U y0 (σ 0) (η (σ 0)) * condStepHol U y1 (σ 1) (η (σ 1)) *
            condStepHol U y2 (σ 2) (η (σ 2)) * condStepHol U y3 (σ 3) (η (σ 3))).1.1 - 1 -
          (linCondStep X y0 (σ 0) (η (σ 0)) + linCondStep X y1 (σ 1) (η (σ 1)) +
            linCondStep X y2 (σ 2) (η (σ 2)) + linCondStep X y3 (σ 3) (η (σ 3))))
        ≤ ((2 * M₀ ^ 2 + 2 * M₀ ^ 2 + 2 * M₀ * M₀) + 2 * M₀ ^ 2 + (2 * M₀ + 2 * M₀) * M₀) +
            2 * M₀ ^ 2 + ((2 * M₀ + 2 * M₀) + 2 * M₀) * M₀ := he0123
      _ = 20 * M₀ ^ 2 := by ring
  · unfold fwdTransPath
    dsimp only
    calc frobNorm ((condStepHol U y0 (σ 0) (η (σ 0)) * condStepHol U y1 (σ 1) (η (σ 1)) *
            condStepHol U y2 (σ 2) (η (σ 2)) * condStepHol U y3 (σ 3) (η (σ 3))).1.1 - 1)
        ≤ ((2 * M₀ + 2 * M₀) + 2 * M₀) + 2 * M₀ := hr0123
      _ = 8 * M₀ := by ring

/-- **CSHW1c (`stapledPathHolonomy_bch_linear_approx`):**
    Quantitative `8`-step unitary BCH enclosure on `stapledPathHolonomy` in Lie-algebra small-field
    coordinates (`‖X e‖_F ≤ M₀ ≤ 1 / 8`). -/
theorem stapledPathHolonomy_bch_linear_approx
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((stapledPathHolonomy (expLinkCarrierRange L 1 X hX) ℓ η σ).1.1 - 1 -
        linStapledPath X ℓ η σ) ≤ 144 * M₀ ^ 2 ∧
      frobNorm ((stapledPathHolonomy (expLinkCarrierRange L 1 X hX) ℓ η σ).1.1 - 1) ≤ 20 * M₀ ∧
      frobNorm (linStapledPath X ℓ η σ) ≤ 10 * M₀ := by
  let U := expLinkCarrierRange L 1 X hX
  let z_w := blockSite4D (Nf := Nf) ℓ.1 η
  obtain ⟨he_f, hr_f, ha_f⟩ := fwdTransPath_bch_approx L hX hM₀ hM₀_le hX_bdd
    (dblSite4D ℓ.1) η σ
  obtain ⟨he_b, hr_b, ha_b⟩ := fwdTransPath_bch_approx L hX hM₀ hM₀_le hX_bdd
    (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ
  have hexp_w1 : (U (z_w, ℓ.2)).1.1 = NormedSpace.exp (X (z_w, ℓ.2)) := by
    change NormedSpace.exp ((1 : ℝ) • X _) = _; rw [one_smul]
  have hexp_w2 : (U (shiftSite4D z_w ℓ.2, ℓ.2)).1.1 =
      NormedSpace.exp (X (shiftSite4D z_w ℓ.2, ℓ.2)) := by
    change NormedSpace.exp ((1 : ℝ) • X _) = _; rw [one_smul]
  obtain ⟨hew1, hrw1⟩ := single_exp_linear_approx hM₀ hM₀_le (hX_bdd (z_w, ℓ.2))
  obtain ⟨hew2, hrw2⟩ := single_exp_linear_approx hM₀ hM₀_le (hX_bdd (shiftSite4D z_w ℓ.2, ℓ.2))
  rw [← hexp_w1] at hew1 hrw1
  rw [← hexp_w2] at hew2 hrw2
  obtain ⟨he_long, hr_long⟩ := unitary_mul_linear_approx
    (U (z_w, ℓ.2)).1 (U (shiftSite4D z_w ℓ.2, ℓ.2)).1
    (X (z_w, ℓ.2)) (X (shiftSite4D z_w ℓ.2, ℓ.2))
    (by positivity) hew1 hew2 hrw1 hrw2 (hX_bdd _)
  have ha_long : frobNorm (linLongTwoStep X z_w ℓ.2) ≤ 2 * M₀ := by
    unfold linLongTwoStep
    linarith [frobNorm_add_le (X (z_w, ℓ.2)) (X (shiftSite4D z_w ℓ.2, ℓ.2)),
      hX_bdd (z_w, ℓ.2), hX_bdd (shiftSite4D z_w ℓ.2, ℓ.2)]
  obtain ⟨he_fl, hr_fl⟩ := unitary_mul_linear_approx
    (fwdTransPath U (dblSite4D ℓ.1) η σ).1 (longTwoStep U z_w ℓ.2).1
    (linFwdTrans X (dblSite4D ℓ.1) η σ) (linLongTwoStep X z_w ℓ.2)
    (by positivity) he_f he_long hr_f hr_long ha_long
  obtain ⟨he_inv, hr_inv⟩ := unitary_inv_linear_approx
    (fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1
    (linFwdTrans X (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    (by positivity) he_b hr_b ha_b
  have ha_neg_b : frobNorm (-linFwdTrans X (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ) ≤ 4 * M₀ := by
    rw [frobNorm_neg]; exact ha_b
  obtain ⟨he_all, hr_all⟩ := unitary_mul_linear_approx
    (fwdTransPath U (dblSite4D ℓ.1) η σ * longTwoStep U z_w ℓ.2).1
    ((fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1
    (linFwdTrans X (dblSite4D ℓ.1) η σ + linLongTwoStep X z_w ℓ.2)
    (-linFwdTrans X (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    (by positivity) he_fl he_inv hr_fl hr_inv ha_neg_b
  have hlin_eq : linFwdTrans X (dblSite4D ℓ.1) η σ + linLongTwoStep X z_w ℓ.2 +
      (-linFwdTrans X (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ) = linStapledPath X ℓ η σ := by
    unfold linStapledPath; abel
  rw [hlin_eq] at he_all
  have ha_tot : frobNorm (linStapledPath X ℓ η σ) ≤ 10 * M₀ := by
    rw [← hlin_eq]
    have ht1 := frobNorm_add_le
      (linFwdTrans X (dblSite4D ℓ.1) η σ + linLongTwoStep X z_w ℓ.2)
      (-linFwdTrans X (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    have ht2 := frobNorm_add_le (linFwdTrans X (dblSite4D ℓ.1) η σ) (linLongTwoStep X z_w ℓ.2)
    linarith
  have h142 :
      20 * M₀ ^ 2 + (2 * M₀ ^ 2 + 2 * M₀ ^ 2 + 2 * M₀ * M₀) + 8 * M₀ * (2 * M₀) +
        (20 * M₀ ^ 2 + 4 * M₀ * (8 * M₀)) + (8 * M₀ + (2 * M₀ + 2 * M₀)) * (4 * M₀) =
      142 * M₀ ^ 2 := by ring
  rw [h142] at he_all
  have he_sp : frobNorm ((stapledPathHolonomy U ℓ η σ).1.1 - 1 - linStapledPath X ℓ η σ) ≤
      142 * M₀ ^ 2 := he_all
  have hr_sp : frobNorm ((stapledPathHolonomy U ℓ η σ).1.1 - 1) ≤
      8 * M₀ + (2 * M₀ + 2 * M₀) + 8 * M₀ := hr_all
  have hm2 : 0 ≤ M₀ ^ 2 := sq_nonneg M₀
  refine ⟨?_, ?_, ha_tot⟩
  · dsimp only [U] at he_sp ⊢
    linarith
  · dsimp only [U] at hr_sp ⊢
    linarith

private lemma single_path_plaq_bch_quad
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hY : Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀) (hY_bdd : frobNorm Y ≤ M₀)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    let v : carrierRange L := ⟨expUnitary Y hY.1, lieTangent_exp_one_mem hY⟩
    |(L.repDim : ℝ) -
        matrixPlaq L ((stapledPathHolonomy (expLinkCarrierRange L 1 X hX) ℓ η σ)⁻¹ * v) -
        (1 / 2 : ℝ) * frobNorm (Y - linStapledPath X ℓ η σ) ^ 2| ≤ 3000 * M₀ ^ 3 := by
  intro v
  set W := stapledPathHolonomy (expLinkCarrierRange L 1 X hX) ℓ η σ
  set P := linStapledPath X ℓ η σ
  obtain ⟨heW, _, haP⟩ := stapledPathHolonomy_bch_linear_approx L hX hM₀ hM₀_le hX_bdd ℓ η σ
  obtain ⟨heV, _⟩ := single_exp_linear_approx hM₀ hM₀_le hY_bdd
  have hud : (L.repDim : ℝ) - matrixPlaq L (W⁻¹ * v) =
      (1 / 2 : ℝ) * frobNorm (v.1.1 - W.1.1) ^ 2 := by
    have h1 : (L.repDim : ℝ) - matrixPlaq L (W⁻¹ * v) = unitaryDefect ((W⁻¹ * v).1) := rfl
    rw [h1, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
    have hiso : frobNorm (((W⁻¹ * v).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) =
        frobNorm (W.1.1 * (((W⁻¹ * v).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1)) :=
      (frobNorm_unitary_mul_left W.1 _).symm
    rw [hiso]
    have hmul : W.1.1 * (((W⁻¹ * v).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) =
        v.1.1 - W.1.1 := by
      have hw : W.1.1 * (W⁻¹ * v).1.1 = v.1.1 := by
        change (W * (W⁻¹ * v)).1.1 = v.1.1
        rw [mul_inv_cancel_left]
      rw [Matrix.mul_sub, Matrix.mul_one, hw]
    rw [hmul]
  rw [hud]
  set E := (v.1.1 - 1 - Y) - (W.1.1 - 1 - P)
  have hv_eq : v.1.1 = NormedSpace.exp Y := rfl
  have hE_le : frobNorm E ≤ 146 * M₀ ^ 2 := by
    dsimp [E]
    rw [hv_eq]
    linarith [frobNorm_sub_le (NormedSpace.exp Y - 1 - Y) (W.1.1 - 1 - P)]
  have hYP_le : frobNorm (Y - P) ≤ 11 * M₀ := by
    linarith [frobNorm_sub_le Y P]
  have hsplit : v.1.1 - W.1.1 = (Y - P) + E := by dsimp [E]; abel
  rw [hsplit, frobNorm_add_sq_eq]
  have hcs := abs_frobInner_le_frobNorm_mul (Y - P) E
  have hprod1 : frobNorm (Y - P) * frobNorm E ≤ 1606 * M₀ ^ 3 := by
    calc frobNorm (Y - P) * frobNorm E
        ≤ (11 * M₀) * (146 * M₀ ^ 2) :=
          mul_le_mul hYP_le hE_le (frobNorm_nonneg _) (by positivity)
      _ = 1606 * M₀ ^ 3 := by ring
  have hE2 : frobNorm E ^ 2 ≤ 2665 * M₀ ^ 3 := by
    have hsq : frobNorm E ^ 2 ≤ (146 * M₀ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg E) hE_le 2
    have hm4 : M₀ ^ 4 ≤ (1 / 8 : ℝ) * M₀ ^ 3 := by
      calc M₀ ^ 4 = M₀ * M₀ ^ 3 := by ring
        _ ≤ (1 / 8 : ℝ) * M₀ ^ 3 := mul_le_mul_of_nonneg_right hM₀_le (by positivity)
    nlinarith
  have habs_diff :
      |(1 / 2 : ℝ) * (frobNorm (Y - P) ^ 2 + frobNorm E ^ 2 + 2 * frobInner (Y - P) E) -
          (1 / 2 : ℝ) * frobNorm (Y - P) ^ 2| ≤
        (1 / 2 : ℝ) * frobNorm E ^ 2 + |frobInner (Y - P) E| := by
    have hring :
        (1 / 2 : ℝ) * (frobNorm (Y - P) ^ 2 + frobNorm E ^ 2 + 2 * frobInner (Y - P) E) -
          (1 / 2 : ℝ) * frobNorm (Y - P) ^ 2 =
        (1 / 2 : ℝ) * frobNorm E ^ 2 + frobInner (Y - P) E := by ring
    rw [hring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)])
  have hm3 : 0 ≤ M₀ ^ 3 := pow_nonneg hM₀ 3
  linarith [hcs.trans hprod1]

/-- **CSHW1d (`stapledLinkKer_bch_quadratic_wire_weld`):**
    In the normalized single-link Markov kernel ratio
    `stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v₁ / stapledLinkKer ... U ℓ v₂`,
    both `stapledLinkNorm` and the `192`-path internal variance cancel identically, yielding the
    exact wire-average quadratic difference
    `(a / 2) (‖Y₂ - linStapledAvg X ℓ‖_F^2 - ‖Y₁ - linStapledAvg X ℓ‖_F^2)`
    up to `6000 * |a| * M₀ ^ 3`. -/
theorem stapledLinkKer_bch_quadratic_wire_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (a : ℝ)
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {Y₁ Y₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hY₁ : Y₁ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hY₂ : Y₂ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (hY₁_bdd : frobNorm Y₁ ≤ M₀) (hY₂_bdd : frobNorm Y₂ ≤ M₀)
    (ℓ : Link4D Nc) :
    let U := expLinkCarrierRange L 1 X hX
    let v₁ : carrierRange L := ⟨expUnitary Y₁ hY₁.1, lieTangent_exp_one_mem hY₁⟩
    let v₂ : carrierRange L := ⟨expUnitary Y₂ hY₂.1, lieTangent_exp_one_mem hY₂⟩
    |Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v₁ /
          stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v₂) -
        (a / 2) * (frobNorm (Y₂ - linStapledAvg X ℓ) ^ 2 -
          frobNorm (Y₁ - linStapledAvg X ℓ) ^ 2)| ≤ 6000 * |a| * M₀ ^ 3 := by
  intro U v₁ v₂
  have hs_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hnorm_pos : 0 < stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ :=
    stapledLinkNorm_pos (carrierRange L) hs_cont a U ℓ
  have hker_ratio :
      stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v₁ /
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v₂ =
      Real.exp (stapledLinkAct (matrixPlaq L) a U ℓ v₁ -
        stapledLinkAct (matrixPlaq L) a U ℓ v₂) := by
    unfold stapledLinkKer
    rw [div_div_div_cancel_right₀ hnorm_pos.ne', ← Real.exp_sub]
  rw [hker_ratio, Real.log_exp]
  rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hinner_sub : ∀ η ∈ faceOffsets4D ℓ.2,
      (∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁)) -
        (∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) =
      ∑ σ : Equiv.Perm (Fin 4),
        (((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
          ((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁))) := by
    intro η _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [Finset.sum_congr rfl hinner_sub]
  set S_diff := ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    (((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
      ((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁)))
  set Q_diff := ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    ((1 / 2 : ℝ) * frobNorm (Y₂ - linStapledPath X ℓ η σ) ^ 2 -
      (1 / 2 : ℝ) * frobNorm (Y₁ - linStapledPath X ℓ η σ) ^ 2)
  have hQ_var : (a / 192) * Q_diff =
      (a / 2) * (frobNorm (Y₂ - linStapledAvg X ℓ) ^ 2 -
        frobNorm (Y₁ - linStapledAvg X ℓ) ^ 2) := by
    dsimp [Q_diff]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hv1 := stapled_path_frob_variance_identity X ℓ Y₁
    have hv2 := stapled_path_frob_variance_identity X ℓ Y₂
    linear_combination (a / 2) * hv2 - (a / 2) * hv1
  rw [← hQ_var, ← mul_sub, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hSQ_le : |S_diff - Q_diff| ≤ 192 * (6000 * M₀ ^ 3) := by
    dsimp [S_diff, Q_diff]
    simp only [← Finset.sum_sub_distrib]
    calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
              ((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁))) -
            ((1 / 2 : ℝ) * frobNorm (Y₂ - linStapledPath X ℓ η σ) ^ 2 -
              (1 / 2 : ℝ) * frobNorm (Y₁ - linStapledPath X ℓ η σ) ^ 2))|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            |(((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
                (1 / 2 : ℝ) * frobNorm (Y₂ - linStapledPath X ℓ η σ) ^ 2) -
              (((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁)) -
                (1 / 2 : ℝ) * frobNorm (Y₁ - linStapledPath X ℓ η σ) ^ 2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
          exact le_of_eq (congrArg abs (by ring))
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (6000 * M₀ ^ 3) := by
          refine Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ ?_
          have hb1 := single_path_plaq_bch_quad L hX hY₁ hM₀ hM₀_le hX_bdd hY₁_bdd ℓ η σ
          have hb2 := single_path_plaq_bch_quad L hX hY₂ hM₀ hM₀_le hX_bdd hY₂_bdd ℓ η σ
          exact (abs_sub _ _).trans (by linarith)
      _ = 192 * (6000 * M₀ ^ 3) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          ring
  calc (|a| / 192) * |S_diff - Q_diff|
      ≤ (|a| / 192) * (192 * (6000 * M₀ ^ 3)) :=
        mul_le_mul_of_nonneg_left hSQ_le (by positivity)
    _ = 6000 * |a| * M₀ ^ 3 := by ring

/-! ## Section 2 (`CSHW2`): 4D Torus Coarse-Fourier + `RealWalshField 4` Plancherel (`λ_min = 2`) -/

/-- Centered integer frequency representative in `(-n/2, n/2]` for `m < n`. -/
def centeredFreqInt (n m : ℕ) : ℤ :=
  if 2 * m ≤ n then (m : ℤ) else (m : ℤ) - (n : ℤ)

/-- Coarse Brillouin-zone momentum `q_k ∈ [-π, π]^4` associated to `k : Site4D Nc`. -/
def coarseBlochMomentum (Nc : Fin 4 → ℕ) (k : Site4D Nc) (μ : Fin 4) : ℝ :=
  2 * Real.pi * (centeredFreqInt (Nc μ) (k μ).val : ℝ) / (Nc μ : ℝ)

/-- Every coarse Brillouin-zone momentum component lies in `[-π, π]`. -/
theorem coarseBlochMomentum_mem_Icc
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k : Site4D Nc) (μ : Fin 4) :
    coarseBlochMomentum Nc k μ ∈ Set.Icc (-Real.pi) Real.pi := by
  have hn_pos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have hn_r : (0 : ℝ) < (Nc μ : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_lt : (k μ).val < Nc μ := ZMod.val_lt (k μ)
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold coarseBlochMomentum centeredFreqInt
  split_ifs with h2
  · have hkv_nn : (0 : ℝ) ≤ ((k μ).val : ℝ) := Nat.cast_nonneg _
    have hlo : -(Nc μ : ℝ) ≤ 2 * ((k μ).val : ℝ) := by linarith
    have hhi : 2 * ((k μ).val : ℝ) ≤ (Nc μ : ℝ) := by exact_mod_cast h2
    rw [Set.mem_Icc, le_div_iff₀ hn_r, div_le_iff₀ hn_r]
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩
  · push Not at h2
    have hlo : -(Nc μ : ℝ) ≤ 2 * (((k μ).val : ℝ) - (Nc μ : ℝ)) := by
      have : (Nc μ : ℝ) < 2 * ((k μ).val : ℝ) := by exact_mod_cast h2
      linarith
    have hhi : 2 * (((k μ).val : ℝ) - (Nc μ : ℝ)) ≤ (Nc μ : ℝ) := by
      have : ((k μ).val : ℝ) < (Nc μ : ℝ) := by exact_mod_cast hk_lt
      linarith
    rw [Set.mem_Icc, le_div_iff₀ hn_r, div_le_iff₀ hn_r]
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩

private lemma exp_coarseBlochMomentum_nat_mul
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k : Site4D Nc) (μ : Fin 4) (m : ℕ) :
    Complex.exp (Complex.I * ((coarseBlochMomentum Nc k μ * (m : ℝ) : ℝ) : ℂ)) =
      Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((centeredFreqInt (Nc μ) (k μ).val : ℤ) : ℂ) *
          (m : ℂ) / (Nc μ : ℂ)) := by
  unfold coarseBlochMomentum
  congr 1
  push_cast
  ring

private lemma exp_coarseBlochMomentum_period
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k : Site4D Nc) (μ : Fin 4) :
    Complex.exp (Complex.I * ((coarseBlochMomentum Nc k μ * (Nc μ : ℝ) : ℝ) : ℂ)) = 1 := by
  have hn_ne : (Nc μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (Nc μ))
  rw [exp_coarseBlochMomentum_nat_mul k μ (Nc μ), mul_div_cancel_right₀ _ hn_ne]
  have heq : 2 * (Real.pi : ℂ) * Complex.I * ((centeredFreqInt (Nc μ) (k μ).val : ℤ) : ℂ) =
      ((centeredFreqInt (Nc μ) (k μ).val : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Orthonormal 4D discrete Fourier character on `Site4D Nc`. -/
def coarseFourierBasis (Nc : Fin 4 → ℕ) (k x : Site4D Nc) : ℂ :=
  ∏ μ : Fin 4,
    ((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((coarseBlochMomentum Nc k μ * ((x μ).val : ℝ) : ℝ) : ℂ))

private lemma coarseFourierBasis_shiftSite4D
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k x : Site4D Nc) (μ : Fin 4) :
    coarseFourierBasis Nc k (shiftSite4D x μ) =
      Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) *
        coarseFourierBasis Nc k x := by
  unfold coarseFourierBasis
  have hmem : μ ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ μ
  rw [← Finset.mul_prod_erase Finset.univ _ hmem,
    ← Finset.mul_prod_erase Finset.univ
      (fun κ : Fin 4 ↦ ((1 / Real.sqrt (Nc κ : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((coarseBlochMomentum Nc k κ * ((x κ).val : ℝ) : ℝ) : ℂ))) hmem]
  have hrest :
      (∏ κ ∈ Finset.univ.erase μ,
        ((1 / Real.sqrt (Nc κ : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((coarseBlochMomentum Nc k κ * (((shiftSite4D x μ κ).val : ℕ) : ℝ) : ℝ) : ℂ))) =
      ∏ κ ∈ Finset.univ.erase μ,
        ((1 / Real.sqrt (Nc κ : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((coarseBlochMomentum Nc k κ * ((x κ).val : ℝ) : ℝ) : ℂ)) := by
    refine Finset.prod_congr rfl fun κ hκ ↦ ?_
    have hne : κ ≠ μ := Finset.ne_of_mem_erase hκ
    simp [shiftSite4D, hne]
  rw [hrest]
  have hstep :
      Complex.exp (Complex.I *
          ((coarseBlochMomentum Nc k μ * (((shiftSite4D x μ μ).val : ℕ) : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) *
          Complex.exp (Complex.I * ((coarseBlochMomentum Nc k μ * ((x μ).val : ℝ) : ℝ) : ℂ)) := by
    simp only [shiftSite4D, Function.update_self]
    have hx_lt : (x μ).val < Nc μ := ZMod.val_lt (x μ)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx_lt) with hwrap | hlt
    · have hwrap' : (x μ).val + 1 = Nc μ := hwrap
      have hval0 : (x μ + 1).val = 0 := by
        rcases eq_or_ne (Nc μ) 1 with h1 | hne1
        · have := ZMod.val_lt (x μ + 1); omega
        · have : Fact (1 < Nc μ) := ⟨by omega⟩
          rw [ZMod.val_add, ZMod.val_one, hwrap', Nat.mod_self]
      rw [hval0]
      simp only [Nat.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
      have hper := exp_coarseBlochMomentum_period k μ
      have hcast_w : (Nc μ : ℝ) = ((x μ).val : ℝ) + 1 := by exact_mod_cast hwrap'.symm
      have hsplit : Complex.I * ((coarseBlochMomentum Nc k μ * (Nc μ : ℝ) : ℝ) : ℂ) =
          Complex.I * (coarseBlochMomentum Nc k μ : ℂ) +
            Complex.I * ((coarseBlochMomentum Nc k μ * ((x μ).val : ℝ) : ℝ) : ℂ) := by
        rw [hcast_w]
        push_cast
        ring
      rw [hsplit, Complex.exp_add] at hper
      exact hper.symm
    · have : Fact (1 < Nc μ) := ⟨by omega⟩
      have hval1 : (x μ + 1).val = (x μ).val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt]
      rw [hval1]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [hstep]
  ring

private lemma centeredFreqInt_sub_dvd_iff {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((n : ℤ) ∣ centeredFreqInt n a - centeredFreqInt n b) ↔ a = b := by
  constructor
  · intro hdvd
    have hcong : centeredFreqInt n a ≡ (a : ℤ) [ZMOD (n : ℤ)] := by
      unfold centeredFreqInt
      split_ifs
      · exact Int.ModEq.refl _
      · rw [Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩
    have hcongb : centeredFreqInt n b ≡ (b : ℤ) [ZMOD (n : ℤ)] := by
      unfold centeredFreqInt
      split_ifs
      · exact Int.ModEq.refl _
      · rw [Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩
    have hab_mod : (a : ℤ) ≡ (b : ℤ) [ZMOD (n : ℤ)] := by
      have h1 : centeredFreqInt n a ≡ centeredFreqInt n b [ZMOD (n : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-(hdvd.choose), by linarith [hdvd.choose_spec]⟩
      exact (hcong.symm.trans h1).trans hcongb
    rw [Int.modEq_iff_dvd] at hab_mod
    rcases hab_mod with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    subst hq0
    omega
  · rintro rfl
    simp

private lemma fourier_1d_sum_zmod {n : ℕ} [NeZero n] (q₁ q₂ : ℤ)
    (hdvd_iff : ((n : ℤ) ∣ q₂ - q₁) ↔ q₁ = q₂) :
    (∑ x : ZMod n,
      conj (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q₁ : ℂ) * ((x.val : ℕ) : ℂ) / (n : ℂ))) *
        (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q₂ : ℂ) * ((x.val : ℕ) : ℂ) / (n : ℂ)))) =
      if q₁ = q₂ then 1 else 0 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set c : ℂ := ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
  have hc2 : c * c = (1 / (n : ℂ)) := by
    have hr : (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) = 1 / (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_r.le
      have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_r).ne'
      field_simp [hne]
      linarith
    dsimp [c]
    rw [← Complex.ofReal_mul, hr]
    push_cast
    rfl
  set r : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q₂ - q₁ : ℤ) : ℂ) / (n : ℂ))
  have hterm : ∀ x : ZMod n,
      conj (c * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (q₁ : ℂ) * ((x.val : ℕ) : ℂ) / (n : ℂ))) *
        (c * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (q₂ : ℂ) * ((x.val : ℕ) : ℂ) / (n : ℂ))) =
      (c * c) * r ^ x.val := by
    intro x
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    let θ₁ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (q₁ : ℂ) * ((x.val : ℕ) : ℂ) / (n : ℂ)
    let θ₂ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (q₂ : ℂ) * ((x.val : ℕ) : ℂ) / (n : ℂ)
    have hconj_arg : conj θ₁ = -θ₁ := by
      dsimp [θ₁]
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast]
      ring
    change (c * Complex.exp (conj θ₁)) * (c * Complex.exp θ₂) = (c * c) * r ^ x.val
    rw [hconj_arg]
    have hr_pow : r ^ x.val =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q₂ - q₁ : ℤ) : ℂ) *
          ((x.val : ℕ) : ℂ) / (n : ℂ)) := by
      dsimp [r]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hr_pow]
    calc (c * Complex.exp (-θ₁)) * (c * Complex.exp θ₂)
        = (c * c) * (Complex.exp (-θ₁) * Complex.exp θ₂) := by ring
      _ = (c * c) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q₂ - q₁ : ℤ) : ℂ) *
              ((x.val : ℕ) : ℂ) / (n : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          dsimp [θ₁, θ₂]
          push_cast
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_range : (∑ x : ZMod n, r ^ x.val) = ∑ m ∈ Finset.range n, r ^ m := by
    refine Finset.sum_bij (fun x _ ↦ x.val)
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun x₁ _ x₂ _ h ↦ ZMod.val_injective n h)
      (fun m hm ↦ ⟨(m : ZMod n), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_range]
  by_cases hq : q₁ = q₂
  · subst hq
    have hr1 : r = 1 := by simp [r]
    simp [hr1, hc2, hn_c]
  · simp only [hq, ↓reduceIte]
    have hr_ne1 : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨m, hm⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      have hmul_eq : ((q₂ - q₁ : ℤ) : ℂ) = (((n : ℤ) * m : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        have h1 : (2 * (Real.pi : ℂ) * Complex.I * ((q₂ - q₁ : ℤ) : ℂ) / (n : ℂ)) * (n : ℂ) =
            ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (n : ℂ) :=
          congrArg (· * (n : ℂ)) hm
        rw [div_mul_cancel₀ _ hn_c] at h1
        push_cast at h1 ⊢
        linear_combination h1
      have hdvd : (n : ℤ) ∣ q₂ - q₁ := ⟨m, Int.cast_injective (α := ℂ) hmul_eq⟩
      exact hq (hdvd_iff.mp hdvd)
    have hrn1 : r ^ n = 1 := by
      dsimp [r]
      rw [← Complex.exp_nat_mul, mul_comm (n : ℂ), div_mul_cancel₀ _ hn_c]
      have heq : 2 * (Real.pi : ℂ) * Complex.I * ((q₂ - q₁ : ℤ) : ℂ) =
          ((q₂ - q₁ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hr_ne1, hrn1, sub_self, zero_div, mul_zero]

private lemma coarseFourierBasis_orthonormal
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k₁ k₂ : Site4D Nc) :
    (∑ x : Site4D Nc, conj (coarseFourierBasis Nc k₁ x) * coarseFourierBasis Nc k₂ x) =
      if k₁ = k₂ then 1 else 0 := by
  unfold coarseFourierBasis
  have hprod : ∀ x : Site4D Nc,
      conj (∏ μ : Fin 4,
          ((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I * ((coarseBlochMomentum Nc k₁ μ * ((x μ).val : ℝ) : ℝ) : ℂ))) *
        (∏ μ : Fin 4,
          ((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I * ((coarseBlochMomentum Nc k₂ μ * ((x μ).val : ℝ) : ℝ) : ℂ))) =
      ∏ μ : Fin 4,
        (conj (((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I * ((coarseBlochMomentum Nc k₁ μ * ((x μ).val : ℝ) : ℝ) : ℂ))) *
          (((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I * ((coarseBlochMomentum Nc k₂ μ * ((x μ).val : ℝ) : ℝ) : ℂ)))) := by
    intro x
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hprod_sum := (Fintype.prod_sum (fun (μ : Fin 4) (a : ZMod (Nc μ)) ↦
    conj (((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (Complex.I * ((coarseBlochMomentum Nc k₁ μ * ((a.val : ℕ) : ℝ) : ℝ) : ℂ))) *
      (((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (Complex.I * ((coarseBlochMomentum Nc k₂ μ * ((a.val : ℕ) : ℝ) : ℝ) : ℂ))))).symm
  rw [hprod_sum]
  have h1d : ∀ μ : Fin 4,
      (∑ a : ZMod (Nc μ),
        conj (((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I * ((coarseBlochMomentum Nc k₁ μ * ((a.val : ℕ) : ℝ) : ℝ) : ℂ))) *
          (((1 / Real.sqrt (Nc μ : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I * ((coarseBlochMomentum Nc k₂ μ * ((a.val : ℕ) : ℝ) : ℝ) : ℂ)))) =
      if k₁ μ = k₂ μ then 1 else 0 := by
    intro μ
    simp_rw [exp_coarseBlochMomentum_nat_mul]
    have hdvd : (((Nc μ : ℤ) ∣
        centeredFreqInt (Nc μ) (k₂ μ).val - centeredFreqInt (Nc μ) (k₁ μ).val) ↔
        centeredFreqInt (Nc μ) (k₁ μ).val = centeredFreqInt (Nc μ) (k₂ μ).val) := by
      constructor
      · intro h
        have heq := (centeredFreqInt_sub_dvd_iff (ZMod.val_lt (k₂ μ)) (ZMod.val_lt (k₁ μ))).mp h
        rw [heq]
      · intro h; rw [h]; simp
    rw [fourier_1d_sum_zmod _ _ hdvd]
    have hinj : centeredFreqInt (Nc μ) (k₁ μ).val = centeredFreqInt (Nc μ) (k₂ μ).val ↔
        k₁ μ = k₂ μ := by
      constructor
      · intro h
        have hd : ((Nc μ : ℤ) ∣
            centeredFreqInt (Nc μ) (k₁ μ).val - centeredFreqInt (Nc μ) (k₂ μ).val) := by
          rw [h]; simp
        exact ZMod.val_injective (Nc μ)
          ((centeredFreqInt_sub_dvd_iff (ZMod.val_lt (k₁ μ)) (ZMod.val_lt (k₂ μ))).mp hd)
      · intro h; rw [h]
    simp [hinj]
  simp_rw [h1d]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ μ₀ : Fin 4, k₁ μ₀ ≠ k₂ μ₀ := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    rcases hex with ⟨μ₀, hμ₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [hμ₀])

private lemma coarseFourierBasis_dual_orthonormal
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (x₁ x₂ : Site4D Nc) :
    (∑ k : Site4D Nc, conj (coarseFourierBasis Nc k x₁) * coarseFourierBasis Nc k x₂) =
      if x₁ = x₂ then 1 else 0 := by
  -- Orthonormal matrix over finite type `Site4D Nc` (`Fintype.card`) has `Uᴴ * U = 1 → U * Uᴴ = 1`!
  let M : Matrix (Site4D Nc) (Site4D Nc) ℂ := fun k x ↦ coarseFourierBasis Nc k x
  have hmul : M * Mᴴ = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have hswap : ∀ x : Site4D Nc, M k₁ x * star (M k₂ x) = conj (M k₂ x) * M k₁ x :=
      fun x ↦ mul_comm _ _
    simp_rw [hswap]
    dsimp [M]
    rw [coarseFourierBasis_orthonormal k₂ k₁]
    by_cases h : k₁ = k₂
    · subst h; simp
    · have h' : k₂ ≠ k₁ := Ne.symm h; simp [h, h']
  have hcomm : Mᴴ * M = 1 := mul_eq_one_comm.mp hmul
  have hentry : (Mᴴ * M) x₁ x₂ = (1 : Matrix (Site4D Nc) (Site4D Nc) ℂ) x₁ x₂ :=
    congrFun (congrFun hcomm x₁) x₂
  change (∑ k : Site4D Nc, conj (coarseFourierBasis Nc k x₁) * coarseFourierBasis Nc k x₂) =
    if x₁ = x₂ then 1 else 0 at hentry
  exact hentry

private lemma coarseFourier_parseval {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (g : Site4D Nc → ℂ) :
    (∑ k : Site4D Nc, Complex.normSq (∑ x : Site4D Nc, conj (coarseFourierBasis Nc k x) * g x)) =
      ∑ x : Site4D Nc, Complex.normSq (g x) := by
  simp_rw [normSq_eq_conj_mul_re, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x : Site4D Nc, ∑ k : Site4D Nc, ∑ y : Site4D Nc,
        (conj (conj (coarseFourierBasis Nc k x) * g x) *
          (conj (coarseFourierBasis Nc k y) * g y)).re) =
      ∑ x : Site4D Nc, ∑ y : Site4D Nc, ∑ k : Site4D Nc,
        (conj (conj (coarseFourierBasis Nc k x) * g x) *
          (conj (coarseFourierBasis Nc k y) * g y)).re :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : ∀ y : Site4D Nc,
      (∑ k : Site4D Nc,
        (conj (conj (coarseFourierBasis Nc k x) * g x) *
          (conj (coarseFourierBasis Nc k y) * g y)).re) =
      if x = y then (conj (g x) * g x).re else 0 := by
    intro y
    rw [← Complex.re_sum]
    have halg : ∀ k : Site4D Nc,
        conj (conj (coarseFourierBasis Nc k x) * g x) *
          (conj (coarseFourierBasis Nc k y) * g y) =
        (conj (g x) * g y) * (conj (coarseFourierBasis Nc k y) * coarseFourierBasis Nc k x) := by
      intro k
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp_rw [halg, ← Finset.mul_sum, coarseFourierBasis_dual_orthonormal y x]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy; simp [hxy, hyx]
  simp_rw [hinner]
  simp

private lemma shift_blockSite_of_true {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ξ : ParityCube 4} {μ : Fin 4} (hξ : ξ μ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) (flipCube ξ μ) := by
  let η := flipCube ξ μ
  have hη_f : η μ = false := by simp [η, flipCube, hξ]
  have hξ_eq : ξ = Function.update η μ true := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [hξ]
    · simp [η, flipCube, h]
  rw [hξ_eq, ← shift_blockSite_of_false x hη_f]
  -- Now prove `shiftSite4D (shiftSite4D (blockSite4D x η) μ) μ = blockSite4D (shiftSite4D x μ) η`!
  funext ρ
  by_cases h : ρ = μ
  · subst h
    have hfl : flipCube (Function.update η ρ true) ρ ρ = false := by simp [flipCube]
    simp only [shiftSite4D, Function.update_self, blockSite4D, Pi.add_apply, fineOffset, boolStep,
      hη_f, hfl, Bool.cond_false, Nat.cast_zero, add_zero, dblSite4D]
    let s : ℕ := (x ρ).val + 1
    have hpos_c : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
    have hval_add : (x ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hx10 : (x ρ + 1).val = 0 := by have := ZMod.val_lt (x ρ + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (x ρ).val + 2 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) = 2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by
        ring
      rw [h2, hdiv]
      dsimp [s]; ring
    have hcast := congrArg (fun m : ℕ ↦ (m : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · have hflip_ne : flipCube (Function.update η μ true) μ ρ = η ρ := by
      simp [flipCube, h]
    simp [shiftSite4D, h, blockSite4D, dblSite4D, fineOffset, hflip_ne]

/-- Coarse-Bloch cell link field at wavevector `k : Site4D Nc` for a real scalar link field. -/
def scalarBlochCellField {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (f : Link4D Nf → ℝ) (k : Site4D Nc) : ComplexLinkField 4 :=
  fun ξ μ ↦ ∑ x : Site4D Nc, conj (coarseFourierBasis Nc k x) * (f (blockSite4D x ξ, μ) : ℂ)

/-- Real Walsh–Bloch modes of a real scalar link field `f : Link4D Nf → ℝ`. -/
def scalarWalshRe {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (f : Link4D Nf → ℝ) (k : Site4D Nc) : RealWalshField 4 :=
  fun s μ ↦ (walshTransform 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) s μ).re

/-- Imaginary Walsh–Bloch modes of a real scalar link field `f : Link4D Nf → ℝ`. -/
def scalarWalshIm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (f : Link4D Nf → ℝ) (k : Site4D Nc) : RealWalshField 4 :=
  fun s μ ↦ (walshTransform 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) s μ).im

private lemma bloch_step_eq_phase {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (f : Link4D Nf → ℝ) (k : Site4D Nc) (ξ : ParityCube 4) (μ ν : Fin 4) :
    (∑ x : Site4D Nc,
        conj (coarseFourierBasis Nc k x) * (f (shiftSite4D (blockSite4D x ξ) μ, ν) : ℂ)) =
      (if ξ μ then Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) else 1) *
        scalarBlochCellField f k (flipCube ξ μ) ν := by
  cases hξ : ξ μ
  · have hup : Function.update ξ μ true = flipCube ξ μ := by
      funext ρ
      by_cases h : ρ = μ
      · subst h; simp [flipCube, hξ]
      · simp [flipCube, h]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, scalarBlochCellField]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_blockSite_of_false x hξ, hup]
  · simp only [↓reduceIte, scalarBlochCellField, Finset.mul_sum]
    have hsh : ∀ x : Site4D Nc,
        conj (coarseFourierBasis Nc k x) * (f (shiftSite4D (blockSite4D x ξ) μ, ν) : ℂ) =
        Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) *
          (conj (coarseFourierBasis Nc k (shiftSite4D x μ)) *
            (f (blockSite4D (shiftSite4D x μ) (flipCube ξ μ), ν) : ℂ)) := by
      intro x
      rw [shift_blockSite_of_true hNf x hξ, coarseFourierBasis_shiftSite4D k x μ, map_mul]
      have hexp_inv :
          Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) *
            conj (Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ))) = 1 := by
        rw [conj_exp_I_mul_real, mul_comm]
        exact exp_neg_mul_exp_pos _
      calc conj (coarseFourierBasis Nc k x) *
              (f (blockSite4D (shiftSite4D x μ) (flipCube ξ μ), ν) : ℂ)
          = (Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) *
              conj (Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)))) *
              conj (coarseFourierBasis Nc k x) *
              (f (blockSite4D (shiftSite4D x μ) (flipCube ξ μ), ν) : ℂ) := by
            rw [hexp_inv, one_mul]
        _ = _ := by ring
    simp_rw [hsh]
    let shEquiv : Site4D Nc ≃ Site4D Nc :=
      { toFun := fun x ↦ shiftSite4D x μ
        invFun := fun x ↦ Function.update x μ (x μ - 1)
        left_inv := fun x ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun x ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp shEquiv
      (fun y : Site4D Nc ↦ Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) *
        (conj (coarseFourierBasis Nc k y) * (f (blockSite4D y (flipCube ξ μ), ν) : ℂ)))

private lemma sum_ordered_pairs4 (h : (Fin 4 × Fin 4) → ℝ) :
    (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, h pq.1) =
      h (0, 1) + h (0, 2) + h (0, 3) + h (1, 2) + h (1, 3) + h (2, 3) := by
  have hbij : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, h pq.1) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2), h q :=
    Finset.sum_bij (fun pq _ ↦ pq.1)
      (fun pq _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, pq.2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  simp only [(by decide : ¬ ((0 : Fin 4) < 0)), (by decide : (0 : Fin 4) < 1),
    (by decide : (0 : Fin 4) < 2), (by decide : (0 : Fin 4) < 3),
    (by decide : ¬ ((1 : Fin 4) < 0)), (by decide : ¬ ((1 : Fin 4) < 1)),
    (by decide : (1 : Fin 4) < 2), (by decide : (1 : Fin 4) < 3),
    (by decide : ¬ ((2 : Fin 4) < 0)), (by decide : ¬ ((2 : Fin 4) < 1)),
    (by decide : ¬ ((2 : Fin 4) < 2)), (by decide : (2 : Fin 4) < 3),
    (by decide : ¬ ((3 : Fin 4) < 0)), (by decide : ¬ ((3 : Fin 4) < 1)),
    (by decide : ¬ ((3 : Fin 4) < 2)), (by decide : ¬ ((3 : Fin 4) < 3)), ↓reduceIte]
  ring

private lemma ordered_plaq_sum_eq_half_all {g : Fin 4 → Fin 4 → ℝ}
    (hdiag : ∀ μ : Fin 4, g μ μ = 0)
    (hsym : ∀ μ ν : Fin 4, g ν μ = g μ ν) :
    (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq.1.1 pq.1.2) =
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, g μ ν := by
  rw [sum_ordered_pairs4 (fun q ↦ g q.1 q.2)]
  simp only [Fin.sum_univ_four]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
  ring

private lemma scalar_torus_bloch_walsh_plancherel
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Link4D Nf → ℝ) :
    (∑ e : Link4D Nf, (f e) ^ 2) =
      (∑ k : Site4D Nc,
        (walshNormSq 4 (scalarWalshRe f k) + walshNormSq 4 (scalarWalshIm f k))) ∧
    (∑ p : Plaquette4D Nf, (linPlaqCurl f p) ^ 2) =
      (∑ k : Site4D Nc,
        (walshCurlEnergy 4 (coarseBlochMomentum Nc k) (scalarWalshRe f k) +
          walshCurlEnergy 4 (coarseBlochMomentum Nc k) (scalarWalshIm f k))) := by
  let linkEquiv : (Site4D Nc × ParityCube 4) × Fin 4 ≃ Link4D Nf :=
    (blockSiteEquiv hNf).prodCongr (Equiv.refl (Fin 4))
  have hnorm_lhs :
      (∑ e : Link4D Nf, (f e) ^ 2) =
        ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ x : Site4D Nc,
          Complex.normSq ((f (blockSite4D x ξ, μ) : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp linkEquiv (fun e : Link4D Nf ↦ (f e) ^ 2)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    change (f (blockSite4D x ξ, μ)) ^ 2 = _
    rw [Complex.normSq_ofReal, sq]
  have hnorm_bloch :
      (∑ e : Link4D Nf, (f e) ^ 2) =
        ∑ k : Site4D Nc, posNormSq 4 (scalarBlochCellField f k) := by
    rw [hnorm_lhs]
    have hparseval_link :
        (∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ x : Site4D Nc,
          Complex.normSq ((f (blockSite4D x ξ, μ) : ℝ) : ℂ)) =
        ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ k : Site4D Nc,
          Complex.normSq (scalarBlochCellField f k ξ μ) :=
      Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun μ _ ↦
        (coarseFourier_parseval (fun x ↦ ((f (blockSite4D x ξ, μ) : ℝ) : ℂ))).symm
    rw [hparseval_link]
    unfold posNormSq
    calc (∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ k : Site4D Nc,
            Complex.normSq (scalarBlochCellField f k ξ μ))
        = ∑ ξ : ParityCube 4, ∑ k : Site4D Nc, ∑ μ : Fin 4,
            Complex.normSq (scalarBlochCellField f k ξ μ) :=
          Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_comm
      _ = ∑ k : Site4D Nc, ∑ ξ : ParityCube 4, ∑ μ : Fin 4,
            Complex.normSq (scalarBlochCellField f k ξ μ) := Finset.sum_comm
  have hnorm_walsh : ∀ k : Site4D Nc,
      posNormSq 4 (scalarBlochCellField f k) =
        walshNormSq 4 (scalarWalshRe f k) + walshNormSq 4 (scalarWalshIm f k) := by
    intro k
    have hinv := invWalshTransform_walshTransform 4 (coarseBlochMomentum Nc k)
      (scalarBlochCellField f k)
    conv_lhs => rw [← hinv]
    exact posNormSq_invWalsh 4 (coarseBlochMomentum Nc k) _
  -- Plaquette curl Plancherel:
  let plaqEquiv : (Site4D Nc × ParityCube 4) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≃
      Plaquette4D Nf :=
    (blockSiteEquiv hNf).prodCongr (Equiv.refl _)
  have hcurl_lhs :
      (∑ p : Plaquette4D Nf, (linPlaqCurl f p) ^ 2) =
        (1 / 2 : ℝ) * ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4D Nc,
          Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp plaqEquiv (fun p : Plaquette4D Nf ↦ (linPlaqCurl f p) ^ 2)]
    simp only [Fintype.sum_prod_type]
    change (∑ x : Site4D Nc, ∑ ξ : ParityCube 4,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (linPlaqCurl f (blockSite4D x ξ, pq)) ^ 2) = _
    have hsite : ∀ (x : Site4D Nc) (ξ : ParityCube 4),
        (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (linPlaqCurl f (blockSite4D x ξ, pq)) ^ 2) =
        (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ) := by
      intro x ξ
      have heq_pq : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (linPlaqCurl f (blockSite4D x ξ, pq)) ^ 2 =
            Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) pq.1.1 pq.1.2 : ℝ) : ℂ) := by
        intro pq
        rw [Complex.normSq_ofReal, ← sq]
        rfl
      rw [Finset.sum_congr rfl fun pq _ ↦ heq_pq pq]
      refine ordered_plaq_sum_eq_half_all
        (g := fun μ ν ↦ Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ))
        (fun μ ↦ ?_) (fun μ ν ↦ ?_)
      · have hz : linOrientedCurl f (blockSite4D x ξ) μ μ = 0 := by
          unfold linOrientedCurl; ring
        rw [hz, Complex.ofReal_zero, Complex.normSq_zero]
      · have hneg : linOrientedCurl f (blockSite4D x ξ) ν μ =
            -linOrientedCurl f (blockSite4D x ξ) μ ν := by
          unfold linOrientedCurl; ring
        rw [hneg, Complex.ofReal_neg, Complex.normSq_neg]
    have hsite_sum :
        (∑ x : Site4D Nc, ∑ ξ : ParityCube 4,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (linPlaqCurl f (blockSite4D x ξ, pq)) ^ 2) =
        ∑ x : Site4D Nc, ∑ ξ : ParityCube 4,
          (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦ hsite x ξ
    rw [hsite_sum]
    simp_rw [← Finset.mul_sum]
    congr 1
    calc (∑ x : Site4D Nc, ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ))
        = ∑ ξ : ParityCube 4, ∑ x : Site4D Nc, ∑ μ : Fin 4, ∑ ν : Fin 4,
            Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ) := Finset.sum_comm
      _ = ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ x : Site4D Nc, ∑ ν : Fin 4,
            Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4D Nc,
            Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hcurl_bloch_pt : ∀ (k : Site4D Nc) (ξ : ParityCube 4) (μ ν : Fin 4),
      (∑ x : Site4D Nc,
        conj (coarseFourierBasis Nc k x) *
          ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ)) =
      posPlaquetteCurl 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) ξ μ ν := by
    intro k ξ μ ν
    unfold linOrientedCurl posPlaquetteCurl
    push_cast
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      bloch_step_eq_phase hNf f k]
    change scalarBlochCellField f k ξ μ +
        (if ξ μ then Complex.exp (Complex.I * (coarseBlochMomentum Nc k μ : ℂ)) else 1) *
          scalarBlochCellField f k (flipCube ξ μ) ν -
        (if ξ ν then Complex.exp (Complex.I * (coarseBlochMomentum Nc k ν : ℂ)) else 1) *
          scalarBlochCellField f k (flipCube ξ ν) μ -
        scalarBlochCellField f k ξ ν = _
    ring
  have hcurl_bloch :
      (∑ p : Plaquette4D Nf, (linPlaqCurl f p) ^ 2) =
        ∑ k : Site4D Nc, posCurlEnergy 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) := by
    rw [hcurl_lhs]
    have hparseval_curl :
        (∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4D Nc,
          Complex.normSq ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ)) =
        ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Site4D Nc,
          Complex.normSq
            (posPlaquetteCurl 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) ξ μ ν) :=
      Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ν _ ↦
          ((coarseFourier_parseval
            (fun x ↦ ((linOrientedCurl f (blockSite4D x ξ) μ ν : ℝ) : ℂ))).symm).trans
            (Finset.sum_congr rfl fun k _ ↦ by rw [hcurl_bloch_pt k ξ μ ν])
    rw [hparseval_curl]
    unfold posCurlEnergy
    have hcomm4 :
        (∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Site4D Nc,
          Complex.normSq
            (posPlaquetteCurl 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) ξ μ ν)) =
        ∑ k : Site4D Nc, ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Complex.normSq
            (posPlaquetteCurl 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) ξ μ ν) := by
      calc _ = ∑ ξ : ParityCube 4, ∑ μ : Fin 4, ∑ k : Site4D Nc, ∑ ν : Fin 4,
              Complex.normSq
                (posPlaquetteCurl 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) ξ μ ν) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ ξ : ParityCube 4, ∑ k : Site4D Nc, ∑ μ : Fin 4, ∑ ν : Fin 4,
              Complex.normSq
                (posPlaquetteCurl 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) ξ μ ν) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm4, Finset.mul_sum]
  have hcurl_walsh : ∀ k : Site4D Nc,
      posCurlEnergy 4 (coarseBlochMomentum Nc k) (scalarBlochCellField f k) =
        walshCurlEnergy 4 (coarseBlochMomentum Nc k) (scalarWalshRe f k) +
          walshCurlEnergy 4 (coarseBlochMomentum Nc k) (scalarWalshIm f k) := by
    intro k
    have hinv := invWalshTransform_walshTransform 4 (coarseBlochMomentum Nc k)
      (scalarBlochCellField f k)
    conv_lhs => rw [← hinv]
    exact posCurlEnergy_invWalsh 4 (coarseBlochMomentum Nc k) _
  exact ⟨by rw [hnorm_bloch]; exact Finset.sum_congr rfl fun k _ ↦ hnorm_walsh k,
    by rw [hcurl_bloch]; exact Finset.sum_congr rfl fun k _ ↦ hcurl_walsh k⟩

/-- Canonical Frobenius-orthonormal basis of `lieTangent (carrierRange L)` chosen from
    `exists_frobOrthonormal_basis`. -/
def lieFrobBasis
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
      lieTangent (carrierRange L) (isClosed_carrierRange L) :=
  (exists_frobOrthonormal_basis (lieTangent (carrierRange L) (isClosed_carrierRange L))).choose

/-- Real Walsh–Bloch component `(a, k) ↦ RealWalshField 4` of a Lie-algebra link fluctuation `X`. -/
def lieWalshModeRe
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (a : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))))
    (k : Site4D Nc) : RealWalshField 4 :=
  scalarWalshRe (fun e ↦ frobInner (lieFrobBasis L a).1 (X e)) k

/-- Imaginary Walsh–Bloch component `(a, k) ↦ RealWalshField 4` of `X`. -/
def lieWalshModeIm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (a : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))))
    (k : Site4D Nc) : RealWalshField 4 :=
  scalarWalshIm (fun e ↦ frobInner (lieFrobBasis L a).1 (X e)) k

/-- Total Walsh squared norm summed across all Lie-algebra basis directions and coarse momenta. -/
def totalLieWalshNormSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) : ℝ :=
  ∑ a, ∑ k : Site4D Nc,
    (walshNormSq 4 (lieWalshModeRe L X a k) + walshNormSq 4 (lieWalshModeIm L X a k))

/-- Covariant Walsh wire-average and horizontal divergence-free fluctuation fiber on `Link4D Nf`. -/
def InCovariantWalshFiber
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) : Prop :=
  ∀ (a : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))))
    (k : Site4D Nc),
    let q := coarseBlochMomentum Nc k
    let Bre := lieWalshModeRe L X a k
    let Bim := lieWalshModeIm L X a k
    (∀ μ : Fin 4,
      blochGamma (q μ) * Bre (zeroCube 4) μ +
        blochSigma (q μ) * Bre (flipCube (zeroCube 4) μ) μ = 0) ∧
    (∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q s μ * Bre s μ) = 0) ∧
    (∀ μ : Fin 4,
      blochGamma (q μ) * Bim (zeroCube 4) μ +
        blochSigma (q μ) * Bim (flipCube (zeroCube 4) μ) μ = 0) ∧
    (∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q s μ * Bim s μ) = 0)

/-- **CSHW2a (`torus_bloch_walsh_plancherel`):**
    Exact 4D torus Plancherel identities bridging Lie-algebra link and plaquette-curl norms on
    `Link4D Nf` (`Nf μ = 2 * Nc μ`) to `walshNormSq 4` and `walshCurlEnergy 4` across all
    Lie-algebra directions and coarse Brillouin-zone momenta `coarseBlochMomentum Nc k`. -/
theorem torus_bloch_walsh_plancherel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    (∑ e : Link4D Nf, frobNorm (X e) ^ 2) = totalLieWalshNormSq L (Nc := Nc) X ∧
    (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) =
      ∑ a, ∑ k : Site4D Nc,
        (walshCurlEnergy 4 (coarseBlochMomentum Nc k) (lieWalshModeRe L X a k) +
          walshCurlEnergy 4 (coarseBlochMomentum Nc k) (lieWalshModeIm L X a k)) := by
  let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  have hspan : ∀ w : 𝔤, w.1 = linComb (lieFrobBasis L)
      (fun j ↦ frobInner (lieFrobBasis L j).1 w.1) :=
    (exists_frobOrthonormal_basis 𝔤).choose_spec.2
  have hfrob_e : ∀ e : Link4D Nf,
      frobNorm (X e) ^ 2 = ∑ a, (frobInner (lieFrobBasis L a).1 (X e)) ^ 2 := by
    intro e
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_parseval hspan (hX e)]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hcurl_mem : ∀ p : Plaquette4D Nf, linPlaqCurl X p ∈ 𝔤 := fun p ↦
    𝔤.sub_mem (𝔤.sub_mem (𝔤.add_mem (hX _) (hX _)) (hX _)) (hX _)
  have hfrob_p : ∀ p : Plaquette4D Nf,
      frobNorm (linPlaqCurl X p) ^ 2 =
        ∑ a, (linPlaqCurl (fun e ↦ frobInner (lieFrobBasis L a).1 (X e)) p) ^ 2 := by
    intro p
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_parseval hspan (hcurl_mem p)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← sq]
    congr 1
    unfold linPlaqCurl
    dsimp only
    rw [frobInner_sub_right, frobInner_sub_right, frobInner_add_right]
  refine ⟨?_, ?_⟩
  · simp_rw [hfrob_e]
    rw [Finset.sum_comm]
    unfold totalLieWalshNormSq lieWalshModeRe lieWalshModeIm
    exact Finset.sum_congr rfl fun a _ ↦
      (scalar_torus_bloch_walsh_plancherel hNf (fun e ↦ frobInner (lieFrobBasis L a).1 (X e))).1
  · simp_rw [hfrob_p]
    rw [Finset.sum_comm]
    unfold lieWalshModeRe lieWalshModeIm
    exact Finset.sum_congr rfl fun a _ ↦
      (scalar_torus_bloch_walsh_plancherel hNf (fun e ↦ frobInner (lieFrobBasis L a).1 (X e))).2

/-- **CSHW2b (`covariant_walsh_fiber_curl_ge_two_normSq`):**
    On `InCovariantWalshFiber`, every Lie-algebra fluctuation `X` on `Link4D Nf` (`Nf μ = 2 * Nc μ`)
    satisfies the sharp `Nc`-uniform `λ_min = 2` coercivity bound
      `2 * totalLieWalshNormSq L X = 2 * ∑_e ‖X e‖_F^2 ≤ ∑_p ‖linPlaqCurl X p‖_F^2`. -/
theorem covariant_walsh_fiber_curl_ge_two_normSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hfiber : InCovariantWalshFiber L (Nc := Nc) X) :
    2 * totalLieWalshNormSq L (Nc := Nc) X = 2 * (∑ e : Link4D Nf, frobNorm (X e) ^ 2) ∧
      2 * totalLieWalshNormSq L (Nc := Nc) X ≤
        ∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2 := by
  obtain ⟨hnorm, hcurl⟩ := torus_bloch_walsh_plancherel L hNf hX
  refine ⟨by rw [hnorm], ?_⟩
  rw [hcurl]
  unfold totalLieWalshNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  obtain ⟨hw_re, hd_re, hw_im, hd_im⟩ := hfiber a k
  have hq := fun μ : Fin 4 ↦ coarseBlochMomentum_mem_Icc k μ
  have h1 := covariant8_walsh_curl_ge_two_normSq hq (lieWalshModeRe L X a k) hw_re hd_re
  have h2 := covariant8_walsh_curl_ge_two_normSq hq (lieWalshModeIm L X a k) hw_im hd_im
  linarith

/-! ## Section 3 (`CSHW3`): Curved-Background `wilsonAction4D` + `stapledBlockKer` Hessian Weld -/

/-- Left-invariant unitary perturbation `U_bg e * exp(X e)` on `carrierRange L`. -/
def bgMulExpCarrierRange
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → carrierRange L)
    (X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    Link4D N → carrierRange L :=
  fun e ↦ U_bg e * expLinkCarrierRange L 1 X hX e

/-- Exact first-variation linear drift of `matrixPlaq L` around curved background `U_bg` at `p`. -/
def bgPlaqLinearDrift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → carrierRange L)
    (X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : Plaquette4D N) : ℝ :=
  let y := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  let u₁ := (U_bg (y, μ)).1.1
  let u₂ := (U_bg (shiftSite4D y μ, ν)).1.1
  let u₃ := (U_bg (shiftSite4D y ν, μ)).1.1
  let u₄ := (U_bg (y, ν)).1.1
  frobInner (u₁ * u₂ - u₄ * u₃)
    (u₁ * X (y, μ) * u₂ + u₁ * u₂ * X (shiftSite4D y μ, ν) -
      u₄ * X (y, ν) * u₃ - u₄ * u₃ * X (shiftSite4D y ν, μ))

/-- Summed linear background drift across all plaquettes of `Plaquette4D N`. -/
def wilsonBgLinearDrift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U_bg : Link4D N → carrierRange L)
    (X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) : ℝ :=
  ∑ p : Plaquette4D N, bgPlaqLinearDrift L U_bg X p

private lemma exp_self_quad_and_dev_le {d : ℕ}
    {M₀ : ℝ} (hM₀_le : M₀ ≤ 1 / 8)
    {A : Matrix (Fin d) (Fin d) ℂ} (hAm : frobNorm A ≤ M₀) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * frobNorm A ^ 2 ∧
      frobNorm (NormedSpace.exp A - 1) ≤ 2 * frobNorm A ∧
      frobNorm (A + (NormedSpace.exp A - 1 - A)) ≤ (5 / 4 : ℝ) * frobNorm A := by
  have hexp4 : Real.exp (frobNorm A) ≤ 4 :=
    (Real.exp_le_exp.mpr (hAm.trans (by linarith))).trans exp_one_le_four'
  have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) A
  rw [expTaylorPoly_two] at hrem
  have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
  have hsub : NormedSpace.exp A - (1 + A) = NormedSpace.exp A - 1 - A := by abel
  rw [hf2, hsub] at hrem
  have hr : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * frobNorm A ^ 2 :=
    hrem.trans ((mul_le_mul_of_nonneg_left hexp4 (by positivity)).trans_eq (by ring))
  have ha_nn : 0 ≤ frobNorm A := frobNorm_nonneg A
  have hsq : frobNorm A ^ 2 ≤ (1 / 8 : ℝ) * frobNorm A := by
    calc frobNorm A ^ 2 = frobNorm A * frobNorm A := sq _
      _ ≤ (1 / 8 : ℝ) * frobNorm A := mul_le_mul_of_nonneg_right (hAm.trans hM₀_le) ha_nn
  have hsum := frobNorm_add_le A (NormedSpace.exp A - 1 - A)
  have h54 : frobNorm (A + (NormedSpace.exp A - 1 - A)) ≤ (5 / 4 : ℝ) * frobNorm A := by linarith
  have h1 : NormedSpace.exp A - 1 = A + (NormedSpace.exp A - 1 - A) := by abel
  exact ⟨hr, by rw [h1]; linarith, h54⟩

private lemma twoStep_unitary_quad_remainder {d : ℕ}
    (u₁ u₂ : unitaryGroup (Fin d) ℂ)
    {M₀ : ℝ} (hM₀_le : M₀ ≤ 1 / 8)
    {X₁ X₂ : Matrix (Fin d) (Fin d) ℂ}
    (hX₁ : frobNorm X₁ ≤ M₀) (hX₂ : frobNorm X₂ ≤ M₀) :
    let r₁ := NormedSpace.exp X₁ - 1 - X₁
    let r₂ := NormedSpace.exp X₂ - 1 - X₂
    let q := u₁.1 * r₁ * u₂.1 + u₁.1 * u₂.1 * r₂ +
      u₁.1 * (X₁ + r₁) * u₂.1 * (NormedSpace.exp X₂ - 1)
    (u₁.1 * NormedSpace.exp X₁) * (u₂.1 * NormedSpace.exp X₂) =
        u₁.1 * u₂.1 + (u₁.1 * X₁ * u₂.1 + u₁.1 * u₂.1 * X₂) + q ∧
      frobNorm q ≤ 5 * (frobNorm X₁ ^ 2 + frobNorm X₂ ^ 2) := by
  intro r₁ r₂ q
  obtain ⟨hr₁, _, hxr₁⟩ := exp_self_quad_and_dev_le hM₀_le hX₁
  obtain ⟨hr₂, hdev₂, _⟩ := exp_self_quad_and_dev_le hM₀_le hX₂
  have heq : (u₁.1 * NormedSpace.exp X₁) * (u₂.1 * NormedSpace.exp X₂) =
      u₁.1 * u₂.1 + (u₁.1 * X₁ * u₂.1 + u₁.1 * u₂.1 * X₂) + q := by
    have he1 : NormedSpace.exp X₁ = 1 + X₁ + r₁ := by dsimp [r₁]; abel
    have he2 : NormedSpace.exp X₂ = 1 + (NormedSpace.exp X₂ - 1) := by abel
    have he2' : NormedSpace.exp X₂ - 1 = X₂ + r₂ := by dsimp [r₂]; abel
    dsimp [q]
    conv_lhs => rw [he1]
    calc (u₁.1 * (1 + X₁ + r₁)) * (u₂.1 * NormedSpace.exp X₂)
        = (u₁.1 * (1 + X₁ + r₁)) * (u₂.1 * (1 + (NormedSpace.exp X₂ - 1))) := by rw [← he2]
      _ = u₁.1 * u₂.1 + u₁.1 * X₁ * u₂.1 + u₁.1 * r₁ * u₂.1 +
            u₁.1 * u₂.1 * (NormedSpace.exp X₂ - 1) +
            u₁.1 * (X₁ + r₁) * u₂.1 * (NormedSpace.exp X₂ - 1) := by noncomm_ring
      _ = _ := by rw [he2']; noncomm_ring
  have ht1 : frobNorm (u₁.1 * r₁ * u₂.1) = frobNorm r₁ := by
    rw [Matrix.mul_assoc, frobNorm_unitary_mul_left u₁, frobNorm_unitary_mul_right _ u₂]
  have ht2 : frobNorm (u₁.1 * u₂.1 * r₂) = frobNorm r₂ := by
    rw [Matrix.mul_assoc, frobNorm_unitary_mul_left u₁, frobNorm_unitary_mul_left u₂]
  have ht3 : frobNorm (u₁.1 * (X₁ + r₁) * u₂.1 * (NormedSpace.exp X₂ - 1)) ≤
      3 * (frobNorm X₁ ^ 2 + frobNorm X₂ ^ 2) := by
    have hu : frobNorm (u₁.1 * (X₁ + r₁) * u₂.1) = frobNorm (X₁ + r₁) := by
      rw [Matrix.mul_assoc, frobNorm_unitary_mul_left u₁, frobNorm_unitary_mul_right _ u₂]
    have hnn1 : 0 ≤ (5 / 4 : ℝ) * frobNorm X₁ := mul_nonneg (by norm_num) (frobNorm_nonneg X₁)
    calc frobNorm (u₁.1 * (X₁ + r₁) * u₂.1 * (NormedSpace.exp X₂ - 1))
        ≤ frobNorm (u₁.1 * (X₁ + r₁) * u₂.1) * frobNorm (NormedSpace.exp X₂ - 1) :=
          frobNorm_mul_le _ _
      _ = frobNorm (X₁ + r₁) * frobNorm (NormedSpace.exp X₂ - 1) := by rw [hu]
      _ ≤ ((5 / 4 : ℝ) * frobNorm X₁) * (2 * frobNorm X₂) :=
          mul_le_mul hxr₁ hdev₂ (frobNorm_nonneg _) hnn1
      _ ≤ 3 * (frobNorm X₁ ^ 2 + frobNorm X₂ ^ 2) := by
          nlinarith [sq_nonneg (frobNorm X₁ - frobNorm X₂)]
  have ha1 := frobNorm_add_le (u₁.1 * r₁ * u₂.1 + u₁.1 * u₂.1 * r₂)
    (u₁.1 * (X₁ + r₁) * u₂.1 * (NormedSpace.exp X₂ - 1))
  have ha2 := frobNorm_add_le (u₁.1 * r₁ * u₂.1) (u₁.1 * u₂.1 * r₂)
  exact ⟨heq, by dsimp [q]; linarith⟩

private lemma curved_bg_linear_curl_bounds {d : ℕ}
    (u₁ u₂ u₃ u₄ : unitaryGroup (Fin d) ℂ)
    {A_bg : ℝ} (hA : 0 ≤ A_bg) (hA_le1 : A_bg ≤ 1)
    (hu₁ : frobNorm (u₁.1 - 1) ≤ A_bg) (hu₂ : frobNorm (u₂.1 - 1) ≤ A_bg)
    (hu₃ : frobNorm (u₃.1 - 1) ≤ A_bg) (hu₄ : frobNorm (u₄.1 - 1) ≤ A_bg)
    (X₁ X₂ X₃ X₄ : Matrix (Fin d) (Fin d) ℂ) :
    let L_bg := u₁.1 * X₁ * u₂.1 + u₁.1 * u₂.1 * X₂ - u₄.1 * X₄ * u₃.1 - u₄.1 * u₃.1 * X₃
    let C₀ := X₁ + X₂ - X₃ - X₄
    let D_x := frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄
    let S_sq := frobNorm X₁ ^ 2 + frobNorm X₂ ^ 2 + frobNorm X₃ ^ 2 + frobNorm X₄ ^ 2
    frobNorm L_bg ≤ 3 * D_x ∧
      frobNorm C₀ ^ 2 - 64 * A_bg * S_sq ≤ frobNorm L_bg ^ 2 := by
  intro L_bg C₀ D_x S_sq
  have hid : L_bg - C₀ =
      ((u₁.1 - 1) * X₁ * u₂.1 + X₁ * (u₂.1 - 1)) +
      ((u₁.1 - 1) * u₂.1 * X₂ + (u₂.1 - 1) * X₂) -
      ((u₄.1 - 1) * X₄ * u₃.1 + X₄ * (u₃.1 - 1)) -
      ((u₄.1 - 1) * u₃.1 * X₃ + (u₃.1 - 1) * X₃) := by
    dsimp only [L_bg, C₀]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have b1 : frobNorm ((u₁.1 - 1) * X₁ * u₂.1) ≤ A_bg * frobNorm X₁ := by
    rw [frobNorm_unitary_mul_right _ u₂]
    exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu₁ (frobNorm_nonneg _))
  have b2 : frobNorm (X₁ * (u₂.1 - 1)) ≤ A_bg * frobNorm X₁ :=
    (frobNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hu₂ (frobNorm_nonneg _)).trans_eq (mul_comm _ _))
  have b3 : frobNorm ((u₁.1 - 1) * u₂.1 * X₂) ≤ A_bg * frobNorm X₂ := by
    calc frobNorm ((u₁.1 - 1) * u₂.1 * X₂)
        ≤ frobNorm ((u₁.1 - 1) * u₂.1) * frobNorm X₂ := frobNorm_mul_le _ _
      _ = frobNorm (u₁.1 - 1) * frobNorm X₂ := by rw [frobNorm_unitary_mul_right _ u₂]
      _ ≤ A_bg * frobNorm X₂ := mul_le_mul_of_nonneg_right hu₁ (frobNorm_nonneg _)
  have b4 : frobNorm ((u₂.1 - 1) * X₂) ≤ A_bg * frobNorm X₂ :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu₂ (frobNorm_nonneg _))
  have b5 : frobNorm ((u₄.1 - 1) * X₄ * u₃.1) ≤ A_bg * frobNorm X₄ := by
    rw [frobNorm_unitary_mul_right _ u₃]
    exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu₄ (frobNorm_nonneg _))
  have b6 : frobNorm (X₄ * (u₃.1 - 1)) ≤ A_bg * frobNorm X₄ :=
    (frobNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hu₃ (frobNorm_nonneg _)).trans_eq (mul_comm _ _))
  have b7 : frobNorm ((u₄.1 - 1) * u₃.1 * X₃) ≤ A_bg * frobNorm X₃ := by
    calc frobNorm ((u₄.1 - 1) * u₃.1 * X₃)
        ≤ frobNorm ((u₄.1 - 1) * u₃.1) * frobNorm X₃ := frobNorm_mul_le _ _
      _ = frobNorm (u₄.1 - 1) * frobNorm X₃ := by rw [frobNorm_unitary_mul_right _ u₃]
      _ ≤ A_bg * frobNorm X₃ := mul_le_mul_of_nonneg_right hu₄ (frobNorm_nonneg _)
  have b8 : frobNorm ((u₃.1 - 1) * X₃) ≤ A_bg * frobNorm X₃ :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu₃ (frobNorm_nonneg _))
  have hdiff : frobNorm (L_bg - C₀) ≤ 2 * A_bg * D_x := by
    rw [hid]
    set p1 := (u₁.1 - 1) * X₁ * u₂.1 + X₁ * (u₂.1 - 1)
    set p2 := (u₁.1 - 1) * u₂.1 * X₂ + (u₂.1 - 1) * X₂
    set p3 := (u₄.1 - 1) * X₄ * u₃.1 + X₄ * (u₃.1 - 1)
    set p4 := (u₄.1 - 1) * u₃.1 * X₃ + (u₃.1 - 1) * X₃
    have t1 := frobNorm_sub_le (p1 + p2 - p3) p4
    have t2 := frobNorm_sub_le (p1 + p2) p3
    have t3 := frobNorm_add_le p1 p2
    have t4 := frobNorm_add_le ((u₁.1 - 1) * X₁ * u₂.1) (X₁ * (u₂.1 - 1))
    have t5 := frobNorm_add_le ((u₁.1 - 1) * u₂.1 * X₂) ((u₂.1 - 1) * X₂)
    have t6 := frobNorm_add_le ((u₄.1 - 1) * X₄ * u₃.1) (X₄ * (u₃.1 - 1))
    have t7 := frobNorm_add_le ((u₄.1 - 1) * u₃.1 * X₃) ((u₃.1 - 1) * X₃)
    have hd : frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄ = D_x := rfl
    linarith
  have hC₀_le : frobNorm C₀ ≤ D_x := by
    have hc : C₀ = X₁ + X₂ - X₃ - X₄ := rfl
    have hd : D_x = frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄ := rfl
    rw [hc, hd]
    linarith [frobNorm_sub_le (X₁ + X₂ - X₃) X₄, frobNorm_sub_le (X₁ + X₂) X₃,
      frobNorm_add_le X₁ X₂]
  have hD_nn : 0 ≤ D_x := by
    have hd : D_x = frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄ := rfl
    rw [hd]
    linarith [frobNorm_nonneg X₁, frobNorm_nonneg X₂, frobNorm_nonneg X₃, frobNorm_nonneg X₄]
  have hAD_le : A_bg * D_x ≤ D_x := by simpa using mul_le_mul_of_nonneg_right hA_le1 hD_nn
  have hL_le : frobNorm L_bg ≤ 3 * D_x := by
    have heq : L_bg = C₀ + (L_bg - C₀) := by abel
    have ht := frobNorm_add_le C₀ (L_bg - C₀)
    rw [← heq] at ht
    linarith
  have hsum4_sq : D_x ^ 2 ≤ 4 * S_sq := by
    have hd : D_x = frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄ := rfl
    have hs : S_sq = frobNorm X₁ ^ 2 + frobNorm X₂ ^ 2 + frobNorm X₃ ^ 2 + frobNorm X₄ ^ 2 := rfl
    rw [hd, hs]
    nlinarith [sq_nonneg (frobNorm X₁ - frobNorm X₂), sq_nonneg (frobNorm X₁ - frobNorm X₃),
      sq_nonneg (frobNorm X₁ - frobNorm X₄), sq_nonneg (frobNorm X₂ - frobNorm X₃),
      sq_nonneg (frobNorm X₂ - frobNorm X₄), sq_nonneg (frobNorm X₃ - frobNorm X₄)]
  refine ⟨hL_le, ?_⟩
  have hC_sub : C₀ = L_bg - (L_bg - C₀) := by abel
  have hsub_tri := frobNorm_sub_le L_bg (L_bg - C₀)
  rw [← hC_sub] at hsub_tri
  have htri : frobNorm C₀ ≤ frobNorm L_bg + 2 * A_bg * D_x := by linarith
  have hsq : frobNorm C₀ ^ 2 ≤ (frobNorm L_bg + 2 * A_bg * D_x) ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg C₀) htri 2
  have hprod_le : 4 * frobNorm L_bg * (A_bg * D_x) + 4 * A_bg ^ 2 * D_x ^ 2 ≤
      16 * A_bg * D_x ^ 2 := by
    have h1 : frobNorm L_bg * (A_bg * D_x) ≤ 3 * A_bg * D_x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hL_le (mul_nonneg hA hD_nn)
      linarith
    have h2 : A_bg ^ 2 * D_x ^ 2 ≤ A_bg * D_x ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D_x)
    linarith
  have hAS : A_bg * D_x ^ 2 ≤ 4 * A_bg * S_sq := by
    have hm := mul_le_mul_of_nonneg_left hsum4_sq hA
    linarith
  linarith

private lemma single_plaq_curved_bg_hessian_lb
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → carrierRange L)
    {X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {F_bg A_bg M₀ : ℝ} (hF : 0 ≤ F_bg) (hA : 0 ≤ A_bg) (hM₀ : 0 ≤ M₀)
    (hA_le1 : A_bg ≤ 1) (hM₀_le : M₀ ≤ 1 / 8)
    (hF_bdd : ∀ q : Plaquette4D N, frobNorm ((plaquetteHolonomy4D U_bg q).1.1 - 1) ≤ F_bg)
    (hA_bdd : ∀ e : Link4D N, frobNorm ((U_bg e).1.1 - 1) ≤ A_bg)
    (hX_bdd : ∀ e : Link4D N, frobNorm (X e) ≤ M₀)
    (p : Plaquette4D N) :
    let y := p.1
    let μ := p.2.1.1
    let ν := p.2.1.2
    let S_sq := frobNorm (X (y, μ)) ^ 2 + frobNorm (X (shiftSite4D y μ, ν)) ^ 2 +
      frobNorm (X (shiftSite4D y ν, μ)) ^ 2 + frobNorm (X (y, ν)) ^ 2
    (1 / 2 : ℝ) * frobNorm (linPlaqCurl X p) ^ 2 -
        120 * (F_bg + A_bg + M₀) * S_sq ≤
      (matrixPlaq L (plaquetteHolonomy4D U_bg p) -
        matrixPlaq L (plaquetteHolonomy4D (bgMulExpCarrierRange L U_bg X hX) p)) -
        bgPlaqLinearDrift L U_bg X p := by
  intro y μ ν S_sq
  have hdiff_plaq :
      matrixPlaq L (plaquetteHolonomy4D U_bg p) -
        matrixPlaq L (plaquetteHolonomy4D (bgMulExpCarrierRange L U_bg X hX) p) =
      ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (bgMulExpCarrierRange L U_bg X hX) p)) -
        ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U_bg p)) := by ring
  rw [hdiff_plaq, plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq L _ p.1 p.2,
    plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq L U_bg p.1 p.2]
  set u₁ := (U_bg (y, μ)).1
  set u₂ := (U_bg (shiftSite4D y μ, ν)).1
  set u₃ := (U_bg (shiftSite4D y ν, μ)).1
  set u₄ := (U_bg (y, ν)).1
  set X₁ := X (y, μ)
  set X₂ := X (shiftSite4D y μ, ν)
  set X₃ := X (shiftSite4D y ν, μ)
  set X₄ := X (y, ν)
  have hbg_mul : ∀ e : Link4D N,
      ((bgMulExpCarrierRange L U_bg X hX e).1.1) = (U_bg e).1.1 * NormedSpace.exp (X e) := by
    intro e
    change (U_bg e).1.1 * NormedSpace.exp ((1 : ℝ) • X e) = _
    rw [one_smul]
  simp only [hbg_mul]
  set Δ := u₁.1 * u₂.1 - u₄.1 * u₃.1
  have hΔ_le : frobNorm Δ ≤ F_bg := by
    have h1 := plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq L U_bg p.1 p.2
    have h2 : (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U_bg p) =
        (1 / 2 : ℝ) * frobNorm (((plaquetteHolonomy4D U_bg p).1.1) - 1) ^ 2 := by
      change unitaryDefect ((plaquetteHolonomy4D U_bg p).1) = _
      rw [unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
    have hsq : frobNorm Δ ^ 2 = frobNorm (((plaquetteHolonomy4D U_bg p).1.1) - 1) ^ 2 := by
      linarith
    rw [(sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq]
    exact hF_bdd p
  obtain ⟨hdec_f, hqf_le⟩ :=
    twoStep_unitary_quad_remainder u₁ u₂ hM₀_le (hX_bdd _) (hX_bdd _)
  obtain ⟨hdec_b, hqb_le⟩ :=
    twoStep_unitary_quad_remainder u₄ u₃ hM₀_le (hX_bdd _) (hX_bdd _)
  set q_f := u₁.1 * (NormedSpace.exp X₁ - 1 - X₁) * u₂.1 +
    u₁.1 * u₂.1 * (NormedSpace.exp X₂ - 1 - X₂) +
    u₁.1 * (X₁ + (NormedSpace.exp X₁ - 1 - X₁)) * u₂.1 * (NormedSpace.exp X₂ - 1)
  set q_b := u₄.1 * (NormedSpace.exp X₄ - 1 - X₄) * u₃.1 +
    u₄.1 * u₃.1 * (NormedSpace.exp X₃ - 1 - X₃) +
    u₄.1 * (X₄ + (NormedSpace.exp X₄ - 1 - X₄)) * u₃.1 * (NormedSpace.exp X₃ - 1)
  set L_bg := u₁.1 * X₁ * u₂.1 + u₁.1 * u₂.1 * X₂ - u₄.1 * X₄ * u₃.1 - u₄.1 * u₃.1 * X₃
  set Q := q_f - q_b
  have htot_eq : (u₁.1 * NormedSpace.exp X₁) * (u₂.1 * NormedSpace.exp X₂) -
      (u₄.1 * NormedSpace.exp X₄) * (u₃.1 * NormedSpace.exp X₃) = Δ + (L_bg + Q) := by
    rw [hdec_f, hdec_b]
    dsimp [Δ, L_bg, Q]
    abel
  have hQ_le : frobNorm Q ≤ 5 * S_sq := by
    have hs := frobNorm_sub_le q_f q_b
    dsimp [Q, S_sq]; linarith
  obtain ⟨hL_bg_le, hL_sq_lb⟩ := curved_bg_linear_curl_bounds u₁ u₂ u₃ u₄ hA hA_le1
    (hA_bdd _) (hA_bdd _) (hA_bdd _) (hA_bdd _) X₁ X₂ X₃ X₄
  have hcurl_eq : X₁ + X₂ - X₃ - X₄ = linPlaqCurl X p := rfl
  rw [hcurl_eq] at hL_sq_lb
  have hS_eq : frobNorm X₁ ^ 2 + frobNorm X₂ ^ 2 + frobNorm X₃ ^ 2 + frobNorm X₄ ^ 2 = S_sq := rfl
  rw [hS_eq] at hL_sq_lb
  rw [htot_eq, frobNorm_add_sq_eq Δ (L_bg + Q), frobNorm_add_sq_eq L_bg Q,
    frobInner_add_right Δ L_bg Q]
  have hdr_eq : bgPlaqLinearDrift L U_bg X p = frobInner Δ L_bg := rfl
  rw [hdr_eq]
  have hΔQ : |frobInner Δ Q| ≤ 5 * F_bg * S_sq := by
    calc |frobInner Δ Q| ≤ frobNorm Δ * frobNorm Q := abs_frobInner_le_frobNorm_mul _ _
      _ ≤ F_bg * (5 * S_sq) := mul_le_mul hΔ_le hQ_le (frobNorm_nonneg _) hF
      _ = 5 * F_bg * S_sq := by ring
  have hLQ : |frobInner L_bg Q| ≤ 60 * M₀ * S_sq := by
    have hD_le_4M : frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄ ≤ 4 * M₀ := by
      linarith [hX_bdd (y, μ), hX_bdd (shiftSite4D y μ, ν),
        hX_bdd (shiftSite4D y ν, μ), hX_bdd (y, ν)]
    have hL_12M : frobNorm L_bg ≤ 12 * M₀ := by linarith
    calc |frobInner L_bg Q| ≤ frobNorm L_bg * frobNorm Q := abs_frobInner_le_frobNorm_mul _ _
      _ ≤ (12 * M₀) * (5 * S_sq) := mul_le_mul hL_12M hQ_le (frobNorm_nonneg _) (by positivity)
      _ = 60 * M₀ * S_sq := by ring
  have hQ_nn : 0 ≤ frobNorm Q ^ 2 := sq_nonneg _
  have hS_nn : 0 ≤ S_sq := by dsimp [S_sq]; positivity
  have hL_sq_lb' : frobNorm (linPlaqCurl X p) ^ 2 - 64 * A_bg * S_sq ≤ frobNorm L_bg ^ 2 :=
    hL_sq_lb
  have h1 := (abs_le.mp hΔQ).1
  have h2 := (abs_le.mp hLQ).1
  have hFS := mul_nonneg hF hS_nn
  have hAS := mul_nonneg hA hS_nn
  have hMS := mul_nonneg hM₀ hS_nn
  linarith

private lemma sum_plaquette_four_link_norm_sq
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    (∑ p : Plaquette4D N,
      (frobNorm (X (p.1, p.2.1.1)) ^ 2 +
        frobNorm (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
        frobNorm (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
        frobNorm (X (p.1, p.2.1.2)) ^ 2)) =
      6 * ∑ e : Link4D N, frobNorm (X e) ^ 2 := by
  have hshift_sum : ∀ (μ ν : Fin 4),
      (∑ y : Site4D N, frobNorm (X (shiftSite4D y μ, ν)) ^ 2) =
        ∑ y : Site4D N, frobNorm (X (y, ν)) ^ 2 := by
    intro μ ν
    let sh : Site4D N ≃ Site4D N :=
      { toFun := fun y ↦ shiftSite4D y μ
        invFun := fun y ↦ Function.update y μ (y μ - 1)
        left_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp sh (fun y : Site4D N ↦ frobNorm (X (y, ν)) ^ 2)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D N,
        (frobNorm (X (y, pq.1.1)) ^ 2 +
          frobNorm (X (shiftSite4D y pq.1.1, pq.1.2)) ^ 2 +
          frobNorm (X (shiftSite4D y pq.1.2, pq.1.1)) ^ 2 +
          frobNorm (X (y, pq.1.2)) ^ 2)) =
      (∑ x : Site4D N, frobNorm (X (x, pq.1.1)) ^ 2) +
        (∑ x : Site4D N, frobNorm (X (x, pq.1.2)) ^ 2) +
        (∑ x : Site4D N, frobNorm (X (x, pq.1.1)) ^ 2) +
        (∑ x : Site4D N, frobNorm (X (x, pq.1.2)) ^ 2) := fun pq ↦ by
    simp only [Finset.sum_add_distrib, hshift_sum]
  rw [Finset.sum_congr rfl fun pq _ ↦ hinner pq]
  have h6 :
      (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ((∑ x : Site4D N, frobNorm (X (x, pq.1.1)) ^ 2) +
          (∑ x : Site4D N, frobNorm (X (x, pq.1.2)) ^ 2) +
          (∑ x : Site4D N, frobNorm (X (x, pq.1.1)) ^ 2) +
          (∑ x : Site4D N, frobNorm (X (x, pq.1.2)) ^ 2))) =
      6 * ∑ μ : Fin 4, ∑ x : Site4D N, frobNorm (X (x, μ)) ^ 2 := by
    rw [sum_ordered_pairs4 (fun q ↦
      (∑ x : Site4D N, frobNorm (X (x, q.1)) ^ 2) +
        (∑ x : Site4D N, frobNorm (X (x, q.2)) ^ 2) +
        (∑ x : Site4D N, frobNorm (X (x, q.1)) ^ 2) +
        (∑ x : Site4D N, frobNorm (X (x, q.2)) ^ 2))]
    simp only [Fin.sum_univ_four]
    ring
  rw [h6, Fintype.sum_prod_type, Finset.sum_comm]

/-- **CSHW3 (`stapledBlockKer_hessian_walsh_coercive` — MASTER COVARIANT-STAPLED HESSIAN WELD):**
    Around any unitary background `U_bg : Link4D Nf → carrierRange L` (`Nf μ = 2 * Nc μ`) with
    plaquette curvature deficit `‖U_{bg,p} - 1‖_F ≤ F_bg` and local cell link deviation
    `‖U_bg e - 1‖_F ≤ A_bg`, for every left-invariant fluctuation `X` (`‖X e‖_F ≤ M₀ ≤ 1 / 8`)
    in `InCovariantWalshFiber`, the background-subtracted `wilsonAction4D` + `stapledBlockKer`
    quadratic fluctuation action is bounded below by
      `β * totalLieWalshNormSq L X - 720 * β * (F_bg + A_bg + M₀) * ∑_e ‖X e‖_F^2`
    (with `(1 / 2) * (2 * totalLieWalshNormSq) = 1 * totalLieWalshNormSq` from `λ_min = 2`),
    while `stapledBlockKer` at `U₀ = expLinkCarrierRange L 1 X hX` simultaneously enforces the
    coarse wire well `(a / 2) * ∑_ℓ ‖Y_ℓ - linStapledAvg X ℓ‖_F^2` and integrates to `1` over
    `linkHaar4D (carrierRange L) Nc`. -/
theorem stapledBlockKer_hessian_walsh_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (U_bg : Link4D Nf → carrierRange L)
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hfiber : InCovariantWalshFiber L (Nc := Nc) X)
    {Y : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hY : ∀ ℓ, Y ℓ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {F_bg A_bg M₀ : ℝ} (hF : 0 ≤ F_bg) (hA : 0 ≤ A_bg) (hM₀ : 0 ≤ M₀)
    (hA_le1 : A_bg ≤ 1) (hM₀_le : M₀ ≤ 1 / 8)
    (hF_bdd : ∀ q : Plaquette4D Nf, frobNorm ((plaquetteHolonomy4D U_bg q).1.1 - 1) ≤ F_bg)
    (hA_bdd : ∀ e : Link4D Nf, frobNorm ((U_bg e).1.1 - 1) ≤ A_bg)
    (hX_bdd : ∀ e : Link4D Nf, frobNorm (X e) ≤ M₀)
    (hY_bdd : ∀ ℓ : Link4D Nc, frobNorm (Y ℓ) ≤ M₀) :
    let U := bgMulExpCarrierRange L U_bg X hX
    let U₀ := expLinkCarrierRange L 1 X hX
    let V : Link4D Nc → carrierRange L :=
      fun ℓ ↦ ⟨expUnitary (Y ℓ) (hY ℓ).1, lieTangent_exp_one_mem (hY ℓ)⟩
    let V_wire : Link4D Nc → carrierRange L :=
      fun ℓ ↦
        have hmem : linStapledAvg X ℓ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := by
          let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
          refine 𝔤.smul_mem _ (𝔤.sum_mem fun η _ ↦ 𝔤.sum_mem fun σ _ ↦ ?_)
          unfold linStapledPath linFwdTrans linLongTwoStep linCondStep
          have hc : ∀ (z : Site4D Nf) (ν : Fin 4) (b : Bool),
              (bif b then X (z, ν) else 0) ∈ 𝔤 := fun z ν b ↦ by
            cases b
            · exact 𝔤.zero_mem
            · exact hX (z, ν)
          exact 𝔤.sub_mem
            (𝔤.add_mem
              (𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (hc _ _ _) (hc _ _ _)) (hc _ _ _)) (hc _ _ _))
              (𝔤.add_mem (hX _) (hX _)))
            (𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (hc _ _ _) (hc _ _ _)) (hc _ _ _)) (hc _ _ _))
        ⟨expUnitary (linStapledAvg X ℓ) hmem.1, lieTangent_exp_one_mem hmem⟩
    (∫ V' : Link4D Nc → carrierRange L,
        stapledBlockKer (carrierRange L) (matrixPlaq L) a U V'
          ∂(linkHaar4D (carrierRange L) Nc) = 1) ∧
    (wilsonBoltzmann4D (matrixPlaq L) β U = Real.exp (wilsonAction4D (matrixPlaq L) β U)) ∧
    (β * totalLieWalshNormSq L (Nc := Nc) X -
        720 * β * (F_bg + A_bg + M₀) * (∑ e : Link4D Nf, frobNorm (X e) ^ 2) ≤
      (wilsonAction4D (matrixPlaq L) β U_bg - wilsonAction4D (matrixPlaq L) β U) -
        β * wilsonBgLinearDrift L U_bg X) ∧
    (10 * M₀ ≤ 1 / 8 →
      (a / 2) * (∑ ℓ : Link4D Nc, frobNorm (Y ℓ - linStapledAvg X ℓ) ^ 2) -
          (Fintype.card (Link4D Nc) : ℝ) * (6000 * a * (10 * M₀) ^ 3) ≤
        Real.log (stapledBlockKer (carrierRange L) (matrixPlaq L) a U₀ V_wire /
          stapledBlockKer (carrierRange L) (matrixPlaq L) a U₀ V)) := by
  intro U U₀ V V_wire
  have hs_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hmarkov := integral_stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) hs_cont a U
  obtain ⟨_, hwalsh_lb⟩ := covariant_walsh_fiber_curl_ge_two_normSq L hNf hX hfiber
  have hact_sum :
      (1 / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) -
          720 * (F_bg + A_bg + M₀) * (∑ e : Link4D Nf, frobNorm (X e) ^ 2) ≤
        (∑ p : Plaquette4D Nf,
          (matrixPlaq L (plaquetteHolonomy4D U_bg p) -
            matrixPlaq L (plaquetteHolonomy4D U p))) -
          wilsonBgLinearDrift L U_bg X := by
    have hsum_lb := Finset.sum_le_sum fun (p : Plaquette4D Nf) (_ : p ∈ Finset.univ) ↦
      single_plaq_curved_bg_hessian_lb L U_bg hX hF hA hM₀ hA_le1 hM₀_le
        hF_bdd hA_bdd hX_bdd p
    have hsum_lhs :
        (∑ p : Plaquette4D Nf,
          ((1 / 2 : ℝ) * frobNorm (linPlaqCurl X p) ^ 2 -
            120 * (F_bg + A_bg + M₀) *
              (frobNorm (X (p.1, p.2.1.1)) ^ 2 +
                frobNorm (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
                frobNorm (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
                frobNorm (X (p.1, p.2.1.2)) ^ 2))) =
        (1 / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) -
          720 * (F_bg + A_bg + M₀) * (∑ e : Link4D Nf, frobNorm (X e) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_plaquette_four_link_norm_sq X]
      ring
    have hsum_rhs :
        (∑ p : Plaquette4D Nf,
          ((matrixPlaq L (plaquetteHolonomy4D U_bg p) -
              matrixPlaq L (plaquetteHolonomy4D (bgMulExpCarrierRange L U_bg X hX) p)) -
            bgPlaqLinearDrift L U_bg X p)) =
        (∑ p : Plaquette4D Nf,
          (matrixPlaq L (plaquetteHolonomy4D U_bg p) -
            matrixPlaq L (plaquetteHolonomy4D U p))) -
          wilsonBgLinearDrift L U_bg X := by
      rw [Finset.sum_sub_distrib]
      rfl
    rw [hsum_lhs, hsum_rhs] at hsum_lb
    exact hsum_lb
  have hwilson_lb :
      β * totalLieWalshNormSq L (Nc := Nc) X -
          720 * β * (F_bg + A_bg + M₀) * (∑ e : Link4D Nf, frobNorm (X e) ^ 2) ≤
        (wilsonAction4D (matrixPlaq L) β U_bg - wilsonAction4D (matrixPlaq L) β U) -
          β * wilsonBgLinearDrift L U_bg X := by
    have h1 : β * totalLieWalshNormSq L (Nc := Nc) X ≤
        β * ((1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) := by
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hact_sum hβ
    have hw_diff :
        wilsonAction4D (matrixPlaq L) β U_bg - wilsonAction4D (matrixPlaq L) β U =
          β * ∑ p : Plaquette4D Nf,
            (matrixPlaq L (plaquetteHolonomy4D U_bg p) -
              matrixPlaq L (plaquetteHolonomy4D U p)) := by
      unfold wilsonAction4D
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hw_diff]
    linarith
  refine ⟨hmarkov, rfl, hwilson_lb, fun hM10 ↦ ?_⟩
  -- Product log ratio of `stapledBlockKer` across `ℓ : Link4D Nc`:
  have hprod_div :
      stapledBlockKer (carrierRange L) (matrixPlaq L) a U₀ V_wire /
        stapledBlockKer (carrierRange L) (matrixPlaq L) a U₀ V =
      ∏ ℓ : Link4D Nc,
        (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (V_wire ℓ) /
          stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (V ℓ)) := by
    unfold stapledBlockKer
    rw [Finset.prod_div_distrib]
  have hratio_pos : ∀ ℓ : Link4D Nc,
      0 < stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (V_wire ℓ) /
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (V ℓ) := fun ℓ ↦
    div_pos (stapledLinkKer_pos (carrierRange L) hs_cont a U₀ ℓ (V_wire ℓ))
      (stapledLinkKer_pos (carrierRange L) hs_cont a U₀ ℓ (V ℓ))
  rw [hprod_div, Real.log_prod fun ℓ _ ↦ (hratio_pos ℓ).ne']
  have hper_link : ∀ ℓ : Link4D Nc,
      (a / 2) * frobNorm (Y ℓ - linStapledAvg X ℓ) ^ 2 - 6000 * a * (10 * M₀) ^ 3 ≤
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (V_wire ℓ) /
          stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (V ℓ)) := by
    intro ℓ
    have havg_mem : linStapledAvg X ℓ ∈
        lieTangent (carrierRange L) (isClosed_carrierRange L) := by
      let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
      refine 𝔤.smul_mem _ (𝔤.sum_mem fun η _ ↦ 𝔤.sum_mem fun σ _ ↦ ?_)
      unfold linStapledPath linFwdTrans linLongTwoStep linCondStep
      have hc : ∀ (z : Site4D Nf) (ν : Fin 4) (b : Bool),
          (bif b then X (z, ν) else 0) ∈ 𝔤 := fun z ν b ↦ by
        cases b
        · exact 𝔤.zero_mem
        · exact hX (z, ν)
      exact 𝔤.sub_mem
        (𝔤.add_mem
          (𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (hc _ _ _) (hc _ _ _)) (hc _ _ _)) (hc _ _ _))
          (𝔤.add_mem (hX _) (hX _)))
        (𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (hc _ _ _) (hc _ _ _)) (hc _ _ _)) (hc _ _ _))
    have havg_le : frobNorm (linStapledAvg X ℓ) ≤ 10 * M₀ := by
      have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      unfold linStapledAvg
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      have hs : frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          linStapledPath X ℓ η σ) ≤ 192 * (10 * M₀) := by
        calc frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              linStapledPath X ℓ η σ)
            ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (linStapledPath X ℓ η σ) :=
              (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ frobNorm_sum_le _ _)
          _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 * M₀) :=
              Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
                (stapledPathHolonomy_bch_linear_approx L hX hM₀ hM₀_le hX_bdd ℓ η σ).2.2
          _ = 192 * (10 * M₀) := by
              simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
                nsmul_eq_mul]
              ring
      linarith
    have hX10 : ∀ e, frobNorm (X e) ≤ 10 * M₀ := fun e ↦ (hX_bdd e).trans (by linarith)
    have hY10 : frobNorm (Y ℓ) ≤ 10 * M₀ := (hY_bdd ℓ).trans (by linarith)
    have hb := stapledLinkKer_bch_quadratic_wire_weld L a hX havg_mem (hY ℓ)
      (by positivity) hM10 hX10 havg_le hY10 ℓ
    dsimp only at hb
    rw [sub_self, frobNorm_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg ha] at hb
    linarith [(abs_le.mp hb).1]
  have hsum := Finset.sum_le_sum fun (ℓ : Link4D Nc) (_ : ℓ ∈ Finset.univ) ↦ hper_link ℓ
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  linarith [hsum]

end

end Aperanton.CovariantStapledHessianWeld4D
