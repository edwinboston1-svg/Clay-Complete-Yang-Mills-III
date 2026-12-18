/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# A geometric hierarchy of cluster weights cut at a length that grows with the logarithm of the
# side: the patch potential, the tails on the two boxes, and the record of the weakened step

Namespace `Aperanton.TruncatedClusterPatchExponentiationAndUMSTDischarge4D`.

## What it proves
* `kpTailCutoffLogVol`, `kpTruncatedPatchPotential`,
  `kpTruncatedClusterSplit_uniform_patch_and_tail`.
  `K_*(M₀, A, ρ, ε) = max 2 ⌈log (16 M₀⁴ A / (ε (1 - ρ)) + 1) / (-log ρ)⌉` and
  `Φ_K P = ∑ k ∈ [1, K], w k P`. For `A ≥ 0`, `0 < ρ < 1`, `ε > 0`, `K_s ≥ K_*(M₀, A, ρ, ε)`,
  weights with `|w k P| ≤ A ρ ^ k` for `1 ≤ k ≤ K_s`, and tails with
  `|tail x U| ≤ ∑ k ∈ (K_s, K_max], A ρ ^ k` at every site of the half box and of the full box of
  the side `M₀`: `2 ≤ K_s`; `|Φ_{K_s} P| ≤ A ρ / (1 - ρ)` at every patch; the sum of the tails
  over the sites of the half box is at most `ε` in absolute value, and over the sites of the full
  box at most `2 ε`. The bound of the patch potential holds no factor of the side.
* `kpCutoffZero_volume_collapse_foil`. For `A > 0`, `ε > 0`: `8 M₀⁴ (A ρ) ≤ ε` forces
  `ρ ≤ ε / (8 A M₀⁴)` at every side `M₀ ≥ 1`; and for every `0 < ρ < 1` and every side,
  `16 M₀⁴ (A ρ ^ (K_* + 1) / (1 - ρ)) ≤ ε` with `K_* = K_*(M₀, A, ρ, ε)`.
* `exp_sub_one_abs_le_two_mul_abs`. `|exp u - 1| ≤ 2 |u|` for `|u| ≤ 1 / 2`.
* `umst4c_pureExponent_weakenedStepRecord_of_kpTail`,
  `umst4c_additive_wall_eliminated_by_truncated_patch`. FROM a side theory `S` that is the
  Wilson theory at `β_bare ≥ 0` blocked along a list of positive sharpnesses, positive on both
  boxes, whose densities at the side `M₀` are `z_half` and `z_half ^ 2` times the dressed weight
  at `(β_eff, c_rect)`, `|c_rect| ≤ C_rect`, of the patch action of `Φ_{K_s}` plus the sum of the
  tails, with continuous gauge invariant weights `|w k P| ≤ A ρ ^ k`, continuous tails under the
  bound above, and `K_s ≥ K_*(M₀, A, ρ, 1 / 2560)`:
  `WeakenedStepRecordAt G F K_s (A ρ / (1 - ρ)) C_rect (1 / 2560) 0 M₀ S β_eff`, the tails
  carried in the exponent. With `K_s ≥ K_*(M₀, A, ρ, 1 / 10240)`:
  `WeakenedStepRecordAt G F K_s (A ρ / (1 - ρ)) C_rect 0 (1 / 5120) M₀ S β_eff`, the tails
  carried as an additive term bounded in mean. Both hold at every `0 < ρ < 1`.
* `kpTruncatedPatch_mandatoryCover_exitTube_projection`. From a record of the second kind with
  `2 ≤ K_s` and `ExitWindowAt β_floor β_target β_eff`: a `CoupledL1SchurTheory` with the side
  theory `S`, the plaquette function of the carrier and the coupling `β_eff`, inside
  `MandatoryCoverWrappingExitTube G K_s (max |β_floor| |β_target|) C_rect (A ρ / (1 - ρ))`.
* `kpTruncatedPatch_hotWilson_exclusion`. There is `β_hot` such that for every bare coupling
  `β_bare > β_hot` the Wilson theory at `β_bare` has no record of the second kind at any `β` of
  the exit window.
* `kpTruncatedPatch_scoped_poincare_cold_bridge`. For positive `Z_dh`, `Z_df`,
  `Z_Sh = Z_dh + E_h`, `Z_Sf = Z_df + E_f` with `|E_h| ≤ η Z_dh`, `|E_f| ≤ 2 η Z_df`,
  `0 ≤ η ≤ 1 / 5120`, and `2 log Z_dh - log Z_df ≤ δ`: `Z_Sh > 0`, `Z_Sf > 0` and
  `2 log Z_Sh - log Z_Sf ≤ δ + 8 η`.
* `l3Line_twoLoop_sweetSpot_step_closure_4D`. For `c_1L > 0`, `β ≥ 1`, `|R_3L| ≤ c_1L / 4`, and
  `|c_2L| ≤ c_1L / 40` or `c_2L ≥ 0`: `c_1L / 2 ≤ β - (β - c_1L - c_2L / β + R_3L)`.
* `tcpe_su2_and_su3_anchor_and_candor`. At `M₀ = 2`, `A = 1`, `ρ = 1 / 2`, `ε = 1 / 10240`:
  `2 ≤ K_*`, the tail bound of the second item, and the exclusion of the sixth item for
  `SUNGroup 3` and `SUNGroup 2`.

## From which hypotheses
The fourth item takes the form of the densities of the blocked theory, the bound
`|w k P| ≤ A ρ ^ k` of the weights and the bound of the tails as hypotheses. It rests on root 595
(`UnimodalCoverAndWeakenedStepTransition4D`: `WeakenedStepRecordAt`, the exit tube, the
exclusion of the hot Wilson theory) and root 586 (`FaithfulQuarticHessianAndMandatoryCover4D`).

## Origin
A text of the working directory of 2026-11-24, folder
`STDLIB/build/aperanton/unb_builder_work/tcpe`. It is repaired at two proof steps; every
statement and every other proof is as found; its doc comments are cleared of references to
working notes, and this header is set to the statements.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D
open Aperanton.SUNCompactSimpleLieGroup4D

namespace Aperanton.TruncatedClusterPatchExponentiationAndUMSTDischarge4D

noncomputable section

/-! ## Section 1 (`TCPE1`). Truncated-Cluster Patch Exponentiation (`O(ln M₀)`) -/

section TCPE1ClusterSplit

/-- Explicit logarithmic cluster truncation cutoff
    `K_*(M₀, A, ρ, ε) = max 2 ⌈ln(16 M₀⁴ A / (ε (1 - ρ)) + 1) / (-ln ρ)⌉`,
    growing only as `O(ln M₀)` so every `k > K_*` tail beats the 4D volume `16 M₀⁴` for any
    fixed `M₀`-independent decay factor `ρ ∈ (0, 1)`. -/
def kpTailCutoffLogVol (M₀ : ℕ) (A ρ ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (Real.log (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) / (-Real.log ρ)))

/-- Site-anchored truncated local patch potential `Φ_{K_*}(P) = ∑_{k=1}^{K_*} w_k(P)`
    exponentiating all rough clusters of size `1 ≤ k ≤ K_*`. -/
def kpTruncatedPatchPotential {r₀ : ℕ} {G : Type*}
    (w : ℕ → (PatchLinkIdx r₀ → G) → ℝ) (K : ℕ) (P : PatchLinkIdx r₀ → G) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, w k P

private lemma geom_Icc_sum_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ρ ^ k ≤ ρ / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.Icc 1 n, ρ ^ k = ρ - ρ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h0 : Finset.Icc 1 0 = ∅ := by decide
      rw [h0]
      simp only [Finset.sum_empty, mul_zero, zero_add, pow_one, sub_self]
    | succ j ihj =>
      have hs : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn : j + 1 ∉ Finset.Icc 1 j := by simp only [Finset.mem_Icc]; omega
      rw [hs, Finset.sum_insert hn, mul_add, ihj, pow_succ]
      ring
  have hmul : (1 - ρ) * ∑ k ∈ Finset.Icc 1 K, ρ ^ k ≤ ρ := by
    rw [htel K]
    have hnn : 0 ≤ ρ ^ (K + 1) := pow_nonneg hρ0 _
    linarith
  exact (le_div_iff₀' h1m).mpr hmul

private lemma geom_Ioc_sum_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K K_max : ℕ) :
    ∑ k ∈ Finset.Ioc K K_max, ρ ^ k ≤ ρ ^ (K + 1) / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.Ioc K n, ρ ^ k ≤ ρ ^ (K + 1) := by
    intro n
    by_cases hKn : n ≤ K
    · have hempty : Finset.Ioc K n = ∅ := Finset.Ioc_eq_empty_of_le hKn
      rw [hempty, Finset.sum_empty, mul_zero]
      exact pow_nonneg hρ0 _
    · have hexact : ∀ d : ℕ,
          (1 - ρ) * ∑ k ∈ Finset.Ioc K (K + d), ρ ^ k = ρ ^ (K + 1) - ρ ^ (K + d + 1) := by
        intro d
        induction d with
        | zero =>
          simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self]
        | succ j ihj =>
          have hs : Finset.Ioc K (K + (j + 1)) = insert (K + j + 1) (Finset.Ioc K (K + j)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hn : K + j + 1 ∉ Finset.Ioc K (K + j) := by simp only [Finset.mem_Ioc]; omega
          have he : K + (j + 1) + 1 = (K + j + 1) + 1 := by omega
          rw [hs, Finset.sum_insert hn, mul_add, ihj, he, pow_succ]
          ring
      have hnd : n = K + (n - K) := by omega
      rw [hnd, hexact (n - K)]
      have hnn : 0 ≤ ρ ^ (K + (n - K) + 1) := pow_nonneg hρ0 _
      linarith
  exact (le_div_iff₀' h1m).mpr (htel K_max)

private lemma kpTailCutoffLogVol_pow_bound {M₀ : ℕ} {A ρ ε : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {K : ℕ} (hK : kpTailCutoffLogVol M₀ A ρ ε ≤ K) :
    16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K + 1) / (1 - ρ)) ≤ ε := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hK_ceil : Nat.ceil
      (Real.log (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) / (-Real.log ρ)) ≤ K :=
    (le_max_right _ _).trans hK
  have hK_real :
      Real.log (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) / (-Real.log ρ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hK_ceil)
  have hmul_log :
      Real.log (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) ≤ (K : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hneglog).mp hK_real
  have harg_pos : 0 < 16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1 := by positivity
  have hexp_le :
      (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) * ρ ^ K ≤ 1 := by
    have h1 := Real.exp_le_exp.mpr hmul_log
    rw [Real.exp_log harg_pos] at h1
    have hpow : ρ ^ K = Real.exp ((K : ℝ) * Real.log ρ) := by
      rw [Real.exp_nat_mul, Real.exp_log hρ0]
    have hinv : Real.exp ((K : ℝ) * (-Real.log ρ)) * Real.exp ((K : ℝ) * Real.log ρ) = 1 := by
      rw [← Real.exp_add]
      have h0 : (K : ℝ) * (-Real.log ρ) + (K : ℝ) * Real.log ρ = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hpow]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((K : ℝ) * Real.log ρ)).le
    rwa [hinv] at h2
  have hpow_step : ρ ^ (K + 1) ≤ ρ ^ K := by
    rw [pow_succ]
    have hnn : 0 ≤ ρ ^ K := pow_nonneg hρ0.le K
    nlinarith
  have hterm_le : (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ))) * ρ ^ K ≤ 1 := by
    have hnn : 0 ≤ ρ ^ K := pow_nonneg hρ0.le K
    rw [add_mul, one_mul] at hexp_le
    linarith
  have hstep1 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K + 1) / (1 - ρ)) ≤
      16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_step hA) h1m.le
  have hstep2 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) ≤ ε := by
    have hden : 0 < ε * (1 - ρ) := mul_pos hε h1m
    have hdiv1 : 16 * (M₀ : ℝ) ^ 4 * A * ρ ^ K / (ε * (1 - ρ)) ≤ 1 := by
      have heq1 : 16 * (M₀ : ℝ) ^ 4 * A * ρ ^ K / (ε * (1 - ρ)) =
          (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ))) * ρ ^ K := by ring
      linarith
    have hmul1 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K) ≤ ε * (1 - ρ) := by
      have h := (div_le_iff₀ hden).mp hdiv1
      linarith
    have hdiv2 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) ≤ ε :=
      (div_le_iff₀ h1m).mpr hmul1
    have heq2 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) =
        16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) := by ring
    linarith
  exact hstep1.trans hstep2

private lemma card_site4D_boxHalf (M₀ : ℕ) [NeZero M₀] :
    (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) = 8 * (M₀ : ℝ) ^ 4 := by
  have h0 : boxHalf4D M₀ 0 = M₀ := rfl
  have h1 : boxHalf4D M₀ 1 = 2 * M₀ := rfl
  have h2 : boxHalf4D M₀ 2 = 2 * M₀ := rfl
  have h3 : boxHalf4D M₀ 3 = 2 * M₀ := rfl
  rw [card_site4D, Fin.prod_univ_four, h0, h1, h2, h3]
  push_cast
  ring

private lemma card_site4D_boxFull (M₀ : ℕ) [NeZero M₀] :
    (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) = 16 * (M₀ : ℝ) ^ 4 := by
  have h0 : boxFull4D M₀ 0 = 2 * M₀ := rfl
  have h1 : boxFull4D M₀ 1 = 2 * M₀ := rfl
  have h2 : boxFull4D M₀ 2 = 2 * M₀ := rfl
  have h3 : boxFull4D M₀ 3 = 2 * M₀ := rfl
  rw [card_site4D, Fin.prod_univ_four, h0, h1, h2, h3]
  push_cast
  ring

/-- **TCPE1a (`kpTruncatedClusterSplit_uniform_patch_and_tail`):**
    For ANY geometric cluster hierarchy `|w_k| ≤ A * ρ ^ k` with `M₀`-independent
    `0 < ρ < 1` and `A ≥ 0`, truncating at `K_* ≥ kpTailCutoffLogVol M₀ A ρ ε` (`O(ln M₀)`)
    simultaneously gives:
    1. `2 ≤ K_*`;
    2. `M₀`-independent local patch sup-norm bound `|Φ_{K_*}(P)| ≤ A * ρ / (1 - ρ)`;
    3. Half-box tail bound `|∑_{x ∈ boxHalf4D M₀} tail_h x U| ≤ ε`;
    4. Full-box tail bound `|∑_{x ∈ boxFull4D M₀} tail_f x V| ≤ 2 * ε`. -/
theorem kpTruncatedClusterSplit_uniform_patch_and_tail {G : Type*} (M₀ : ℕ) [NeZero M₀]
    {A ρ ε : ℝ} (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {K_s K_max : ℕ} (hK : kpTailCutoffLogVol M₀ A ρ ε ≤ K_s)
    (w : ℕ → (PatchLinkIdx K_s → G) → ℝ)
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    (tail_h : Site4D (boxHalf4D M₀) → (Link4D (boxHalf4D M₀) → G) → ℝ)
    (tail_f : Site4D (boxFull4D M₀) → (Link4D (boxFull4D M₀) → G) → ℝ)
    (htail_h : ∀ x U, |tail_h x U| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k)
    (htail_f : ∀ x V, |tail_f x V| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k) :
    2 ≤ K_s ∧
    (∀ P : PatchLinkIdx K_s → G, |kpTruncatedPatchPotential w K_s P| ≤ A * ρ / (1 - ρ)) ∧
    (∀ U : Link4D (boxHalf4D M₀) → G, |∑ x : Site4D (boxHalf4D M₀), tail_h x U| ≤ ε) ∧
    (∀ V : Link4D (boxFull4D M₀) → G, |∑ x : Site4D (boxFull4D M₀), tail_f x V| ≤ 2 * ε) := by
  have h2 : 2 ≤ K_s := (le_max_left _ _).trans hK
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpatch : ∀ P : PatchLinkIdx K_s → G,
      |kpTruncatedPatchPotential w K_s P| ≤ A * ρ / (1 - ρ) := by
    intro P
    unfold kpTruncatedPatchPotential
    calc |∑ k ∈ Finset.Icc 1 K_s, w k P|
        ≤ ∑ k ∈ Finset.Icc 1 K_s, |w k P| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K_s, A * ρ ^ k := Finset.sum_le_sum fun k hk ↦ hw_bd k hk P
      _ = A * ∑ k ∈ Finset.Icc 1 K_s, ρ ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (ρ / (1 - ρ)) := mul_le_mul_of_nonneg_left (geom_Icc_sum_le hρ0.le hρ1 K_s) hA
      _ = A * ρ / (1 - ρ) := (mul_div_assoc A ρ (1 - ρ)).symm
  have htail_site : ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k ≤ A * ρ ^ (K_s + 1) / (1 - ρ) := by
    rw [← Finset.mul_sum]
    calc A * ∑ k ∈ Finset.Ioc K_s K_max, ρ ^ k
        ≤ A * (ρ ^ (K_s + 1) / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geom_Ioc_sum_le hρ0.le hρ1 K_s K_max) hA
      _ = A * ρ ^ (K_s + 1) / (1 - ρ) := (mul_div_assoc _ _ _).symm
  have hvol_bd := kpTailCutoffLogVol_pow_bound hA hρ0 hρ1 hε hK
  have htail_nn : 0 ≤ A * ρ ^ (K_s + 1) / (1 - ρ) := by positivity
  have hhalf : ∀ U : Link4D (boxHalf4D M₀) → G,
      |∑ x : Site4D (boxHalf4D M₀), tail_h x U| ≤ ε := by
    intro U
    calc |∑ x : Site4D (boxHalf4D M₀), tail_h x U|
        ≤ ∑ x : Site4D (boxHalf4D M₀), |tail_h x U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D (boxHalf4D M₀), (A * ρ ^ (K_s + 1) / (1 - ρ)) :=
          Finset.sum_le_sum fun x _ ↦ (htail_h x U).trans htail_site
      _ = 8 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site4D_boxHalf M₀]
      _ ≤ 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
          have hM4 : (0 : ℝ) ≤ (M₀ : ℝ) ^ 4 := by positivity
          nlinarith [mul_nonneg hM4 htail_nn]
      _ ≤ ε := hvol_bd
  have hfull : ∀ V : Link4D (boxFull4D M₀) → G,
      |∑ x : Site4D (boxFull4D M₀), tail_f x V| ≤ 2 * ε := by
    intro V
    calc |∑ x : Site4D (boxFull4D M₀), tail_f x V|
        ≤ ∑ x : Site4D (boxFull4D M₀), |tail_f x V| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D (boxFull4D M₀), (A * ρ ^ (K_s + 1) / (1 - ρ)) :=
          Finset.sum_le_sum fun x _ ↦ (htail_f x V).trans htail_site
      _ = 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site4D_boxFull M₀]
      _ ≤ ε := hvol_bd
      _ ≤ 2 * ε := by linarith
  exact ⟨h2, hpatch, hhalf, hfull⟩

/-- **TCPE1b (`kpCutoffZero_volume_collapse_foil`):**
    Proves the sharp dichotomy:
    1. With `K_* = 0` (putting `k = 1` rough cells directly into the global remainder `E`),
       `(8 M₀⁴) * (A * ρ) ≤ ε` forces `ρ ≤ ε / (8 A M₀⁴) → 0` (`~ 4 × 10⁻³⁴` at `M₀ ~ 2.6 × 10⁷`);
    2. With `K_* = kpTailCutoffLogVol M₀ A ρ ε = O(ln M₀)`, ANY fixed `M₀`-independent
       `ρ ∈ (0, 1)` satisfies `(16 M₀⁴) * (A * ρ ^ (K_* + 1) / (1 - ρ)) ≤ ε` for EVERY `M₀ ≥ 1`. -/
theorem kpCutoffZero_volume_collapse_foil {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    (∀ (M₀ : ℕ), 1 ≤ M₀ → ∀ ρ : ℝ, 8 * (M₀ : ℝ) ^ 4 * (A * ρ) ≤ ε →
      ρ ≤ ε / (8 * A * (M₀ : ℝ) ^ 4)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ M₀ : ℕ,
      16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (kpTailCutoffLogVol M₀ A ρ ε + 1) / (1 - ρ)) ≤ ε) := by
  constructor
  · intro M₀ hM₀ ρ hle
    have hMpos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < 8 * A * (M₀ : ℝ) ^ 4 := by positivity
    rw [le_div_iff₀ hden]
    linarith
  · intro ρ hρ0 hρ1 M₀
    exact kpTailCutoffLogVol_pow_bound hA.le hρ0 hρ1 hε le_rfl

end TCPE1ClusterSplit

/-! ## Section 2 (`TCPE2`). Direct `WeakenedStepRecordAt` & `CoupledL1SchurTheory` Discharge -/

section TCPE2UMSTDischarge

/-- **TCPE2a (`exp_sub_one_abs_le_two_mul_abs`):**
    Elementary linearization inequality `|exp u - 1| ≤ 2 * |u|` for all `|u| ≤ 1 / 2`. -/
theorem exp_sub_one_abs_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  rw [abs_le]
  have hlow : -2 * |u| ≤ Real.exp u - 1 := by
    have h1 := Real.add_one_le_exp u
    have h2 : -|u| ≤ u := neg_abs_le u
    linarith [abs_nonneg u]
  have hhi : Real.exp u - 1 ≤ 2 * |u| := by
    by_cases hu0 : u ≤ 0
    · have hexp1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
      linarith [abs_nonneg u]
    · have hupos : 0 < u := lt_of_not_ge hu0
      have hub : u ≤ 1 / 2 := by rwa [abs_of_pos hupos] at hu
      have h1mu_pos : 0 < 1 - u := by linarith
      have hneg := Real.add_one_le_exp (-u)
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith
      have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
        have hcancel : Real.exp u * Real.exp (-u) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [hcancel] at hmul
        rw [← one_div, le_div_iff₀ h1mu_pos]
        exact hmul
      have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
        have h2 : (1 - u) * (1 + 2 * u) ≥ 1 := by nlinarith
        have h3 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
          rw [inv_le_iff_one_le_mul₀' h1mu_pos]
          linarith
        linarith
      rw [abs_of_pos hupos]
      linarith
  exact ⟨by linarith, hhi⟩

private lemma isPatchGaugeInvariant_kpTruncatedPatchPotential {r₀ : ℕ} {G : Type*} [Group G]
    (w : ℕ → (PatchLinkIdx r₀ → G) → ℝ) (K : ℕ)
    (hw_gi : ∀ k ∈ Finset.Icc 1 K, IsPatchGaugeInvariant (w k)) :
    IsPatchGaugeInvariant (kpTruncatedPatchPotential w K) := by
  intro g P
  unfold kpTruncatedPatchPotential
  exact Finset.sum_congr rfl fun k hk ↦ hw_gi k hk g P

private lemma continuous_kpTruncatedPatchPotential {r₀ : ℕ} {G : Type*} [TopologicalSpace G]
    (w : ℕ → (PatchLinkIdx r₀ → G) → ℝ) (K : ℕ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K, Continuous (w k)) :
    Continuous (kpTruncatedPatchPotential w K) := by
  unfold kpTruncatedPatchPotential
  exact continuous_finsetSum _ fun k hk ↦ hw_cont k hk

private lemma dressedBoltzmann4D_add_tail {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β c_rect : ℝ) (K₁ K₂ : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    dressedBoltzmann4D s β c_rect (fun V ↦ K₁ V + K₂ V) U =
      dressedBoltzmann4D s β c_rect K₁ U * Real.exp (K₂ U) := by
  unfold dressedBoltzmann4D symanzikPolymerTilt
  rw [← add_assoc, Real.exp_add, ← mul_assoc]

/-- **TCPE2b (`umst4c_pureExponent_weakenedStepRecord_of_kpTail`):**
    Constructs an explicit `CoupledL1SchurTheory G K_* M₀` witness satisfying
    `WeakenedStepRecordAt G F K_* (A * ρ / (1 - ρ)) C_rect (1 / 2560) 0 M₀ S β` with
    **`E_lf = 0` (`η_l1 = 0`)** for ANY fixed `M₀`-independent `ρ ∈ (0, 1)` whenever the blocked
    weight equals `z_half * dressedBoltzmann4D ... (localPatchAction4D Φ_{K_*} + R_{>K_*})`. -/
theorem umst4c_pureExponent_weakenedStepRecord_of_kpTail
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {A ρ C_rect β_eff c_rect β_bare z_half : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCr : |c_rect| ≤ C_rect)
    (hβ_bare : 0 ≤ β_bare) (hz_pos : 0 < z_half)
    (sharpnesses : List ℝ) (hsharp_pos : ∀ a ∈ sharpnesses, 0 < a)
    (S : GradedBridgeReduction4D.SideTheory G)
    (hpush : S = GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare))
    (hside_pos : ∀ (M : ℕ) [NeZero M], (∀ U, 0 < (S M).half U) ∧ (∀ V, 0 < (S M).full V))
    {K_s K_max : ℕ} (hK : kpTailCutoffLogVol M₀ A ρ (1 / 2560) ≤ K_s)
    (w : ℕ → (PatchLinkIdx K_s → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_gi : ∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    (tail_h : Site4D (boxHalf4D M₀) → (Link4D (boxHalf4D M₀) → G) → ℝ)
    (tail_f : Site4D (boxFull4D M₀) → (Link4D (boxFull4D M₀) → G) → ℝ)
    (htail_h_cont : ∀ x, Continuous (tail_h x))
    (htail_f_cont : ∀ x, Continuous (tail_f x))
    (htail_h : ∀ x U, |tail_h x U| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k)
    (htail_f : ∀ x V, |tail_f x V| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k)
    (hdens_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      (S M₀).half U = z_half * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
        (fun U' ↦ localPatchAction4D (kpTruncatedPatchPotential w K_s) U' +
          ∑ x : Site4D (boxHalf4D M₀), tail_h x U') U)
    (hdens_f : ∀ V : Link4D (boxFull4D M₀) → G,
      (S M₀).full V = z_half ^ 2 * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
        (fun V' ↦ localPatchAction4D (kpTruncatedPatchPotential w K_s) V' +
          ∑ x : Site4D (boxFull4D M₀), tail_f x V') V) :
    WeakenedStepRecordAt G F K_s (A * ρ / (1 - ρ)) C_rect (1 / 2560) 0 M₀ S β_eff := by
  have ⟨h2, hpatch, hhalf, hfull⟩ := kpTruncatedClusterSplit_uniform_patch_and_tail
    M₀ hA hρ0 hρ1 (by norm_num : (0 : ℝ) < 1 / 2560) hK w hw_bd tail_h tail_f htail_h htail_f
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨h2, by positivity, (abs_nonneg _).trans hCr, by norm_num, le_rfl, ?_⟩
  refine ⟨{
    sideTheory := S
    β_eff := β_eff
    c_rect := c_rect
    Φ_loc := kpTruncatedPatchPotential w K_s
    hΦ_cont := continuous_kpTruncatedPatchPotential w K_s hw_cont
    hΦ_gi := isPatchGaugeInvariant_kpTruncatedPatchPotential w K_s hw_gi
    s_plaq := F.wilsonPlaq
    hs_cont := F.continuous_wilsonPlaq
    β_bare := β_bare
    hβ_bare := hβ_bare
    sharpnesses := sharpnesses
    hsharp_pos := hsharp_pos
    hpush := hpush
    hside_pos := hside_pos
    z_half := z_half
    hz_half_pos := hz_pos
    R_wrap_h := fun U ↦ ∑ x : Site4D (boxHalf4D M₀), tail_h x U
    R_wrap_f := fun V ↦ ∑ x : Site4D (boxFull4D M₀), tail_f x V
    E_lf_h := fun _ ↦ 0
    E_lf_f := fun _ ↦ 0
    hR_h_cont := continuous_finsetSum _ fun x _ ↦ htail_h_cont x
    hR_f_cont := continuous_finsetSum _ fun x _ ↦ htail_f_cont x
    hE_h_cont := continuous_const
    hE_f_cont := continuous_const
    hdensity_half := fun U ↦ by simp only [add_zero]; exact hdens_h U
    hdensity_full := fun V ↦ by simp only [add_zero]; exact hdens_f V },
    rfl, rfl, rfl, hCr, hpatch, hhalf, hfull, ?_, ?_⟩
  · simp only [abs_zero, integral_zero, zero_mul, le_refl]
  · simp only [abs_zero, integral_zero, mul_zero, zero_mul, le_refl]

/-- **TCPE2c (`umst4c_additive_wall_eliminated_by_truncated_patch`):**
    Constructs the linearized-additive `CoupledL1SchurTheory G K_* M₀` witness (`R_wrap = 0`)
    satisfying `WeakenedStepRecordAt G F K_* (A * ρ / (1 - ρ)) C_rect 0 (1 / 5120) M₀ S β_eff`
    for ANY fixed `M₀`-independent `ρ ∈ (0, 1)`: no condition makes `ρ` shrink with the volume. -/
theorem umst4c_additive_wall_eliminated_by_truncated_patch
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {A ρ C_rect β_eff c_rect β_bare z_half : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCr : |c_rect| ≤ C_rect)
    (hβ_bare : 0 ≤ β_bare) (hz_pos : 0 < z_half)
    (sharpnesses : List ℝ) (hsharp_pos : ∀ a ∈ sharpnesses, 0 < a)
    (S : GradedBridgeReduction4D.SideTheory G)
    (hpush : S = GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare))
    (hside_pos : ∀ (M : ℕ) [NeZero M], (∀ U, 0 < (S M).half U) ∧ (∀ V, 0 < (S M).full V))
    {K_s K_max : ℕ} (hK : kpTailCutoffLogVol M₀ A ρ (1 / 10240) ≤ K_s)
    (w : ℕ → (PatchLinkIdx K_s → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_gi : ∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    (tail_h : Site4D (boxHalf4D M₀) → (Link4D (boxHalf4D M₀) → G) → ℝ)
    (tail_f : Site4D (boxFull4D M₀) → (Link4D (boxFull4D M₀) → G) → ℝ)
    (htail_h_cont : ∀ x, Continuous (tail_h x))
    (htail_f_cont : ∀ x, Continuous (tail_f x))
    (htail_h : ∀ x U, |tail_h x U| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k)
    (htail_f : ∀ x V, |tail_f x V| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k)
    (hdens_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      (S M₀).half U = z_half * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
        (fun U' ↦ localPatchAction4D (kpTruncatedPatchPotential w K_s) U' +
          ∑ x : Site4D (boxHalf4D M₀), tail_h x U') U)
    (hdens_f : ∀ V : Link4D (boxFull4D M₀) → G,
      (S M₀).full V = z_half ^ 2 * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
        (fun V' ↦ localPatchAction4D (kpTruncatedPatchPotential w K_s) V' +
          ∑ x : Site4D (boxFull4D M₀), tail_f x V') V) :
    WeakenedStepRecordAt G F K_s (A * ρ / (1 - ρ)) C_rect 0 (1 / 5120) M₀ S β_eff := by
  have ⟨h2, hpatch, hhalf, hfull⟩ := kpTruncatedClusterSplit_uniform_patch_and_tail
    M₀ hA hρ0 hρ1 (by norm_num : (0 : ℝ) < 1 / 10240) hK w hw_bd tail_h tail_f htail_h htail_f
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  let Φ := kpTruncatedPatchPotential w K_s
  have hΦ_cont : Continuous Φ := continuous_kpTruncatedPatchPotential w K_s hw_cont
  let Rh : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ ∑ x : Site4D (boxHalf4D M₀), tail_h x U
  let Rf : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ ∑ x : Site4D (boxFull4D M₀), tail_f x V
  have hRh_cont : Continuous Rh := continuous_finsetSum _ fun x _ ↦ htail_h_cont x
  have hRf_cont : Continuous Rf := continuous_finsetSum _ fun x _ ↦ htail_f_cont x
  let Dh : (Link4D (boxHalf4D M₀) → G) → ℝ :=
    dressedBoltzmann4D F.wilsonPlaq β_eff c_rect (localPatchAction4D Φ)
  let Df : (Link4D (boxFull4D M₀) → G) → ℝ :=
    dressedBoltzmann4D F.wilsonPlaq β_eff c_rect (localPatchAction4D Φ)
  have hloc_h_cont : Continuous (localPatchAction4D (N := boxHalf4D M₀) Φ) :=
    continuous_localPatchAction4D hΦ_cont
  have hloc_f_cont : Continuous (localPatchAction4D (N := boxFull4D M₀) Φ) :=
    continuous_localPatchAction4D hΦ_cont
  have hDh_cont : Continuous Dh := by
    unfold Dh dressedBoltzmann4D symanzikPolymerTilt
    exact (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          hloc_h_cont))
  have hDf_cont : Continuous Df := by
    unfold Df dressedBoltzmann4D symanzikPolymerTilt
    exact (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          hloc_f_cont))
  have hDh_pos : ∀ U, 0 < Dh U := fun U ↦
    mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _)
  have hDf_pos : ∀ V, 0 < Df V := fun V ↦
    mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _)
  let Eh : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ z_half * Dh U * (Real.exp (Rh U) - 1)
  let Ef : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ z_half ^ 2 * Df V * (Real.exp (Rf V) - 1)
  refine ⟨h2, by positivity, (abs_nonneg _).trans hCr, le_rfl, by norm_num, ?_⟩
  refine ⟨{
    sideTheory := S
    β_eff := β_eff
    c_rect := c_rect
    Φ_loc := Φ
    hΦ_cont := hΦ_cont
    hΦ_gi := isPatchGaugeInvariant_kpTruncatedPatchPotential w K_s hw_gi
    s_plaq := F.wilsonPlaq
    hs_cont := F.continuous_wilsonPlaq
    β_bare := β_bare
    hβ_bare := hβ_bare
    sharpnesses := sharpnesses
    hsharp_pos := hsharp_pos
    hpush := hpush
    hside_pos := hside_pos
    z_half := z_half
    hz_half_pos := hz_pos
    R_wrap_h := fun _ ↦ 0
    R_wrap_f := fun _ ↦ 0
    E_lf_h := Eh
    E_lf_f := Ef
    hR_h_cont := continuous_const
    hR_f_cont := continuous_const
    hE_h_cont := (continuous_const.mul hDh_cont).mul
      ((Real.continuous_exp.comp hRh_cont).sub continuous_const)
    hE_f_cont := (continuous_const.mul hDf_cont).mul
      ((Real.continuous_exp.comp hRf_cont).sub continuous_const)
    hdensity_half := fun U ↦ by
      simp only [add_zero, Eh, Dh, Rh]
      rw [hdens_h U, dressedBoltzmann4D_add_tail]
      ring
    hdensity_full := fun V ↦ by
      simp only [add_zero, Ef, Df, Rf]
      rw [hdens_f V, dressedBoltzmann4D_add_tail]
      ring },
    rfl, rfl, rfl, hCr, hpatch,
    fun _ ↦ by simp only [abs_zero, le_refl],
    fun _ ↦ by simp only [abs_zero, mul_zero, le_refl], ?_, ?_⟩
  · have hpt : ∀ U : Link4D (boxHalf4D M₀) → G,
        |Eh U| ≤ (1 / 5120 : ℝ) * (z_half * Dh U) := by
      intro U
      have hRu : |Rh U| ≤ 1 / 10240 := hhalf U
      have hRu' : |Rh U| ≤ 1 / 2 := hRu.trans (by norm_num)
      have hexp := exp_sub_one_abs_le_two_mul_abs hRu'
      have hpos : 0 ≤ z_half * Dh U := mul_nonneg hz_pos.le (hDh_pos U).le
      have h1 : |Real.exp (Rh U) - 1| ≤ 1 / 5120 := by linarith
      calc |Eh U| = (z_half * Dh U) * |Real.exp (Rh U) - 1| := by
            simp only [Eh, abs_mul, abs_of_nonneg hpos]
        _ ≤ (z_half * Dh U) * (1 / 5120) := mul_le_mul_of_nonneg_left h1 hpos
        _ = (1 / 5120 : ℝ) * (z_half * Dh U) := mul_comm _ _
    have hintL : Integrable (fun U ↦ |Eh U|) (linkHaar4D G (boxHalf4D M₀)) :=
      integrable_continuous_linkHaar4D G
        (continuous_abs.comp ((continuous_const.mul hDh_cont).mul
          ((Real.continuous_exp.comp hRh_cont).sub continuous_const)))
    have hintR : Integrable (fun U ↦ (1 / 5120 : ℝ) * (z_half * Dh U))
        (linkHaar4D G (boxHalf4D M₀)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul (continuous_const.mul hDh_cont))
    have hmono := integral_mono hintL hintR hpt
    rw [integral_const_mul, integral_const_mul] at hmono
    simpa only [add_zero, dressedPartition4D, Dh] using hmono
  · have hpt : ∀ V : Link4D (boxFull4D M₀) → G,
        |Ef V| ≤ 2 * (1 / 5120 : ℝ) * (z_half ^ 2 * Df V) := by
      intro V
      have hRv : |Rf V| ≤ 2 * (1 / 10240) := hfull V
      have hRv' : |Rf V| ≤ 1 / 2 := hRv.trans (by norm_num)
      have hexp := exp_sub_one_abs_le_two_mul_abs hRv'
      have hpos : 0 ≤ z_half ^ 2 * Df V := mul_nonneg (sq_nonneg _) (hDf_pos V).le
      have h1 : |Real.exp (Rf V) - 1| ≤ 2 * (1 / 5120) := by linarith
      calc |Ef V| = (z_half ^ 2 * Df V) * |Real.exp (Rf V) - 1| := by
            simp only [Ef, abs_mul, abs_of_nonneg hpos]
        _ ≤ (z_half ^ 2 * Df V) * (2 * (1 / 5120)) := mul_le_mul_of_nonneg_left h1 hpos
        _ = 2 * (1 / 5120 : ℝ) * (z_half ^ 2 * Df V) := mul_comm _ _
    have hintL : Integrable (fun V ↦ |Ef V|) (linkHaar4D G (boxFull4D M₀)) :=
      integrable_continuous_linkHaar4D G
        (continuous_abs.comp ((continuous_const.mul hDf_cont).mul
          ((Real.continuous_exp.comp hRf_cont).sub continuous_const)))
    have hintR : Integrable (fun V ↦ 2 * (1 / 5120 : ℝ) * (z_half ^ 2 * Df V))
        (linkHaar4D G (boxFull4D M₀)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul (continuous_const.mul hDf_cont))
    have hmono := integral_mono hintL hintR hpt
    rw [integral_const_mul, integral_const_mul] at hmono
    simpa only [add_zero, dressedPartition4D, Df] using hmono

end TCPE2UMSTDischarge

/-! ## Section 3 (`TCPE3`). Exit-Tube Projection, Hot Guard, & Scoped Interface -/

section TCPE3ExitTubeAndScoped

/-- **TCPE3a (`kpTruncatedPatch_mandatoryCover_exitTube_projection`):**
    Projects ANY `TCPE2c` truncated-cluster `WeakenedStepRecordAt` witness inside `ExitWindowAt`
    directly into `MandatoryCoverWrappingExitTube` at `M₀`-independent patch ceiling
    `B_Φ = A * ρ / (1 - ρ)` via `UMST3c`. -/
theorem kpTruncatedPatch_mandatoryCover_exitTube_projection
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {A ρ C_rect β_floor β_target β_eff : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCr : 0 ≤ C_rect)
    {K_s : ℕ} (hK2 : 2 ≤ K_s)
    (S : GradedBridgeReduction4D.SideTheory G)
    (hrec : WeakenedStepRecordAt G F K_s (A * ρ / (1 - ρ)) C_rect 0 (1 / 5120) M₀ S β_eff)
    (hwin : ExitWindowAt β_floor β_target β_eff) :
    ∃ T : CoupledL1SchurTheory G K_s M₀,
      T.sideTheory = S ∧ T.s_plaq = F.wilsonPlaq ∧ T.β_eff = β_eff ∧
      MandatoryCoverWrappingExitTube G K_s (max |β_floor| |β_target|) C_rect
        (A * ρ / (1 - ρ)) T := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hBΦ : 0 ≤ A * ρ / (1 - ρ) := by positivity
  exact (weakenedStepRecord_base_and_tube_projection G F hK2 hBΦ hCr (le_refl (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 5120) M₀).2.1
    (by norm_num) le_rfl S β_eff hrec hwin

/-- **TCPE3b (`kpTruncatedPatch_hotWilson_exclusion`):**
    `ColdClassHotWilsonGuard4D` exclusion for the `K_*(M₀)` truncated-patch class:
    all sufficiently hot bare Wilson theories `β_bare > β_hot` are strictly excluded from admitting
    any `ExitWindowAt ∧ WeakenedStepRecordAt` witness at `B_Φ = A * ρ / (1 - ρ)`. -/
theorem kpTruncatedPatch_hotWilson_exclusion
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {A ρ C_rect β_floor β_target : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCr : 0 ≤ C_rect)
    {K_s : ℕ} (hK2 : 2 ≤ K_s) :
    ∃ β_hot : ℝ, ∀ β_bare : ℝ, β_hot < β_bare → 0 ≤ β_bare →
      ¬ ∃ β : ℝ, ExitWindowAt β_floor β_target β ∧
        WeakenedStepRecordAt G F K_s (A * ρ / (1 - ρ)) C_rect 0 (1 / 5120) M₀
          (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare) β := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hBΦ : 0 ≤ A * ρ / (1 - ρ) := by positivity
  exact (weakenedStepRecord_base_and_tube_projection G F hK2 hBΦ hCr (le_refl (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 5120) M₀).2.2 (by norm_num) le_rfl

/-- **TCPE3c (`kpTruncatedPatch_scoped_poincare_cold_bridge`):**
    Transfers a swap-defect coldness bound from the CONCRETE truncated-cluster dressed partition
    functions (`Z_h`, `Z_f` at the realized `Φ_{K_*}` alone — NEVER quantifying over the whole
    `B_Φ`-ball!) directly to the blocked side theory `S` via the `η_l1 ≤ 1 / 5120` `L¹` control:
    `2 log Z_S(M₀, half) - log Z_S(M₀, full) ≤ δ_cold + 8 * η_l1`. -/
theorem kpTruncatedPatch_scoped_poincare_cold_bridge
    {Z_Sh Z_Sf Z_dh Z_df E_h E_f η_l1 : ℝ}
    (hZdh : 0 < Z_dh) (hZdf : 0 < Z_df)
    (hη_nn : 0 ≤ η_l1) (hη_le : η_l1 ≤ 1 / 5120)
    (hSh : Z_Sh = Z_dh + E_h) (hSf : Z_Sf = Z_df + E_f)
    (hEh : |E_h| ≤ η_l1 * Z_dh) (hEf : |E_f| ≤ 2 * η_l1 * Z_df)
    {δ_cold : ℝ} (hcold : 2 * Real.log Z_dh - Real.log Z_df ≤ δ_cold) :
    0 < Z_Sh ∧ 0 < Z_Sf ∧
      2 * Real.log Z_Sh - Real.log Z_Sf ≤ δ_cold + 8 * η_l1 := by
  have hrel_h : |E_h / Z_dh| ≤ η_l1 := by
    rw [abs_div, abs_of_pos hZdh, div_le_iff₀ hZdh]
    exact hEh
  have hrel_f : |E_f / Z_df| ≤ 2 * η_l1 := by
    rw [abs_div, abs_of_pos hZdf, div_le_iff₀ hZdf]
    exact hEf
  have hSh_pos : 0 < Z_Sh := by
    rw [hSh]; have := (abs_le.mp hEh).1; nlinarith
  have hSf_pos : 0 < Z_Sf := by
    rw [hSf]; have := (abs_le.mp hEf).1; nlinarith
  have hlog_upper : ∀ x : ℝ, -1 < x → Real.log (1 + x) ≤ x := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
    linarith
  have hlog_lower : ∀ x : ℝ, |x| ≤ 1 / 2 → -2 * |x| ≤ Real.log (1 + x) := by
    intro x hx
    have hxa := (abs_le.mp hx).1
    have h1x : 0 < 1 + x := by linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at h1
    have hinv : (1 + x)⁻¹ - 1 ≤ 2 * |x| := by
      have hmul : 1 ≤ (1 + x) * (1 + 2 * |x|) := by
        have hpx : 0 ≤ |x| + x := by linarith [neg_abs_le x]
        have h12 : 0 ≤ 1 + 2 * x := by linarith
        have hprod : 0 ≤ |x| * (1 + 2 * x) := mul_nonneg (abs_nonneg x) h12
        linarith [show (1 + x) * (1 + 2 * |x|) = 1 + (|x| + x) + |x| * (1 + 2 * x) by ring]
      have hle : (1 + x)⁻¹ ≤ 1 + 2 * |x| := (inv_le_iff_one_le_mul₀' h1x).mpr hmul
      linarith
    linarith
  have hSh_eq : Real.log Z_Sh = Real.log Z_dh + Real.log (1 + E_h / Z_dh) := by
    have hmul : Z_Sh = Z_dh * (1 + E_h / Z_dh) := by
      rw [hSh, mul_add, mul_one, mul_div_cancel₀ _ hZdh.ne']
    have h1pos : 0 < 1 + E_h / Z_dh := by linarith [(abs_le.mp hrel_h).1]
    rw [hmul, Real.log_mul hZdh.ne' h1pos.ne']
  have hSf_eq : Real.log Z_Sf = Real.log Z_df + Real.log (1 + E_f / Z_df) := by
    have hmul : Z_Sf = Z_df * (1 + E_f / Z_df) := by
      rw [hSf, mul_add, mul_one, mul_div_cancel₀ _ hZdf.ne']
    have h1pos : 0 < 1 + E_f / Z_df := by linarith [(abs_le.mp hrel_f).1]
    rw [hmul, Real.log_mul hZdf.ne' h1pos.ne']
  have hlog_h_le : Real.log (1 + E_h / Z_dh) ≤ η_l1 :=
    (hlog_upper _ (by linarith [(abs_le.mp hrel_h).1])).trans ((le_abs_self _).trans hrel_h)
  have hlog_f_ge : -(4 * η_l1) ≤ Real.log (1 + E_f / Z_df) := by
    have h1 := hlog_lower (E_f / Z_df) (hrel_f.trans (by linarith))
    linarith
  refine ⟨hSh_pos, hSf_pos, ?_⟩
  rw [hSh_eq, hSf_eq]
  linarith

end TCPE3ExitTubeAndScoped

/-! ## Section 4 (`TCPE4`). `κ_*` Sweet-Spot Closure & `SU(3)` / `SU(2)` Anchor -/

section TCPE4SweetSpotAndAnchor

/-- **TCPE4a (`l3Line_twoLoop_sweetSpot_step_closure_4D`):**
    For the `L = 3 K_line` effective coupling map `β' = β - c_1L - c_2L / β + R_3L`, whenever
    `0 < c_1L`, `1 ≤ β`, `|R_3L| ≤ c_1L / 4`, and EITHER:
    - `|c_2L| ≤ c_1L / 40` (`κ ∈ [6.0, 6.8]`, the 2-loop zero-crossing sweet spot), OR
    - `0 ≤ c_2L` (`κ ≥ 8.0`, where the complete 2-loop term reinforces the 1-loop descent
      `-c_1L - c_2L / β ≤ -c_1L`),
    the effective coupling strictly decreases by at least `(1 / 2) * c_1L > 0`:
      `(1 / 2) * c_1L ≤ β - (β - c_1L - c_2L / β + R_3L)`. -/
theorem l3Line_twoLoop_sweetSpot_step_closure_4D {β c_1L c_2L R_3L : ℝ}
    (hc1 : 0 < c_1L) (hβ1 : 1 ≤ β) (hR3 : |R_3L| ≤ c_1L / 4)
    (hc2 : |c_2L| ≤ c_1L / 40 ∨ 0 ≤ c_2L) :
    (1 / 2) * c_1L ≤ β - (β - c_1L - c_2L / β + R_3L) := by
  have hβ_pos : 0 < β := by linarith
  have hR_le : R_3L ≤ c_1L / 4 := (le_abs_self _).trans hR3
  rcases hc2 with hsweet | hreinf
  · have hdiv : |c_2L / β| ≤ c_1L / 40 := by
      rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
      have h1 : |c_2L| ≤ (c_1L / 40) * 1 := by linarith
      have h2 : (c_1L / 40) * 1 ≤ (c_1L / 40) * β :=
        mul_le_mul_of_nonneg_left hβ1 (by positivity)
      exact h1.trans h2
    have hlow : -(c_1L / 40) ≤ c_2L / β := (abs_le.mp hdiv).1
    linarith
  · have hdiv_nn : 0 ≤ c_2L / β := div_nonneg hreinf hβ_pos.le
    linarith

/-- **TCPE4b (`tcpe_su2_and_su3_anchor_and_candor`):**
    Simultaneous anchor with no hypothesis on `SU(3)` (`SUNGroup 3`) and `SU(2)`
    (`SUNGroup 2`) at `M₀ = 2`, `A = 1`, `ρ = 1 / 2`, certifying BOTH `TCPE1`'s `O(ln M₀)` cutoff
    discharge and `TCPE3b`'s hot bare-Wilson exclusion for both `SU(3)` and `SU(2)`. -/
theorem tcpe_su2_and_su3_anchor_and_candor (β_floor β_target : ℝ) :
    let K3 : ℕ := kpTailCutoffLogVol 2 1 (1 / 2) (1 / 10240)
    2 ≤ K3 ∧
    16 * (2 : ℝ) ^ 4 * (1 * (1 / 2 : ℝ) ^ (K3 + 1) / (1 - (1 / 2 : ℝ))) ≤ 1 / 10240 ∧
    (∃ β_hot : ℝ, ∀ β_bare : ℝ, β_hot < β_bare → 0 ≤ β_bare →
      ¬ ∃ β : ℝ, ExitWindowAt β_floor β_target β ∧
        WeakenedStepRecordAt (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
          K3 (1 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) 1 0 (1 / 5120) 2
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).continuous_wilsonPlaq β_bare) β) ∧
    (∃ β_hot : ℝ, ∀ β_bare : ℝ, β_hot < β_bare → 0 ≤ β_bare →
      ¬ ∃ β : ℝ, ExitWindowAt β_floor β_target β ∧
        WeakenedStepRecordAt (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl)
          K3 (1 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) 1 0 (1 / 5120) 2
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 2)
            (sunFaithfulGaugeCarrier 2 le_rfl).continuous_wilsonPlaq β_bare) β) := by
  intro K3
  have h2 : 2 ≤ K3 := le_max_left _ _
  have htail := kpTailCutoffLogVol_pow_bound (M₀ := 2) (A := 1) (ρ := 1 / 2) (ε := 1 / 10240)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (le_refl K3)
  have hsu3 := kpTruncatedPatch_hotWilson_exclusion (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) 2
    (A := 1) (ρ := 1 / 2) (C_rect := 1) (β_floor := β_floor) (β_target := β_target)
    zero_le_one (by norm_num) (by norm_num) zero_le_one h2
  have hsu2 := kpTruncatedPatch_hotWilson_exclusion (SUNGroup 2)
    (sunFaithfulGaugeCarrier 2 le_rfl) 2
    (A := 1) (ρ := 1 / 2) (C_rect := 1) (β_floor := β_floor) (β_target := β_target)
    zero_le_one (by norm_num) (by norm_num) zero_le_one h2
  exact ⟨h2, htail, hsu3, hsu2⟩

end TCPE4SweetSpotAndAnchor

end

end Aperanton.TruncatedClusterPatchExponentiationAndUMSTDischarge4D
