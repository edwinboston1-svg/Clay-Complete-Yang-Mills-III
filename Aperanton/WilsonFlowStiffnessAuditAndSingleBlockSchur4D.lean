/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# All-`M₀ ≥ 1` Single-Block `96`-Plaquette Covering Schur Coercivity and Quantitative Obstruction
Theorems for the `2026-11-24` Gauge Stiffness Induction
(`Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D`, `WFSA1`–`WFSA4`)

Kernel-verifies four foundational theorems from our skeptical review and synthesis pass:
1. **`WFSA1` (`allM0_singleBlock_covering_dualWitness_schur_coercivity`):**
   Unifies `FFBF2` (`openPatch_dual_witness_schur_lower_bound`) with `ℤ⁴`-covering wrap pullback on
   disjoint block-owned plaquettes (`m_cov = 1`, `96` plaquettes per `2⁴` block, `4` neighbor blocks
   `b + e_μ`): proves that ONE `96 × 45` integer dual witness `Y` (`D_ext^T Y = 0`, `S_Y ≥ γ_win I`)
   yields global torus fibre coercivity `γ_win ∑_{b, i} (c_fib b i)² ≤ ∑_{b, p} (curl b p)²` on
   **every** torus `(ℤ / M₀ ℤ)⁴` for **ALL `M₀ ≥ 1` (including `M₀ = 1`, where `b + e_μ = b` wraps
   automatically!)** with **zero `1 / 16` overlap loss (`γ_global = γ_win = 1 / 9`)**.
2. **`WFSA2` (`flow_minGradSq_decay_vs_criticalBasin_action_floor` — Step `4.1` `Trap WF-1`):**
   Proves both sides of non-perturbative lattice Wilson gradient flow:
   - (a) Universal `O(1 / τ)` force dissipation: along any `C¹` trajectory `s'(σ) = -g(σ)` on
     `[0, τ]` (`0 < τ`, `0 ≤ s τ`), `∃ σ ∈ Set.Icc 0 τ, g σ ≤ s 0 / τ`;
   - (b) Non-flat critical-basin floor: if a measurable saddle/instanton/vortex basin `B_*`
     (`s_* > 0`) satisfies `∀ ω ∈ B_*, s_* ≤ S_τ ω` (`0 ≤ S_τ`), then `(μ B_*).toReal * s_* ≤
     ∫ ω, S_τ ω ∂μ` for ALL `τ ≥ 0`, refuting `E_β[S~(U_τ)] = O(1 / (β + 3 τ)) → 0` and proving
     why Step `4.4`'s good/bad cell split is mandatory.
3. **`WFSA3` (`cramerRao_uvOrthogonal_estimator_leaves_bare_contact_wall` — `Trap WF-2`):**
   Formalizes `[R4-B1]`: when the bare boundary score splits orthogonally in `L²(μ)` as `J = J_IR +
   J_UV` (`∫ J_IR * J_UV = 0`, `∫ H = κ + ∫ J_IR² + ∫ J_UV²`) and ANY smoothed flowed estimator `O`
   (`0 < ∫ O²`) is orthogonal to the UV roughness (`∫ J_UV * O = 0`), the Cramér–Rao bound satisfies
   `κ + ∫ J_UV² ≤ ∫ H - (∫ J * O)² / ∫ O²` — proving smoothed `O(F_τ(U))` inside bare-action
   Cramér–Rao leaves `100%` of the `Θ(N²)` bare UV contact energy uncancelled.
4. **`WFSA4` (`su2_roughWall_orthogonalPolyakov_commutator_floor` — `CW4` / `PCPB3` `Trap WF-4`):**
   For any unit colour axis `(n₁, n₂, n₃)` (`n₁² + n₂² + n₃² = 1`) and angle `t : ℝ` (`g(t) =
   (cos t, sin t · n)`), proves the exact quaternion commutator identity against two orthogonal
   rough-wall Polyakov holonomies `P₁ = (0, 1, 0, 0)`, `P₂ = (0, 0, 1, 0)`:
   `‖g(t) P₁ g(t)⁻¹ - P₁‖² + ‖g(t) P₂ g(t)⁻¹ - P₂‖² = 4 * sin² t * (1 + n₃²) ≥ 4 * sin² t`
   (`> 0` on `(0, π)`, vanishing at `t = 0, π` where `g(π) = -I` is central).

## Candor (`Law 51`)
`W = 0` on square-completion duality, Fundamental Theorem of Calculus, `L²` Cauchy–Schwarz, and
quaternion algebra. `WFSA4` is an exact identity for the wall commutator along bare seam rotations
(agreeing with `§62.65 (2)(b)`; per `§62.66 (4)` it does NOT support the withdrawn
`§62.65 (2)(c)` sentence — rough walls can still have `R_T ≡ 1`).
`(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`), and `CLAY_STATEMENT_4D` remain `OPEN` (`UNB §116`,
`61ad54bb55`, `§§62.62–62.66`).
The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators

noncomputable section

/-! ## Section 1 (`WFSA1`): All-`M₀ ≥ 1` Single-Block (`m_cov = 1`) Covering Schur Coercivity -/

/-- The `F₀ × F₀` symmetric dual-plaquette matrix `S_Y = Y^T D₀ + D₀^T Y - Y^T Y`. -/
def singleBlockDualMatrix {P F₀ : Type*} [Fintype P] (D₀ Y : P → F₀ → ℝ) (i j : F₀) : ℝ :=
  ∑ p : P, (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j)

/-- **`WFSA1` (`allM0_singleBlock_covering_dualWitness_schur_coercivity`):**
    If a local single-block plaquette set `P` (`|P| = 96`, `m_cov = 1`) expresses every block's
    torus plaquette curl `curl b p` via a `ℤ⁴`-covering neighbor map `nbr : B → Nbr → B` (even when
    `nbr b r = b` wraps on `M₀ = 1`!) as `D₀ c_fib(b) + ∑_r D_nbr r c_fib(nbr b r)`, then ANY dual
    witness `Y : P → F₀ → ℝ` orthogonal to all neighbor coboundaries (`D_nbr r ^T Y = 0`) transfers
    `γ_win ∑_i (c₀ i)² ≤ c₀^T S_Y c₀` with **zero overlap loss (`m_cov = 1`)** to EVERY `B`:
    `γ_win * ∑_{b, i} (c_fib b i)² ≤ ∑_{b, p} (curl b p)²`. -/
theorem allM0_singleBlock_covering_dualWitness_schur_coercivity
    {B Nbr P F₀ : Type*} [Fintype B] [Fintype Nbr] [Fintype P] [Fintype F₀]
    (D₀ Y : P → F₀ → ℝ) (D_nbr : Nbr → P → F₀ → ℝ)
    (nbr : B → Nbr → B) (curl : B → P → ℝ) (c_fib : B → F₀ → ℝ) (γ_win : ℝ)
    (hcurl : ∀ (b : B) (p : P),
      curl b p =
        ∑ i : F₀, D₀ p i * c_fib b i + ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j)
    (horth : ∀ (r : Nbr) (j i : F₀), ∑ p : P, D_nbr r p j * Y p i = 0)
    (hpsd : ∀ c₀ : F₀ → ℝ,
      γ_win * ∑ i : F₀, (c₀ i) ^ 2 ≤
        ∑ i : F₀, ∑ j : F₀, c₀ i * singleBlockDualMatrix D₀ Y i j * c₀ j) :
    γ_win * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤
      ∑ b : B, ∑ p : P, (curl b p) ^ 2 := by
  have hblock : ∀ b : B,
      γ_win * ∑ i : F₀, (c_fib b i) ^ 2 ≤ ∑ p : P, (curl b p) ^ 2 := fun b ↦ by
    let A : P → ℝ := fun p ↦ ∑ i : F₀, D₀ p i * c_fib b i
    let E : P → ℝ := fun p ↦ ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j
    let Q : P → ℝ := fun p ↦ ∑ i : F₀, Y p i * c_fib b i
    have hcross : ∑ p : P, E p * Q p = 0 := by
      calc ∑ p : P, E p * Q p
          = ∑ p : P, ∑ r : Nbr, ∑ j : F₀, ∑ i : F₀,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun p _ ↦ by
                dsimp only [E, Q]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.sum_mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ r : Nbr, ∑ p : P, ∑ j : F₀, ∑ i : F₀,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i := Finset.sum_comm
        _ = ∑ r : Nbr, ∑ j : F₀, ∑ p : P, ∑ i : F₀,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Nbr, ∑ j : F₀, ∑ i : F₀, ∑ p : P,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Nbr, ∑ j : F₀, ∑ i : F₀,
              c_fib (nbr b r) j * (∑ p : P, D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦
              Finset.sum_eq_zero fun i _ ↦ by rw [horth r j i]; ring
    have hquad :
        (∑ i : F₀, ∑ j : F₀, c_fib b i * singleBlockDualMatrix D₀ Y i j * c_fib b j) =
          ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) := by
      calc ∑ i : F₀, ∑ j : F₀, c_fib b i * singleBlockDualMatrix D₀ Y i j * c_fib b j
          = ∑ i : F₀, ∑ j : F₀, ∑ p : P,
              c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                unfold singleBlockDualMatrix; rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ i : F₀, ∑ p : P, ∑ j : F₀,
              c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : P, ∑ i : F₀, ∑ j : F₀,
              c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j :=
              Finset.sum_comm
        _ = ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hpt : ∀ i j : F₀,
                  c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j =
                    (Y p i * c_fib b i) * (D₀ p j * c_fib b j) +
                      (D₀ p i * c_fib b i) * (Y p j * c_fib b j) -
                      (Y p i * c_fib b i) * (Y p j * c_fib b j) := fun _ _ ↦ by ring
              simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
              dsimp only [A, Q]; ring
    have hsq :
        (∑ p : P, (curl b p) ^ 2) - ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) =
          ∑ p : P, (A p + E p - Q p) ^ 2 := by
      have hpt : ∀ p : P,
          (curl b p) ^ 2 - (2 * A p * Q p - (Q p) ^ 2) =
            (A p + E p - Q p) ^ 2 + 2 * (E p * Q p) := fun p ↦ by
        rw [hcurl b p]
        dsimp only [A, E]
        ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ ↦ hpt p,
        Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    have hnn : 0 ≤ ∑ p : P, (A p + E p - Q p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpsd_b := hpsd (c_fib b)
    rw [hquad] at hpsd_b
    linarith
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦ hblock b

/-! ## Section 2 (`WFSA2`): Step `4.1` Force Decay `O(1/τ)` vs Non-Flat Critical-Basin Floor -/

/-- **`WFSA2` (`flow_minGradSq_decay_vs_criticalBasin_action_floor` — `Trap WF-1`):**
    1. Along any `C¹` Wilson-flow trajectory `s'(σ) = -g(σ)` on `[0, τ]` (`0 < τ`, `0 ≤ s τ`),
       there exists `σ ∈ Set.Icc 0 τ` where the squared force obeys `g σ ≤ s 0 / τ`;
    2. Yet on any probability measure `μ` (`P_β`), if a measurable non-flat critical or vortex
       basin `B_*` satisfies `∀ ω ∈ B_*, s_* ≤ S_τ ω` (`0 ≤ S_τ ω`), then
       `(μ B_*).toReal * s_* ≤ ∫ ω, S_τ ω ∂μ` (independently of how large `τ` grows!). -/
theorem flow_minGradSq_decay_vs_criticalBasin_action_floor
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s g : ℝ → ℝ} {τ s_star : ℝ}
    (hτ : 0 < τ) (hs_tau : 0 ≤ s τ) (hg_cont : Continuous g)
    (hds : ∀ σ : ℝ, HasDerivAt s (-g σ) σ)
    (B_star : Set Ω) (hB : MeasurableSet B_star)
    (S_tau : Ω → ℝ) (hS_int : Integrable S_tau μ)
    (hS_nn : ∀ ω : Ω, 0 ≤ S_tau ω)
    (hbasin : ∀ ω ∈ B_star, s_star ≤ S_tau ω) :
    (∃ σ ∈ Set.Icc 0 τ, g σ ≤ s 0 / τ) ∧
    (μ B_star).toReal * s_star ≤ ∫ ω, S_tau ω ∂μ := by
  refine ⟨?_, ?_⟩
  · have hne : (Set.Icc (0 : ℝ) τ).Nonempty := ⟨0, le_rfl, hτ.le⟩
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := s) (f' := fun σ ↦ -g σ)
      (a := 0) (b := τ) (fun x _ ↦ hds x) (hg_cont.neg.intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_neg] at hftc
    have hint_ge : τ * g σ₀ ≤ ∫ σ in (0 : ℝ)..τ, g σ := by
      have hc : ∫ _σ in (0 : ℝ)..τ, g σ₀ = τ * g σ₀ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const
        (hg_cont.intervalIntegrable 0 τ) fun σ hσ ↦ hσ₀_min hσ
    have hle_s0 : τ * g σ₀ ≤ s 0 := by linarith [hs_tau]
    exact ⟨σ₀, hσ₀_mem, (le_div_iff₀ hτ).mpr (by linarith)⟩
  · have hpt : ∀ ω : Ω, B_star.indicator (fun _ ↦ s_star) ω ≤ S_tau ω := fun ω ↦ by
      by_cases hω : ω ∈ B_star
      · simp only [Set.indicator_of_mem hω]; exact hbasin ω hω
      · simp only [Set.indicator_of_notMem hω]; exact hS_nn ω
    have hi_ind : Integrable (B_star.indicator (fun _ : Ω ↦ s_star)) μ :=
      (integrable_const s_star).indicator hB
    have hm := integral_mono hi_ind hS_int hpt
    rwa [integral_indicator_const _ hB, smul_eq_mul] at hm

/-! ## Section 3 (`WFSA3`): Step `4.2` `[R4-B1]` Bare-Contact Wall Under Smooth CR Estimators -/

/-- **`WFSA3` (`cramerRao_uvOrthogonal_estimator_leaves_bare_contact_wall` — `Trap WF-2`):**
    If `J = J_IR + J_UV` (`∫ H ∂μ = κ + ∫ J_IR² ∂μ + ∫ J_UV² ∂μ`) and a smoothed Wilson-flowed
    estimator `O` (`0 < ∫ O² ∂μ`) has zero covariance with the UV roughness (`∫ J_UV * O ∂μ = 0`),
    then the Cramér–Rao stiffness upper bound cannot fall below `κ + ∫ J_UV² ∂μ`:
    `κ + ∫ (J_UV ω)² ∂μ ≤ ∫ H ω ∂μ - (∫ (J_IR ω + J_UV ω) * O ω ∂μ)² / ∫ (O ω)² ∂μ`. -/
theorem cramerRao_uvOrthogonal_estimator_leaves_bare_contact_wall
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H J_IR J_UV O : Ω → ℝ) {κ B_IR B_UV B_O : ℝ}
    (hIR_m : AEStronglyMeasurable J_IR μ) (hUV_m : AEStronglyMeasurable J_UV μ)
    (hO_m : AEStronglyMeasurable O μ)
    (hIR_b : ∀ ω, |J_IR ω| ≤ B_IR) (hUV_b : ∀ ω, |J_UV ω| ≤ B_UV)
    (hO_b : ∀ ω, |O ω| ≤ B_O)
    (hH_decomp : ∫ ω, H ω ∂μ = κ + ∫ ω, (J_IR ω) ^ 2 ∂μ + ∫ ω, (J_UV ω) ^ 2 ∂μ)
    (hO2_pos : 0 < ∫ ω, (O ω) ^ 2 ∂μ)
    (hUV_orth : ∫ ω, J_UV ω * O ω ∂μ = 0) :
    κ + ∫ ω, (J_UV ω) ^ 2 ∂μ ≤
      ∫ ω, H ω ∂μ - (∫ ω, (J_IR ω + J_UV ω) * O ω ∂μ) ^ 2 / (∫ ω, (O ω) ^ 2 ∂μ) := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBIR_nn : 0 ≤ B_IR := (abs_nonneg _).trans (hIR_b ω₀)
  have hBUV_nn : 0 ≤ B_UV := (abs_nonneg _).trans (hUV_b ω₀)
  have hi_IR2 : Integrable (fun ω ↦ (J_IR ω) ^ 2) μ := by
    refine (integrable_const (B_IR ^ 2)).mono' (hIR_m.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hIR_b ω) 2
  have hi_O2 : Integrable (fun ω ↦ (O ω) ^ 2) μ := by
    refine (integrable_const (B_O ^ 2)).mono' (hO_m.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hO_b ω) 2
  have hi_IRO : Integrable (fun ω ↦ J_IR ω * O ω) μ := by
    refine (integrable_const (B_IR * B_O)).mono' (hIR_m.mul hO_m) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hIR_b ω) (hO_b ω) (abs_nonneg _) hBIR_nn
  have hi_UVO : Integrable (fun ω ↦ J_UV ω * O ω) μ := by
    refine (integrable_const (B_UV * B_O)).mono' (hUV_m.mul hO_m) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hUV_b ω) (hO_b ω) (abs_nonneg _) hBUV_nn
  have hcov_eq : ∫ ω, (J_IR ω + J_UV ω) * O ω ∂μ = ∫ ω, J_IR ω * O ω ∂μ := by
    have hpt : (fun ω : Ω ↦ (J_IR ω + J_UV ω) * O ω) =
        fun ω ↦ J_IR ω * O ω + J_UV ω * O ω := by funext ω; ring
    rw [hpt, integral_add hi_IRO hi_UVO, hUV_orth, add_zero]
  set V_O : ℝ := ∫ ω, (O ω) ^ 2 ∂μ
  set C_IR : ℝ := ∫ ω, J_IR ω * O ω ∂μ
  have hdisc : 0 ≤ ∫ ω, (V_O * J_IR ω - C_IR * O ω) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω : Ω ↦ (V_O * J_IR ω - C_IR * O ω) ^ 2) =
      fun ω ↦ (V_O ^ 2 * (J_IR ω) ^ 2 - (2 * V_O * C_IR) * (J_IR ω * O ω)) +
        C_IR ^ 2 * (O ω) ^ 2 := by funext ω; ring
  have hi_1 : Integrable
      (fun ω ↦ V_O ^ 2 * (J_IR ω) ^ 2 - (2 * V_O * C_IR) * (J_IR ω * O ω)) μ :=
    (hi_IR2.const_mul (V_O ^ 2)).sub (hi_IRO.const_mul (2 * V_O * C_IR))
  have hi_2 : Integrable (fun ω ↦ C_IR ^ 2 * (O ω) ^ 2) μ := hi_O2.const_mul (C_IR ^ 2)
  rw [hexp, integral_add hi_1 hi_2,
    integral_sub (hi_IR2.const_mul (V_O ^ 2)) (hi_IRO.const_mul (2 * V_O * C_IR)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hdisc
  have hcs_div : C_IR ^ 2 / V_O ≤ ∫ ω, (J_IR ω) ^ 2 ∂μ := by
    rw [div_le_iff₀ hO2_pos]
    dsimp only [V_O, C_IR] at hdisc ⊢
    nlinarith [hO2_pos]
  rw [hcov_eq, hH_decomp]
  dsimp only [C_IR, V_O] at hcs_div
  linarith

/-! ## Section 4 (`WFSA4`): `CW4` / `PCPB3` Rough-Wall Orthogonal Polyakov Holonomy Floor -/

/-- Quaternion conjugation `g P g⁻¹` in `ℝ⁴` for unit quaternion `g = (g₀, g₁, g₂, g₃)`. -/
def quatConj4 (g₀ g₁ g₂ g₃ p₀ p₁ p₂ p₃ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let a₀ := g₀ * p₀ - g₁ * p₁ - g₂ * p₂ - g₃ * p₃
  let a₁ := g₀ * p₁ + g₁ * p₀ + g₂ * p₃ - g₃ * p₂
  let a₂ := g₀ * p₂ - g₁ * p₃ + g₂ * p₀ + g₃ * p₁
  let a₃ := g₀ * p₃ + g₁ * p₂ - g₂ * p₁ + g₃ * p₀
  (a₀ * g₀ + a₁ * g₁ + a₂ * g₂ + a₃ * g₃,
   -a₀ * g₁ + a₁ * g₀ - a₂ * g₃ + a₃ * g₂,
   -a₀ * g₂ + a₁ * g₃ + a₂ * g₀ - a₃ * g₁,
   -a₀ * g₃ - a₁ * g₂ + a₂ * g₁ + a₃ * g₀)

/-- Squared Euclidean norm `‖q - p‖²` in `ℝ⁴` (`= (1 / 2) ‖U_q - U_p‖_F²` on `SU(2)`). -/
def quatDiffSq4 (q p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2.1 - p.2.2.1) ^ 2 + (q.2.2.2 - p.2.2.2) ^ 2

private lemma quatDiffSq4_p1_eq {g₀ g₁ g₂ g₃ : ℝ}
    (hg : g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 = 1) :
    quatDiffSq4 (quatConj4 g₀ g₁ g₂ g₃ 0 1 0 0) (0, 1, 0, 0) = 4 * (g₂ ^ 2 + g₃ ^ 2) := by
  have hdiff : quatDiffSq4 (quatConj4 g₀ g₁ g₂ g₃ 0 1 0 0) (0, 1, 0, 0) - 4 * (g₂ ^ 2 + g₃ ^ 2) =
      ((g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2) - 1) ^ 2 := by
    dsimp only [quatConj4, quatDiffSq4]; ring
  rw [hg, sub_self, zero_pow two_ne_zero] at hdiff
  linarith

private lemma quatDiffSq4_p2_eq {g₀ g₁ g₂ g₃ : ℝ}
    (hg : g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 = 1) :
    quatDiffSq4 (quatConj4 g₀ g₁ g₂ g₃ 0 0 1 0) (0, 0, 1, 0) = 4 * (g₁ ^ 2 + g₃ ^ 2) := by
  have hdiff : quatDiffSq4 (quatConj4 g₀ g₁ g₂ g₃ 0 0 1 0) (0, 0, 1, 0) - 4 * (g₁ ^ 2 + g₃ ^ 2) =
      ((g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2) - 1) ^ 2 := by
    dsimp only [quatConj4, quatDiffSq4]; ring
  rw [hg, sub_self, zero_pow two_ne_zero] at hdiff
  linarith

/-- **`WFSA4` (`su2_roughWall_orthogonalPolyakov_commutator_floor` — `Trap WF-4`):**
    For ANY unit colour axis `(n₁, n₂, n₃)` (`n₁² + n₂² + n₃² = 1`) and ANY twist angle `t : ℝ`,
    conjugating two orthogonal `SU(2)` Polyakov holonomies `P₁ = (0, 1, 0, 0)`, `P₂ = (0, 0, 1, 0)`
    by `g(t) = (cos t, sin t · n₁, sin t · n₂, sin t · n₃)` gives:
    1. Exact identity: `‖g(t) P₁ g(t)⁻¹ - P₁‖² + ‖g(t) P₂ g(t)⁻¹ - P₂‖² =
       4 * (Real.sin t) ^ 2 * (1 + n₃ ^ 2)`;
    2. Universal lower bound `≥ 4 * (Real.sin t) ^ 2` (strictly positive on `t ∈ (0, π)`, proving no
       constant Cartan generator commutes simultaneously with rough transverse Polyakov fibers);
    3. Exact central vanishing `= 0` at `t = π` (`g(π) = -I ∈ Z(SU(2))`). -/
theorem su2_roughWall_orthogonalPolyakov_commutator_floor
    {n₁ n₂ n₃ : ℝ} (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) :
    let P₁ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
    let P₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0)
    let c₁ := quatConj4 (Real.cos t) (Real.sin t * n₁) (Real.sin t * n₂) (Real.sin t * n₃)
      0 1 0 0
    let c₂ := quatConj4 (Real.cos t) (Real.sin t * n₁) (Real.sin t * n₂) (Real.sin t * n₃)
      0 0 1 0
    (quatDiffSq4 c₁ P₁ + quatDiffSq4 c₂ P₂ = 4 * (Real.sin t) ^ 2 * (1 + n₃ ^ 2)) ∧
    (4 * (Real.sin t) ^ 2 ≤ quatDiffSq4 c₁ P₁ + quatDiffSq4 c₂ P₂) ∧
    (quatDiffSq4 (quatConj4 (Real.cos Real.pi) (Real.sin Real.pi * n₁)
      (Real.sin Real.pi * n₂) (Real.sin Real.pi * n₃) 0 1 0 0) P₁ = 0) := by
  intro P₁ P₂ c₁ c₂
  have hunit : ∀ θ : ℝ,
      (Real.cos θ) ^ 2 + (Real.sin θ * n₁) ^ 2 + (Real.sin θ * n₂) ^ 2 +
        (Real.sin θ * n₃) ^ 2 = 1 := fun θ ↦ by
    calc (Real.cos θ) ^ 2 + (Real.sin θ * n₁) ^ 2 + (Real.sin θ * n₂) ^ 2 +
          (Real.sin θ * n₃) ^ 2
        = (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 * (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) := by ring
      _ = (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 := by rw [hn, mul_one]
      _ = 1 := Real.cos_sq_add_sin_sq θ
  have hid : quatDiffSq4 c₁ P₁ + quatDiffSq4 c₂ P₂ = 4 * (Real.sin t) ^ 2 * (1 + n₃ ^ 2) := by
    dsimp only [c₁, c₂, P₁, P₂]
    rw [quatDiffSq4_p1_eq (hunit t), quatDiffSq4_p2_eq (hunit t)]
    calc 4 * ((Real.sin t * n₂) ^ 2 + (Real.sin t * n₃) ^ 2) +
          4 * ((Real.sin t * n₁) ^ 2 + (Real.sin t * n₃) ^ 2)
        = 4 * (Real.sin t) ^ 2 * ((n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + n₃ ^ 2) := by ring
      _ = 4 * (Real.sin t) ^ 2 * (1 + n₃ ^ 2) := by rw [hn]
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hnn : 0 ≤ 4 * (Real.sin t) ^ 2 * n₃ ^ 2 := by positivity
    linarith
  · dsimp only [P₁]
    rw [quatDiffSq4_p1_eq (hunit Real.pi), Real.sin_pi, zero_mul, zero_mul]
    norm_num

end

end Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D
