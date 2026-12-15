/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Hypercubic Fejér Fat-Block Form Factors, Non-Asymptotic Two-Loop Polymer Summability,
# and `M_c⁴`-Free Multiscale `ε_tr` Transfer
# (`Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D`)

Serves `Task 3` (`Wall I — Move W1-C`, `SPTT1`–`SPTT4`), pairing `Pass 154` (`KAT 154.1` &
`KAT 154.3`, answering `d69ddc7526` `sieve/checks/thinline_free.awk`) with `USCC2a`, `MCTP5`, and
`USCC4a`:

1. **`SPTT1` (`fejerLongFormSq1D`, `fejerCellPerpSq1D`, `fejerCellFormSq4D`,
   `fejerCellFormSq4D_bounds_and_nyquist_kill`):**
   Proves with zero division singularities across `ℝ⁴` that the 4D gauge-invariant
   hypercubic cell-averaged block multiplier `fejerCellFormSq4D L p` satisfies
   `0 ≤ fejerCellFormSq4D L p ≤ 1` everywhere (`1 ≤ L`), equals `1` at `p = 0` (exact
   IR stiffness preservation), and vanishes identically at the Nyquist corner `(π, π, π, π)` for
   every even blocking factor `L = 2 * (k + 1)` (`L = 2` in `CovariantStapledBlockGauge4D`),
   whereas the odd `L = 3` thin-link longitudinal factor satisfies `fejerLongFormSq1D 3 π = 1`.
2. **`SPTT2` (`faithfulTwoLoopBetaSchedule_linear_lower_bound`,
   `inv_pow_affine_sum_le`, `twoLoopSchedule_inv_pow_and_peierls_sum_le`):**
   Establishes the exact lower linear envelope `c₁ + s * (c₁ * log 2) ≤ β_sc(s)` along
   `faithfulTwoLoopBetaSchedule` and proves via pure telescoping (`0` improper integrals) that
   for ALL `r, p : ℕ`, both `∑_{j < r} β_sc(s₁ + j)^{-(p + 3)}` and the Peierls tail
   `∑_{j < r} exp(-κ * β_sc(s₁ + j))` (`0 < κ`) are bounded uniformly in `r = m - s₁` by
   explicit `O(s₁^{-(p + 2)})` and `O(2^{-κ c₁ s₁})` envelopes.
3. **`SPTT3` (`epsTr_linear_bound_of_half`,
   `multiscale_twoLoop_polymer_epsTr_transfer_weld`):**
   Proves `2 * exp η * (exp η - 1) + 4 * η_l1 ≤ 8 * η + 4 * η_l1` on `[0, 1 / 2]` and welds
   `SPTT2` directly into `USCC2a` (`coupledCoarseDensity_expect_and_cumulant4_transfer_le`),
   bounding `|iterCoarseExpect - dressedCoarseExpect|` and
   `|iterCoarseCumulant4 - dressedCoarseCumulant4|` uniformly in `m` and `M_c`.
4. **`SPTT4` (`sptt_zeroHyp_fatBlock_vs_thinLine_and_zeroSlope_foil`):**
   Zero-open-hypothesis controls on genuine 4D `SU2Group` `linkHaar4D (cube4 2)` (`r = 0` exact
   zero-error identity), `L = 2` Nyquist annihilation vs `L = 3` thin-link survival, and `b = 0`
   Abelian/conformal non-running linear divergence `∑_{j < r} a⁻³ = r / a³`.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/brain_2026-11-25/7f0905c5-3870/scratch/seat_7f09_0552_sptt_cbpb`,
file `StapledPolymerTwoLoopTrajectoryAndTransfer4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

noncomputable section

/-! ## Section 1 (`SPTT1`): 4D Hypercubic Fejér Fat-Block Form Factor vs Thin-Link `K_line` -/

/-- Cosine partial sum `∑_{t=0}^{L-1} cos(t * k)` of an `L`-link straight segment. -/
def lineSumCos (L : ℕ) (k : ℝ) : ℝ :=
  ∑ t ∈ Finset.range L, Real.cos ((t : ℝ) * k)

/-- Sine partial sum `∑_{t=0}^{L-1} sin(t * k)` of an `L`-link straight segment. -/
def lineSumSin (L : ℕ) (k : ℝ) : ℝ :=
  ∑ t ∈ Finset.range L, Real.sin ((t : ℝ) * k)

/-- Singularity-free 1D longitudinal `L`-link squared form factor
    `|∑_{t=0}^{L-1} e^{i t k}|² = (∑ cos(t k))² + (∑ sin(t k))²`. -/
def fejerLongFormSq1D (L : ℕ) (k : ℝ) : ℝ :=
  lineSumCos L k ^ 2 + lineSumSin L k ^ 2

/-- Normalized 1D transverse cell-averaging form factor `L⁻² * |∑_{t=0}^{L-1} e^{i t k}|²`. -/
def fejerCellPerpSq1D (L : ℕ) (k : ℝ) : ℝ :=
  fejerLongFormSq1D L k / ((L : ℝ) ^ 2)

/-- 4D gauge-invariant hypercubic cell-averaged block plaquette multiplier
    `∏_{μ : Fin 4} fejerCellPerpSq1D L (p μ)` (`Pass 154 KAT 154.1`). -/
def fejerCellFormSq4D (L : ℕ) (p : Fin 4 → ℝ) : ℝ :=
  ∏ μ : Fin 4, fejerCellPerpSq1D L (p μ)

private lemma fejerLongFormSq1D_nonneg_and_le_sq (L : ℕ) (k : ℝ) :
    0 ≤ fejerLongFormSq1D L k ∧ fejerLongFormSq1D L k ≤ (L : ℝ) ^ 2 := by
  have hnn : 0 ≤ fejerLongFormSq1D L k := by
    unfold fejerLongFormSq1D
    positivity
  refine ⟨hnn, ?_⟩
  have hdouble : fejerLongFormSq1D L k =
      ∑ s ∈ Finset.range L, ∑ t ∈ Finset.range L,
        Real.cos (((s : ℝ) - (t : ℝ)) * k) := by
    unfold fejerLongFormSq1D lineSumCos lineSumSin
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub : ((s : ℝ) - (t : ℝ)) * k = (s : ℝ) * k - (t : ℝ) * k := by ring
    rw [hsub, Real.cos_sub]
  rw [hdouble]
  calc ∑ s ∈ Finset.range L, ∑ t ∈ Finset.range L, Real.cos (((s : ℝ) - (t : ℝ)) * k)
      ≤ ∑ _s ∈ Finset.range L, ∑ _t ∈ Finset.range L, (1 : ℝ) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ Real.cos_le_one _
    _ = (L : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        ring

private lemma fejerLongFormSq1D_even_pi_eq_zero :
    ∀ m : ℕ, lineSumCos (2 * m) Real.pi = 0 ∧ lineSumSin (2 * m) Real.pi = 0
  | 0 => by simp [lineSumCos, lineSumSin]
  | m + 1 => by
      obtain ⟨hc, hs⟩ := fejerLongFormSq1D_even_pi_eq_zero m
      have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      constructor
      · unfold lineSumCos at hc ⊢
        rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, hc, zero_add]
        push_cast
        have hc1 : Real.cos ((2 * (m : ℝ)) * Real.pi) = 1 := by
          have heq : (2 * (m : ℝ)) * Real.pi = (m : ℝ) * (2 * Real.pi) := by ring
          rw [heq]
          exact Real.cos_nat_mul_two_pi m
        have hc2 : Real.cos ((2 * (m : ℝ) + 1) * Real.pi) = -1 := by
          have heq : (2 * (m : ℝ) + 1) * Real.pi = (2 * (m : ℝ)) * Real.pi + Real.pi := by ring
          rw [heq, Real.cos_add_pi, hc1]
        linarith
      · unfold lineSumSin at hs ⊢
        rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, hs, zero_add]
        push_cast
        have hs1 : Real.sin ((2 * (m : ℝ)) * Real.pi) = 0 := by
          have heq : (2 * (m : ℝ)) * Real.pi = (2 * m : ℕ) * Real.pi := by push_cast; ring
          rw [heq]
          exact Real.sin_nat_mul_pi (2 * m)
        have hs2 : Real.sin ((2 * (m : ℝ) + 1) * Real.pi) = 0 := by
          have heq : (2 * (m : ℝ) + 1) * Real.pi = (2 * m + 1 : ℕ) * Real.pi := by
            push_cast; ring
          rw [heq]
          exact Real.sin_nat_mul_pi (2 * m + 1)
        linarith

/-- **`SPTT1` (`fejerCellFormSq4D_bounds_and_nyquist_kill`):**
    1. For every `1 ≤ L` and `p : Fin 4 → ℝ`, `0 ≤ fejerCellFormSq4D L p ≤ 1`;
    2. At zero coarse momentum `p = 0`, `fejerCellFormSq4D L 0 = 1` (exact continuum stiffness);
    3. At the 4D Nyquist mode `(π, π, π, π)`, every even block size `L = 2 * (m + 1)` kills UV
       fluctuations identically (`fejerCellFormSq4D (2 * (m + 1)) (fun _ ↦ π) = 0`), whereas the
       `L = 3` straight thin-link factor satisfies `fejerLongFormSq1D 3 π = 1`. -/
theorem fejerCellFormSq4D_bounds_and_nyquist_kill :
    (∀ {L : ℕ}, 1 ≤ L → ∀ p : Fin 4 → ℝ,
      0 ≤ fejerCellFormSq4D L p ∧ fejerCellFormSq4D L p ≤ 1) ∧
    (∀ {L : ℕ}, 1 ≤ L → fejerCellFormSq4D L (fun _ ↦ 0) = 1) ∧
    (∀ m : ℕ, fejerCellFormSq4D (2 * (m + 1)) (fun _ ↦ Real.pi) = 0) ∧
    fejerLongFormSq1D 3 Real.pi = 1 := by
  refine ⟨fun {L} hL p ↦ ?_, fun {L} hL ↦ ?_, fun m ↦ ?_, ?_⟩
  · have hL_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
      positivity
    have hfac : ∀ μ : Fin 4,
        0 ≤ fejerCellPerpSq1D L (p μ) ∧ fejerCellPerpSq1D L (p μ) ≤ 1 := by
      intro μ
      obtain ⟨h0, hle⟩ := fejerLongFormSq1D_nonneg_and_le_sq L (p μ)
      unfold fejerCellPerpSq1D
      exact ⟨div_nonneg h0 hL_pos.le, (div_le_one hL_pos).mpr hle⟩
    have hprod_le : fejerCellFormSq4D L p ≤ 1 := by
      unfold fejerCellFormSq4D
      rw [Fin.prod_univ_four]
      have h01 : fejerCellPerpSq1D L (p 0) * fejerCellPerpSq1D L (p 1) ≤ 1 := by
        nlinarith [(hfac 0).1, (hfac 0).2, (hfac 1).1, (hfac 1).2]
      have h01_nn : 0 ≤ fejerCellPerpSq1D L (p 0) * fejerCellPerpSq1D L (p 1) :=
        mul_nonneg (hfac 0).1 (hfac 1).1
      have h012 : fejerCellPerpSq1D L (p 0) * fejerCellPerpSq1D L (p 1) *
          fejerCellPerpSq1D L (p 2) ≤ 1 := by
        nlinarith [h01_nn, h01, (hfac 2).1, (hfac 2).2]
      have h012_nn : 0 ≤ fejerCellPerpSq1D L (p 0) * fejerCellPerpSq1D L (p 1) *
          fejerCellPerpSq1D L (p 2) := mul_nonneg h01_nn (hfac 2).1
      nlinarith [h012_nn, h012, (hfac 3).1, (hfac 3).2]
    unfold fejerCellFormSq4D at hprod_le ⊢
    exact ⟨Finset.prod_nonneg fun μ _ ↦ (hfac μ).1, hprod_le⟩
  · have hL_ne : ((L : ℝ) ^ 2) ≠ 0 := by
      have h1 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
      positivity
    unfold fejerCellFormSq4D fejerCellPerpSq1D fejerLongFormSq1D lineSumCos lineSumSin
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Finset.sum_const_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hL_ne]
    ring
  · obtain ⟨hc, hs⟩ := fejerLongFormSq1D_even_pi_eq_zero (m + 1)
    have h0 : fejerCellPerpSq1D (2 * (m + 1)) Real.pi = 0 := by
      unfold fejerCellPerpSq1D fejerLongFormSq1D
      rw [hc, hs]
      ring
    unfold fejerCellFormSq4D
    simp only [h0]
    norm_num
  · unfold fejerLongFormSq1D lineSumCos lineSumSin
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    simp only [zero_mul, one_mul, Real.cos_zero, Real.cos_pi, Real.cos_two_pi,
      Real.sin_zero, Real.sin_pi, Real.sin_two_pi]
    ring

/-! ## Section 2 (`SPTT2`): Non-Asymptotic Two-Loop Polymer & Peierls Trajectory Summability -/

/-- **`SPTT2a` (`faithfulTwoLoopBetaSchedule_linear_lower_bound`):**
    Under `2 * c₁ ≤ β_sc₁` and `-c₁ ≤ δβ_sc₁ s`, the two-loop schedule
    `faithfulTwoLoopBetaSchedule` dominates `c₁ + s * (c₁ * log 2)` at every `s : ℕ`. -/
theorem faithfulTwoLoopBetaSchedule_linear_lower_bound
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_lo : ∀ s : ℕ, -faithfulOneLoopSlope F ≤ δβ_sc₁ s)
    (s : ℕ) :
    faithfulOneLoopSlope F + (s : ℝ) * (faithfulOneLoopSlope F * Real.log 2) ≤
      faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ s := by
  set c₁ := faithfulOneLoopSlope F
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; unfold faithfulOneLoopSlope; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : 2 ≤ β_sc₁ / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₁
  have hs_nn : 0 ≤ (s : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg s) hlog2.le
  have harg : 1 < β_sc₁ / c₁ + (s : ℝ) * Real.log 2 := by linarith
  have hlog_pos : 0 < Real.log (β_sc₁ / c₁ + (s : ℝ) * Real.log 2) := Real.log_pos harg
  have h2loop_pos :
      0 < c₁ * (51 / 121 : ℝ) * Real.log (β_sc₁ / c₁ + (s : ℝ) * Real.log 2) :=
    mul_pos (mul_pos hc₁ (by norm_num)) hlog_pos
  unfold faithfulTwoLoopBetaSchedule
  dsimp only [c₁] at hβ_sc₁ h2loop_pos ⊢
  linarith [hδ_lo s]

/-- **`SPTT2b` (`inv_pow_affine_sum_le`):**
    Pure algebraic telescoping bound (zero integrals) for `∑_{j < r} (a + j * b)^{-(p+3)}`
    across all `r, p : ℕ` whenever `0 < a` and `0 < b`. -/
theorem inv_pow_affine_sum_le
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    ∀ r : ℕ,
      (∑ j ∈ Finset.range r, (1 / (a + (j : ℝ) * b) ^ (p + 3))) ≤
        1 / a ^ (p + 3) + 1 / (b * a ^ (p + 2)) := by
  have hcube : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (1 / (a + ((k + 1 : ℕ) : ℝ) * b) ^ 3)) ≤
        1 / b * (1 / a ^ 2 - 1 / (a + (m : ℝ) * b) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        set x0 : ℝ := a + (m : ℝ) * b
        set x1 : ℝ := a + ((m + 1 : ℕ) : ℝ) * b
        have hx1_eq : x1 = x0 + b := by dsimp only [x0, x1]; push_cast; ring
        have hx0_pos : 0 < x0 := by
          dsimp only [x0]
          exact add_pos_of_pos_of_nonneg ha (mul_nonneg (Nat.cast_nonneg m) hb.le)
        have hx1_pos : 0 < x1 := by linarith
        have hstep : 1 / x1 ^ 3 ≤ 1 / b * (1 / x0 ^ 2 - 1 / x1 ^ 2) := by
          have hdiff : 1 / b * (1 / x0 ^ 2 - 1 / x1 ^ 2) - 1 / x1 ^ 3 =
              (x1 ^ 2 + x0 * x1 - x0 ^ 2) / (x0 ^ 2 * x1 ^ 3) := by
            have hsub : 1 / x0 ^ 2 - 1 / x1 ^ 2 =
                (x1 - x0) * (x1 + x0) / (x0 ^ 2 * x1 ^ 2) := by
              field_simp [hx0_pos.ne', hx1_pos.ne']
              ring
            have hxb : x1 - x0 = b := by linarith
            rw [hsub, hxb]
            field_simp [hb.ne', hx0_pos.ne', hx1_pos.ne']
          have hnum_nn : 0 ≤ x1 ^ 2 + x0 * x1 - x0 ^ 2 := by
            rw [hx1_eq]
            nlinarith
          have hden_pos : 0 < x0 ^ 2 * x1 ^ 3 := by positivity
          have hq_nn : 0 ≤ (x1 ^ 2 + x0 * x1 - x0 ^ 2) / (x0 ^ 2 * x1 ^ 3) :=
            div_nonneg hnum_nn hden_pos.le
          linarith
        have htel : 1 / b * (1 / a ^ 2 - 1 / x0 ^ 2) + 1 / b * (1 / x0 ^ 2 - 1 / x1 ^ 2) =
            1 / b * (1 / a ^ 2 - 1 / x1 ^ 2) := by ring
        linarith
  have hcube_all : ∀ r : ℕ,
      (∑ j ∈ Finset.range r, (1 / (a + (j : ℝ) * b) ^ 3)) ≤
        1 / a ^ 3 + 1 / (b * a ^ 2) := by
    intro r
    rcases r with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hm := hcube m
      have hpos_end : 0 ≤ 1 / b * (1 / (a + (m : ℝ) * b) ^ 2) := by
        have hx_pos : 0 < a + (m : ℝ) * b :=
          add_pos_of_pos_of_nonneg ha (mul_nonneg (Nat.cast_nonneg m) hb.le)
        positivity
      have hba : 1 / b * (1 / a ^ 2) = 1 / (b * a ^ 2) := by field_simp [hb.ne', ha.ne']
      linarith
  intro r
  calc ∑ j ∈ Finset.range r, (1 / (a + (j : ℝ) * b) ^ (p + 3))
      ≤ ∑ j ∈ Finset.range r, ((1 / a ^ p) * (1 / (a + (j : ℝ) * b) ^ 3)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hge : a ≤ a + (j : ℝ) * b :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hb.le)
        have hpow_ge : a ^ p ≤ (a + (j : ℝ) * b) ^ p := pow_le_pow_left₀ ha.le hge p
        have hx_pos : 0 < a + (j : ℝ) * b := lt_of_lt_of_le ha hge
        have hinv_le : 1 / (a + (j : ℝ) * b) ^ p ≤ 1 / a ^ p :=
          one_div_le_one_div_of_le (pow_pos ha p) hpow_ge
        rw [pow_add, one_div_mul_one_div]
        have hp_eq : 1 / ((a + (j : ℝ) * b) ^ p * (a + (j : ℝ) * b) ^ 3) =
            (1 / (a + (j : ℝ) * b) ^ p) * (1 / (a + (j : ℝ) * b) ^ 3) :=
          (one_div_mul_one_div _ _).symm
        rw [hp_eq, ← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = (1 / a ^ p) * ∑ j ∈ Finset.range r, (1 / (a + (j : ℝ) * b) ^ 3) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / a ^ p) * (1 / a ^ 3 + 1 / (b * a ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcube_all r) (by positivity)
    _ = 1 / a ^ (p + 3) + 1 / (b * a ^ (p + 2)) := by
        rw [mul_add, one_div_mul_one_div, one_div_mul_one_div, ← pow_add]
        have hden : a ^ p * (b * a ^ 2) = b * a ^ (p + 2) := by rw [pow_add]; ring
        rw [hden]

/-- **`SPTT2c` (`twoLoopSchedule_inv_pow_and_peierls_sum_le`):**
    Uniform-in-`r` bounds along `faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁` for both
    `∑_{j < r} β(s₁ + j)^{-(p + 3)}` and `∑_{j < r} exp(-κ * β(s₁ + j))` (`0 < κ`). -/
theorem twoLoopSchedule_inv_pow_and_peierls_sum_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_lo : ∀ s : ℕ, -faithfulOneLoopSlope F ≤ δβ_sc₁ s)
    {κ : ℝ} (hκ : 0 < κ) (s₁ p r : ℕ) :
    let c₁ := faithfulOneLoopSlope F
    let b := c₁ * Real.log 2
    let a_s₁ := c₁ + (s₁ : ℝ) * b
    (∑ j ∈ Finset.range r,
        (1 / (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ^ (p + 3)) ≤
      1 / a_s₁ ^ (p + 3) + 1 / (b * a_s₁ ^ (p + 2))) ∧
    (∑ j ∈ Finset.range r,
        Real.exp (-κ * faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ≤
      Real.exp (-κ * a_s₁) / (1 - Real.exp (-κ * b))) := by
  intro c₁ b a_s₁
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; unfold faithfulOneLoopSlope; positivity
  have hb : 0 < b := mul_pos hc₁ (Real.log_pos one_lt_two)
  have ha_s₁ : 0 < a_s₁ :=
    add_pos_of_pos_of_nonneg hc₁ (mul_nonneg (Nat.cast_nonneg s₁) hb.le)
  have hsched_ge : ∀ j : ℕ,
      a_s₁ + (j : ℝ) * b ≤
        faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j) := fun j ↦ by
    have hlo := faithfulTwoLoopBetaSchedule_linear_lower_bound F hβ_sc₁ hδ_lo (s₁ + j)
    have hsplit : c₁ + ((s₁ + j : ℕ) : ℝ) * b = a_s₁ + (j : ℝ) * b := by
      dsimp only [a_s₁]; push_cast; ring
    dsimp only [c₁, b] at hlo ⊢
    linarith
  refine ⟨?_, ?_⟩
  · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (inv_pow_affine_sum_le ha_s₁ hb p r)
    have hx_pos : 0 < a_s₁ + (j : ℝ) * b :=
      add_pos_of_pos_of_nonneg ha_s₁ (mul_nonneg (Nat.cast_nonneg j) hb.le)
    exact one_div_le_one_div_of_le (pow_pos hx_pos (p + 3))
      (pow_le_pow_left₀ hx_pos.le (hsched_ge j) (p + 3))
  · set q := Real.exp (-κ * b)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1q_pos : 0 < 1 - q := by linarith
    have hterm_le : ∀ j : ℕ,
        Real.exp (-κ * faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ≤
          Real.exp (-κ * a_s₁) * q ^ j := fun j ↦ by
      have hm := mul_le_mul_of_nonpos_left (hsched_ge j) (by linarith : -κ ≤ 0)
      have hexp := Real.exp_le_exp.mpr hm
      have hrhs : Real.exp (-κ * (a_s₁ + (j : ℝ) * b)) = Real.exp (-κ * a_s₁) * q ^ j := by
        dsimp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rwa [hrhs] at hexp
    have hgeom : (∑ j ∈ Finset.range r, q ^ j) ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq_lt1.ne r]
      have hrew : (q ^ r - 1) / (q - 1) = (1 - q ^ r) / (1 - q) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      have hqr_nn : 0 ≤ q ^ r := pow_nonneg hq_pos.le r
      exact div_le_div_of_nonneg_right (by linarith) h1q_pos.le
    calc ∑ j ∈ Finset.range r,
          Real.exp (-κ * faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j))
        ≤ ∑ j ∈ Finset.range r, (Real.exp (-κ * a_s₁) * q ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = Real.exp (-κ * a_s₁) * ∑ j ∈ Finset.range r, q ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-κ * a_s₁) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = Real.exp (-κ * a_s₁) / (1 - q) := mul_one_div _ _

/-! ## Section 3 (`SPTT3`): Multiscale `ε_tr` Linear Envelope & `USCC2a` Transfer Weld -/

/-- **`SPTT3a` (`epsTr_linear_bound_of_half`):**
    On `0 ≤ η_wrap ≤ 1 / 2`,
    `2 * exp η_wrap * (exp η_wrap - 1) + 4 * η_l1 ≤ 8 * η_wrap + 4 * η_l1`. -/
theorem epsTr_linear_bound_of_half
    {η_wrap η_l1 : ℝ} (hw0 : 0 ≤ η_wrap) (hw_half : η_wrap ≤ 1 / 2) :
    2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1 ≤ 8 * η_wrap + 4 * η_l1 := by
  have h1 : 1 - η_wrap ≤ Real.exp (-η_wrap) := by
    have h := Real.add_one_le_exp (-η_wrap)
    linarith
  have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos η_wrap).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  have hexp_le2 : Real.exp η_wrap ≤ 2 := by nlinarith
  have hsub_le : Real.exp η_wrap - 1 ≤ 2 * η_wrap := by nlinarith
  have hexp_sub_nn : 0 ≤ Real.exp η_wrap - 1 := by linarith [Real.one_le_exp hw0]
  nlinarith [Real.exp_pos η_wrap]

/-- **`SPTT3b` (`multiscale_twoLoop_polymer_epsTr_transfer_weld`):**
    Welds `SPTT2c` + `SPTT3a` directly into `USCC2a`
    (`coupledCoarseDensity_expect_and_cumulant4_transfer_le`),
    bounding `|iterCoarseExpect - dressedCoarseExpect|` and
    `|iterCoarseCumulant4 - dressedCoarseCumulant4|` uniformly in `m` and `Nc` whenever
    `η_wrap` and `η_l1` accumulate `O(β_j^{-(p+3)})` and `O(exp(-κ β_j))` step remainders. -/
theorem multiscale_twoLoop_polymer_epsTr_transfer_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_lo : ∀ s : ℕ, -faithfulOneLoopSlope F ≤ δβ_sc₁ s)
    (aSeq : ℕ → ℝ) (β_eff c_rect : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (s₁ m p r₀ : ℕ)
    {C_wrap C_lf κ : ℝ} (hCw : 0 ≤ C_wrap) (hClf : 0 ≤ C_lf) (hκ : 0 < κ)
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc_cont : Continuous Φ_loc)
    {R_wrap E_lf : (Link4D Nc → G) → ℝ}
    (hR_cont : Continuous R_wrap) (hE_cont : Continuous E_lf)
    {z_vac η_wrap η_l1 : ℝ} (hz_pos : 0 < z_vac)
    (hwrap_nn : 0 ≤ η_wrap) (hwrap_half : η_wrap ≤ 1 / 2)
    (hl1_nn : 0 ≤ η_l1) (hl1_half : η_l1 ≤ 1 / 2)
    (hwrap_sum : η_wrap ≤
      C_wrap * ∑ j ∈ Finset.range (m - s₁),
        (1 / (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ^ (p + 3)))
    (hl1_sum : η_l1 ≤
      C_lf * ∑ j ∈ Finset.range (m - s₁),
        Real.exp (-κ * faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)))
    (hdens : ∀ V : Link4D Nc → G,
      iterStapledBoltzmann4D G F.wilsonPlaq aSeq
          (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ m) Nc (m - s₁) V =
        z_vac * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
          (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V') V + E_lf V)
    (hR_bd : ∀ V : Link4D Nc → G, |R_wrap V| ≤ η_wrap)
    (hE_l1 : (∫ V, |E_lf V| ∂(linkHaar4D G Nc)) ≤
      η_l1 * (z_vac * dressedPartition4D G F.wilsonPlaq β_eff c_rect Nc
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V'))) :
    let c₁ := faithfulOneLoopSlope F
    let b := c₁ * Real.log 2
    let a_s₁ := c₁ + (s₁ : ℝ) * b
    let B_tr :=
      8 * C_wrap * (1 / a_s₁ ^ (p + 3) + 1 / (b * a_s₁ ^ (p + 2))) +
        4 * C_lf * (Real.exp (-κ * a_s₁) / (1 - Real.exp (-κ * b)))
    (∀ {Ψ : (Link4D Nc → G) → ℝ} {M_Ψ : ℝ},
      Continuous Ψ → 0 ≤ M_Ψ → (∀ V : Link4D Nc → G, |Ψ V| ≤ M_Ψ) →
      |iterCoarseExpect G F.wilsonPlaq aSeq
          (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ m) Nc (m - s₁) Ψ -
        dressedCoarseExpect G F.wilsonPlaq β_eff c_rect Nc Φ_loc Ψ| ≤ B_tr * M_Ψ) ∧
    (∀ {Φ : Fin 4 → (Link4D Nc → G) → ℝ} {B_obs : ℝ},
      (∀ i : Fin 4, Continuous (Φ i)) → 0 ≤ B_obs →
      (∀ (i : Fin 4) (V : Link4D Nc → G), |Φ i V| ≤ B_obs) →
      |iterCoarseCumulant4 G F.wilsonPlaq aSeq
          (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ m) Nc (m - s₁) Φ -
        dressedCoarseCumulant4 G F.wilsonPlaq β_eff c_rect Nc Φ_loc Φ| ≤
        7 * B_tr * B_obs ^ 4) := by
  intro c₁ b a_s₁ B_tr
  obtain ⟨hinv_le, hpeierls_le⟩ :=
    twoLoopSchedule_inv_pow_and_peierls_sum_le F hβ_sc₁ hδ_lo hκ s₁ p (m - s₁)
  have hηw_le : η_wrap ≤ C_wrap * (1 / a_s₁ ^ (p + 3) + 1 / (b * a_s₁ ^ (p + 2))) :=
    hwrap_sum.trans (mul_le_mul_of_nonneg_left hinv_le hCw)
  have hηl_le : η_l1 ≤ C_lf * (Real.exp (-κ * a_s₁) / (1 - Real.exp (-κ * b))) :=
    hl1_sum.trans (mul_le_mul_of_nonneg_left hpeierls_le hClf)
  set ε_tr := 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1
  have hε_le_B : ε_tr ≤ B_tr := by
    have hlin := epsTr_linear_bound_of_half hwrap_nn hwrap_half (η_l1 := η_l1)
    dsimp only [ε_tr, B_tr] at hlin ⊢
    linarith
  have huscc := coupledCoarseDensity_expect_and_cumulant4_transfer_le G F.continuous_wilsonPlaq
    aSeq (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ m) β_eff c_rect Nc (m - s₁) r₀
    hΦ_loc_cont hR_cont hE_cont hz_pos hwrap_nn hl1_nn hl1_half hdens hR_bd hE_l1
  refine ⟨fun {Ψ M_Ψ} hΨ hM hbd ↦ ?_, fun {Φ B_obs} hΦ hB hbd ↦ ?_⟩
  · exact (huscc.1 hΨ hM hbd).trans (mul_le_mul_of_nonneg_right hε_le_B hM)
  · have h7 : 7 * ε_tr * B_obs ^ 4 ≤ 7 * B_tr * B_obs ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB 4)
    exact (huscc.2 hΦ hB hbd).trans h7

/-! ## Section 4 (`SPTT4`): Zero-Open-Hypothesis 4D `SU(2)` Lattice & Foil Controls -/

/-- **`SPTT4` (`sptt_zeroHyp_fatBlock_vs_thinLine_and_zeroSlope_foil`):**
    Zero-open-hypothesis anchors and negative controls:
    1. Genuine 4D `linkHaar4D SU2Group (cube4 2)` partition identity `0 < wilsonPartition4D`;
    2. Even `L = 2` Fejér fat-block Nyquist annihilation `= 0` vs `L = 3` thin-link survival `= 1`;
    3. Zero-slope (`b = 0`, e.g. `4D U(1)` / conformal `#8a` fixed coupling `a > 0`) divergence
       `∑_{j < r} (1 / (a + j * 0)^3) = r / a^3`, violating `r`-uniform summability. -/
theorem sptt_zeroHyp_fatBlock_vs_thinLine_and_zeroSlope_foil :
    (∀ β : ℝ, 0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 2)) ∧
    (fejerCellFormSq4D 2 (fun _ ↦ Real.pi) = 0 ∧ fejerLongFormSq1D 3 Real.pi = 1) ∧
    (∀ (a : ℝ) (r : ℕ),
      (∑ j ∈ Finset.range r, (1 / (a + (j : ℝ) * 0) ^ 3)) = (r : ℝ) / a ^ 3) := by
  refine ⟨fun β ↦ wilsonPartition4D_pos SU2Group
      (continuous_charPlaq SU2Group su2FundRep) β (cube4 2),
    ⟨fejerCellFormSq4D_bounds_and_nyquist_kill.2.2.1 0,
      fejerCellFormSq4D_bounds_and_nyquist_kill.2.2.2⟩,
    fun a r ↦ ?_⟩
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end

end Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D
