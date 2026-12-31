/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

/-!
# Zero-Potential Bernstein / Poincaré Shell MGF & `16 ^ (-K m)` Macroscopic Top Squeeze (`ZPBP`)

Eliminates the auxiliary Riccati potential `V` (`V ≡ 0`) and eliminates any dependence on the
macroscopic constant `C_macro` at `R_top ∈ [M_m / 16, M_m / 8)` in `HTEC4`
(`spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp`):

1. **`ZPBP1` (`uvRadius_div_dyadicTopSixteenth_pow4_le`,
   `macro_top_scale_eventually_le_half_uv_scale`):**
   Whenever `3 ≤ K m` and `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16`, the ratio between the
   UV test radius `R` and the dyadic cascade top `R_top := dyadicTopSixteenth M_m R hR1 ≥ M_m / 16`
   satisfies
   `((R : ℝ) / (R_top : ℝ)) ^ 4 ≤ (δ_uv / (2 * ℓ_conf)) ^ 4 * (1 / 16 : ℝ) ^ (K m)`.
   Consequently, for **every** `Tendsto K atTop atTop` and **every** `C_macro : ℝ`, eventually in
   `m`, `C_macro / (R_top : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (F.c_R * C_ann₀) / (R : ℝ) ^ 4` uniformly!
2. **`ZPBP2` (`ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half`,
   `ymExpect4D_exp_terminal_ballIncrement_le_two_of_bernstein`,
   `ymExpect4D_exp_terminal_ballIncrement_le_two_of_poincare`):**
   By `HTEC1d` (`ballCondExpect_eq_ymExpect4D_of_half_side_le` at `r = M / 2`), the terminal
   expectation `ymExpect4D (exp(t * ballIncrement R_top (M / 2)))` equals `ballCondExpect (M / 2)`
   identically, so `SH2` (conditional Bernstein, yielding `≤ 5 / 4 ≤ 2`) and `SH3` (derivative-free
   Bobkov–Ledoux halving, yielding `≤ exp(1 / 2) ≤ 2`) discharge `HTEC4`'s terminal `≤ 2` step with
   zero good-event conditioning at `R_top` (preserving `SCHF4`).
3. **`ZPBP3` (`zeroPotential_bernstein_shells_and_macro_top_discharges_hoffB`):**
   Complete `V`-free, `(m ≤ K m)`-free, `M_bad`-free, `C_macro`-insensitive reduction of `hmgf`,
   `hann_uv`, and linear-`k!` & `(k!) ^ 2` `hoffB` (`SCHF3c`) solely to single-shell conditional
   Bernstein moments on `evenCollarBandGoodEvent4D` (`R ≤ r < M_m / 16`) + `O(R_top ^ (-4))`
   macroscopic moments at `R_top` with arbitrary constant `C_macro`.
4. **`ZPBP4` (`terminal_ballIncrement_exp_le_two_of_bdd`):**
   Unconditional `cube4 M` proof of `ymExpect4D (exp(t * ballIncrement R_top (M / 2))) ≤ 2`
   under bounded increment amplitude (`Rule 15.6`).

## What this file does not prove

* Does not prove unconditionally the `O(r ^ (-4))` conditional Bernstein moments on
  `evenCollarBandGoodEvent4D` above `(β / (1 + log β)) ^ (1 / 4)` or the `O(R_top ^ (-4))`
  macroscopic moments at `R_top`. Moreover, because `evenCollarBandGoodEvent4D` reads links at
  distance `≥ 2 * r + 3` while `CL2` (`ballCondExpect_ballIncrement_fn_congr_outerCollar`) shows
  the conditional shell law depends only on `≤ 2 * r + 2`, at `V = 0` a shell bound on
  `evenCollarBandGoodEvent4D` is equivalent to an unconditioned shell bound (`§9AU`, `5425a96616`).
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved; the 4D continuum
  Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.ContinuumRungBridge4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

noncomputable section

/-! ## Section 1 (`ZPBP1`): `16 ^ (-K m)` UV-to-Macroscopic Ratio Squeeze at `R_top ≥ M_m / 16` -/

/-- **`ZPBP1a` (`uvRadius_div_dyadicTopSixteenth_pow4_le`).**
    Whenever `3 ≤ K m` and `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16`, the fourth power of
    the ratio between `R` and `R_top := dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1` decays
    exponentially in `K m`:
    `((R : ℝ) / (R_top : ℝ)) ^ 4 ≤ (δ_uv / (2 * ℓ_conf)) ^ 4 * (1 / 16 : ℝ) ^ (K m)`. -/
theorem uvRadius_div_dyadicTopSixteenth_pow4_le
    {ℓ_conf δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 ≤ δ_uv)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m R : ℕ) (hR1 : 1 ≤ R)
    (hK3 : 3 ≤ K m)
    (hRa : (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16) :
    ((R : ℝ) / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ)) ^ 4 ≤
      (δ_uv / (2 * ℓ_conf)) ^ 4 * (1 / 16 : ℝ) ^ (K m) := by
  set N_m : ℕ := dyadicConfBase M₁ m
  have hN_pos_nat : 0 < N_m :=
    Nat.mul_pos (pow_pos two_pos m) (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hN_pos : (0 : ℝ) < (N_m : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hR_le : (R : ℝ) ≤ (δ_uv / (16 * ℓ_conf)) * (N_m : ℝ) := by
    unfold twoLoopSpacing at hRa
    have h1 : (R : ℝ) * ℓ_conf / (N_m : ℝ) ≤ δ_uv / 16 := by rwa [mul_div_assoc]
    have h2 : (R : ℝ) * ℓ_conf ≤ (δ_uv / 16) * (N_m : ℝ) := (div_le_iff₀ hN_pos).mp h1
    have h3 : (R : ℝ) * ℓ_conf ≤ ((δ_uv / (16 * ℓ_conf)) * (N_m : ℝ)) * ℓ_conf := by
      calc (R : ℝ) * ℓ_conf ≤ (δ_uv / 16) * (N_m : ℝ) := h2
        _ = ((δ_uv / (16 * ℓ_conf)) * (N_m : ℝ)) * ℓ_conf := by field_simp
    exact le_of_mul_le_mul_right h3 hℓ
  have hcut_eq : twoLoopTorusSide M₁ K m / 16 = 2 ^ (K m - 3) * N_m := by
    unfold twoLoopTorusSide
    have hk_split : K m = (K m - 3) + 3 := by omega
    have h16 : 2 * (2 ^ K m * N_m) = 16 * (2 ^ (K m - 3) * N_m) := by
      conv_lhs => rw [hk_split, pow_add]
      ring
    rw [h16]
    exact Nat.mul_div_right _ (by decide : 0 < 16)
  have htop_ge_nat : 2 ^ (K m - 3) * N_m ≤
      dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 := by
    dsimp only [dyadicTopSixteenth]
    rw [← hcut_eq]
    exact cutoff_le_two_pow_dyadicStepsTo hR1 _
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ (K m - 3) * (N_m : ℝ) := by positivity
  have htop_ge : (2 : ℝ) ^ (K m - 3) * (N_m : ℝ) ≤
      (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) := by
    exact_mod_cast htop_ge_nat
  have htop_pos : (0 : ℝ) < (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) :=
    lt_of_lt_of_le hbase_pos htop_ge
  have hdiv_le : (R : ℝ) / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) ≤
      (δ_uv / (2 * ℓ_conf)) * (1 / 2 : ℝ) ^ (K m) := by
    rw [div_le_iff₀ htop_pos]
    have h2K : (2 : ℝ) ^ (K m - 3) * 16 = 2 * (2 : ℝ) ^ (K m) := by
      have hk_split : K m = (K m - 3) + 3 := by omega
      conv_rhs => rw [hk_split, pow_add]
      ring
    have hrhs_ge : (δ_uv / (16 * ℓ_conf)) * (N_m : ℝ) ≤
        ((δ_uv / (2 * ℓ_conf)) * (1 / 2 : ℝ) ^ (K m)) *
          ((2 : ℝ) ^ (K m - 3) * (N_m : ℝ)) := by
      refine le_of_eq ?_
      have hhalf_pow : (1 / 2 : ℝ) ^ (K m) * (2 : ℝ) ^ (K m - 3) = 1 / 8 := by
        have hk_split : K m = (K m - 3) + 3 := by omega
        rw [hk_split, pow_add]
        have h1 : (1 / 2 : ℝ) ^ (K m - 3) * (2 : ℝ) ^ (K m - 3) = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ (K m - 3) * (1 / 2 : ℝ) ^ 3 * (2 : ℝ) ^ (K m - 3)
            = ((1 / 2 : ℝ) ^ (K m - 3) * (2 : ℝ) ^ (K m - 3)) * (1 / 2 : ℝ) ^ 3 := by ring
          _ = 1 / 8 := by rw [h1]; norm_num
      calc (δ_uv / (16 * ℓ_conf)) * (N_m : ℝ)
          = (δ_uv / (2 * ℓ_conf)) * (1 / 8) * (N_m : ℝ) := by ring
        _ = (δ_uv / (2 * ℓ_conf)) *
              ((1 / 2 : ℝ) ^ (K m) * (2 : ℝ) ^ (K m - 3)) * (N_m : ℝ) := by
              rw [← hhalf_pow]
        _ = ((δ_uv / (2 * ℓ_conf)) * (1 / 2 : ℝ) ^ (K m)) *
              ((2 : ℝ) ^ (K m - 3) * (N_m : ℝ)) := by ring
    exact hR_le.trans (hrhs_ge.trans (mul_le_mul_of_nonneg_left htop_ge (by positivity)))
  have hp4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg R) htop_pos.le) hdiv_le 4
  refine hp4.trans_eq ?_
  rw [mul_pow, ← pow_mul]
  congr 1
  rw [mul_comm (K m) 4, pow_mul]
  norm_num

/-- **`ZPBP1b` (`macro_top_scale_eventually_le_half_uv_scale`).**
    For **every** `Tendsto K atTop atTop`, **every** `C_macro : ℝ`, and **every** `C_sh > 0`,
    eventually in `m : ℕ`, every UV radius `1 ≤ R` with `(R : ℝ) * a_m ≤ δ_uv / 16` satisfies
    `C_macro / (R_top : ℝ) ^ 4 ≤ (1 / 2) * C_sh / (R : ℝ) ^ 4`! -/
theorem macro_top_scale_eventually_le_half_uv_scale
    {ℓ_conf δ_uv C_sh : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 ≤ δ_uv) (hC_sh : 0 < C_sh)
    (C_macro : ℝ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      C_macro / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) ^ 4 ≤
        (1 / 2 : ℝ) * C_sh / (R : ℝ) ^ 4 := by
  set C_pos : ℝ := max C_macro 0
  have hCp_nn : 0 ≤ C_pos := le_max_right _ _
  have htend0 : Tendsto (fun k : ℕ ↦
      C_pos * (δ_uv / (2 * ℓ_conf)) ^ 4 * (1 / 16 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).const_mul (C_pos * (δ_uv / (2 * ℓ_conf)) ^ 4)
  have hev_k := (htend0.eventually (gt_mem_nhds (half_pos hC_sh))).and (eventually_ge_atTop 3)
  filter_upwards [hK_top.eventually hev_k] with m ⟨hsmall, hK3⟩ R hR1 hRa
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  set R_top : ℕ := dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1
  have htop_pos_nat : 0 < R_top :=
    Nat.mul_pos (pow_pos two_pos _) hR1
  have htop_pos : (0 : ℝ) < (R_top : ℝ) := Nat.cast_pos.mpr htop_pos_nat
  have hsq := uvRadius_div_dyadicTopSixteenth_pow4_le hℓ hδ M₁ K m R hR1 hK3 hRa
  have hmul1 : C_pos * ((R : ℝ) / (R_top : ℝ)) ^ 4 ≤ (1 / 2 : ℝ) * C_sh := by
    have hm := mul_le_mul_of_nonneg_left hsq hCp_nn
    linarith [hsmall]
  have hmul2 : C_macro * ((R : ℝ) / (R_top : ℝ)) ^ 4 ≤ (1 / 2 : ℝ) * C_sh :=
    (mul_le_mul_of_nonneg_right (le_max_left C_macro 0) (by positivity)).trans hmul1
  rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos htop_pos 4)] at hmul2
  rw [div_le_div_iff₀ (pow_pos htop_pos 4) (pow_pos hR_pos 4)]
  linarith

/-! ## Section 2 (`ZPBP2`): Terminal `ymExpect4D ≤ 2` via `HTEC1d` + `SH2` / `SH3` (`V ≡ 0`) -/

/-- **`ZPBP2a` (`ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half`).**
    Exact identity: at `r₂ = M / 2`, `ymExpect4D (exp(t * ballIncrement R_top (M / 2) z Φ))` equals
    `ballCondExpect M (M / 2) z (exp(t * ballIncrement R_top (M / 2) z Φ)) W` for every `W`. -/
theorem ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R_top : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (t : ℝ) (W : Link4D (cube4 M) → G) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) =
      ballCondExpect G s β M (M / 2) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) W := by
  have hinc : Continuous (ballIncrement G s β M R_top (M / 2) z Φ) :=
    continuous_ballIncrement G hs β R_top (M / 2) z hΦ
  exact (ballCondExpect_eq_ymExpect4D_of_half_side_le G hs β (r := M / 2) le_rfl z
    (Real.continuous_exp.comp (continuous_const.mul hinc)) W).symm

/-- **`ZPBP2b` (`ymExpect4D_exp_terminal_ballIncrement_le_two_of_bernstein`).**
    Global Bernstein discharge of `HTEC4`'s terminal `≤ 2` bound (`V ≡ 0`, zero good-event
    conditioning at `R_top`, preserving `SCHF4`): if `R_top ≤ M / 2`, `|Φ U| ≤ B_Φ`, and the global
    moments satisfy
    `ymExpect4D (|ballIncrement R_top (M / 2)| ^ k) ≤ (k! / 2) * v_top ^ 2 * b_top ^ (k - 2)`
    with `v_top ≤ C_sh / (2 * R ^ 4)` and `b_top ≤ C_sh / (2 * R ^ 4)`, then for every `t` with
    `|t| * C_sh ≤ R ^ 4`, `ymExpect4D (exp(t * ballIncrement R_top (M / 2))) ≤ 5 / 4 ≤ 2`! -/
theorem ymExpect4D_exp_terminal_ballIncrement_le_two_of_bernstein
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R_top : ℕ} [NeZero M]
    (hR1 : 1 ≤ R) (hRtop_le : R_top ≤ M / 2)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB₀ : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ)
    {C_sh v_top b_top t : ℝ} (_hC_sh : 0 < C_sh) (hv0 : 0 ≤ v_top) (hb0 : 0 ≤ b_top)
    (hv_le : v_top ≤ (1 / 2 : ℝ) * C_sh / (R : ℝ) ^ 4)
    (hb_le : b_top ≤ (1 / 2 : ℝ) * C_sh / (R : ℝ) ^ 4)
    (ht : |t| * C_sh ≤ (R : ℝ) ^ 4)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ymExpect4D G s β (cube4 M)
        (fun V ↦ |ballIncrement G s β M R_top (M / 2) z Φ V| ^ k) ≤
          ((k.factorial : ℝ) / 2) * v_top ^ 2 * b_top ^ (k - 2)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) ≤ 5 / 4 ∧
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) ≤ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos hR_pos 4
  have htb_half : |t| * b_top ≤ 1 / 2 := by
    calc |t| * b_top
        ≤ |t| * ((1 / 2 : ℝ) * C_sh / (R : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hb_le (abs_nonneg t)
      _ = (1 / 2 : ℝ) * (|t| * C_sh) / (R : ℝ) ^ 4 := by ring
      _ ≤ (1 / 2 : ℝ) * (R : ℝ) ^ 4 / (R : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hR4_pos.le
      _ = 1 / 2 := by field_simp
  have htv_half : |t| * v_top ≤ 1 / 2 := by
    calc |t| * v_top
        ≤ |t| * ((1 / 2 : ℝ) * C_sh / (R : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hv_le (abs_nonneg t)
      _ = (1 / 2 : ℝ) * (|t| * C_sh) / (R : ℝ) ^ 4 := by ring
      _ ≤ (1 / 2 : ℝ) * (R : ℝ) ^ 4 / (R : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hR4_pos.le
      _ = 1 / 2 := by field_simp
  have hinc : Continuous (ballIncrement G s β M R_top (M / 2) z Φ) :=
    continuous_ballIncrement G hs β R_top (M / 2) z hΦ
  have hmom_cond : ∀ k : ℕ, 2 ≤ k →
      ballCondExpect G s β M (M / 2) z
        (fun V ↦ |ballIncrement G s β M R_top (M / 2) z Φ V| ^ k) 1 ≤
          ((k.factorial : ℝ) / 2) * v_top ^ 2 * b_top ^ (k - 2) := fun k hk ↦
    (ballCondExpect_eq_ymExpect4D_of_half_side_le G hs β (r := M / 2) le_rfl z
      (Φ := fun V ↦ |ballIncrement G s β M R_top (M / 2) z Φ V| ^ k)
      (hinc.abs.pow k) 1).trans_le (hmom k hk)
  have hsh2 := (ballCondExpect_exp_ballIncrement_le_of_bernstein_moments G hs β hRtop_le z hΦ
    hB₀ hΦ_bdd hv0 hb0 (by linarith) 1 hmom_cond).1
  rw [← ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half G hs β z hΦ t 1] at hsh2
  have htv2 : t ^ 2 * v_top ^ 2 ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) htv_half 2
    rw [mul_pow, sq_abs] at hsq
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hdenom : 1 ≤ 2 * (1 - |t| * b_top) := by linarith
  have hfrac : t ^ 2 * v_top ^ 2 / (2 * (1 - |t| * b_top)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h54 : ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) ≤ 5 / 4 := by
    linarith
  exact ⟨h54, by linarith⟩

/-- **`ZPBP2c` (`ymExpect4D_exp_terminal_ballIncrement_le_two_of_poincare`).**
    Global derivative-free Bobkov–Ledoux Poincaré discharge of `HTEC4`'s terminal `≤ 2` bound
    (`V ≡ 0`). -/
theorem ymExpect4D_exp_terminal_ballIncrement_le_two_of_poincare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R_top : ℕ} [NeZero M]
    (hR1 : 1 ≤ R) (hRtop_le : R_top ≤ M / 2)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB₀ : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ)
    {C_sh t : ℝ} (hC_sh : 0 < C_sh) (ht : |t| * C_sh ≤ (R : ℝ) ^ 4)
    (hpoinc : ∀ u : ℝ, |u| ≤ (Real.sqrt ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2))⁻¹ →
      ymExpect4D G s β (cube4 M)
        (fun V ↦ Real.exp (u * ballIncrement G s β M R_top (M / 2) z Φ V)) -
        (ymExpect4D G s β (cube4 M)
          (fun V ↦ Real.exp ((u / 2) * ballIncrement G s β M R_top (M / 2) z Φ V))) ^ 2 ≤
        (((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2) / 4) * u ^ 2 *
          ymExpect4D G s β (cube4 M)
            (fun V ↦ Real.exp (u * ballIncrement G s β M R_top (M / 2) z Φ V))) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) ≤ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos hR_pos 4
  set v : ℝ := (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hvt2 : v * t ^ 2 ≤ 1 / 2 := by
    have hdiv : |t| * (C_sh / (R : ℝ) ^ 4) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hR4_pos]; exact ht
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    rw [mul_pow, sq_abs] at hsq
    dsimp [v]
    linarith
  have ht_inv : |t| ≤ (Real.sqrt v)⁻¹ := by
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    by_cases ht0 : t = 0
    · rw [ht0, abs_zero]
      positivity
    · rw [le_inv_comm₀ (abs_pos.mpr ht0) hsqrt_pos]
      have hsq : (Real.sqrt v * |t|) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hv_pos.le, sq_abs]
        linarith
      by_contra hlt
      push Not at hlt
      have hgt1 : 1 < Real.sqrt v * |t| := (inv_lt_iff_one_lt_mul₀ (abs_pos.mpr ht0)).mp hlt
      nlinarith
  have hpoinc_cond : ∀ u : ℝ, |u| ≤ (Real.sqrt v)⁻¹ →
      ballCondExpect G s β M (M / 2) z
        (fun V ↦ Real.exp (u * ballIncrement G s β M R_top (M / 2) z Φ V)) 1 -
        (ballCondExpect G s β M (M / 2) z
          (fun V ↦ Real.exp ((u / 2) * ballIncrement G s β M R_top (M / 2) z Φ V)) 1) ^ 2 ≤
        (v / 4) * u ^ 2 * ballCondExpect G s β M (M / 2) z
          (fun V ↦ Real.exp (u * ballIncrement G s β M R_top (M / 2) z Φ V)) 1 := fun u hu ↦ by
    rw [← ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half G hs β z hΦ u 1,
      ← ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half G hs β z hΦ (u / 2) 1]
    exact hpoinc u hu
  have hsh3 := ballCondExpect_exp_ballIncrement_le_of_poincare G hs β hRtop_le z hΦ
    hB₀ hΦ_bdd hv_pos ht_inv 1 hpoinc_cond
  rw [← ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half G hs β z hΦ t 1] at hsh3
  have hexp_le2 : Real.exp (v * t ^ 2) ≤ 2 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc Real.exp (v * t ^ 2)
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (hvt2.trans hlog2)
      _ = 2 := Real.exp_log two_pos
  exact hsh3.trans hexp_le2

/-! ## Section 3 (`ZPBP3`): `V`-Free, `C_macro`-Free Bernstein Master Synthesis for `hoffB` -/

/-- **`ZPBP3` (`zeroPotential_bernstein_shells_and_macro_top_discharges_hoffB`).**
    Complete `V`-free (`V ≡ 0`), `(m ≤ K m)`-free, `M_bad`-free, and `C_macro`-insensitive
    reduction of `hmgf`, `hann_uv`, and linear-`k!` & `(k!) ^ 2` `hoffB` (`SCHF3c`) for **every**
    `Tendsto K atTop atTop` and **every** `Tendsto β_sc atTop atTop`: requires ONLY
    (1) conditional Bernstein moments at scale `r ^ (-4)` on `evenCollarBandGoodEvent4D` for
        `R ≤ r < M_m / 16` (`CL2` 2-link outer collar), and
    (2) global macroscopic Bernstein moments at `R_top` with **any** fixed constant `C_macro`! -/
theorem zeroPotential_bernstein_shells_and_macro_top_discharges_hoffB
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band C_macro : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band → 0 ≤ C_macro →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
            ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
            ∀ k : ℕ, 2 ≤ k →
              ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                (fun V ↦ |ballIncrement G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  r (2 * r) 0 (plaqCubeCellField F.wilsonPlaq 0) V| ^ k) W ≤
                ((k.factorial : ℝ) / 2) *
                  (((1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2) *
                  ((1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ (k - 2)) ∧
          (∀ k : ℕ, 2 ≤ k →
            ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun V ↦ |ballIncrement G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1)
                (twoLoopTorusSide M₁ K m / 2) 0
                (plaqCubeCellField F.wilsonPlaq 0) V| ^ k) ≤
              ((k.factorial : ℝ) / 2) *
                ((C_macro / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) ^ 4) ^ 2) *
                (C_macro / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) ^ 4) ^
                  (k - 2))) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (1 ≤ halfTorusHoffBConst M_mgf C_ann₀ δ_uv ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                (halfTorusHoffBConst M_mgf C_ann₀ δ_uv) ^ k *
                  (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                (halfTorusHoffBConst M_mgf C_ann₀ δ_uv) ^ k *
                  (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hHTEC⟩ := spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band C_macro}
    hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band hCm_nn {M₁} _ {K} hK_top {β_sc} hβ_top hbern ↦ ?_⟩
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have hs_bdd : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := by
    intro u
    change |charPlaq G F.rep u| ≤ charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep u
  have hmacro_sq := macro_top_scale_eventually_le_half_uv_scale hℓ huv_pos.le hcR C_macro M₁ hK_top
  have huv_lt : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      R < torusSixteenthCutoff M₁ K m := by
    let η : ℝ := δ_uv / (16 * ℓ_conf)
    filter_upwards [hK_top.eventually_ge_atTop (Nat.ceil η + 4)] with m hmK R hRa
    let N_m : ℕ := dyadicConfBase M₁ m
    have hN_pos : (0 : ℝ) < (N_m : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (pow_pos two_pos m) (Nat.pos_of_ne_zero (NeZero.ne M₁)))
    have hR_le : (R : ℝ) ≤ η * (N_m : ℝ) := by
      unfold twoLoopSpacing at hRa
      have h1 : (R : ℝ) * ℓ_conf / (N_m : ℝ) ≤ δ_uv / 16 := by rwa [mul_div_assoc]
      have h2 := (div_le_iff₀ hN_pos).mp h1
      have h3 : (R : ℝ) * ℓ_conf ≤ (η * (N_m : ℝ)) * ℓ_conf := by
        dsimp [η]; calc (R : ℝ) * ℓ_conf ≤ (δ_uv / 16) * (N_m : ℝ) := h2
          _ = (δ_uv / (16 * ℓ_conf) * (N_m : ℝ)) * ℓ_conf := by field_simp
      exact le_of_mul_le_mul_right h3 hℓ
    have hpow_ge : 8 * (Nat.ceil η + 1) ≤ 2 ^ K m := by
      have h1 : ∀ n : ℕ, 8 * (n + 1) ≤ 2 ^ (n + 4) := fun n ↦ by
        induction n with
        | zero => decide
        | succ j ih =>
          rw [show j + 1 + 4 = (j + 4) + 1 by omega, pow_succ]
          have hpos : 16 ≤ 2 ^ (j + 4) := by
            rw [pow_add]
            have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
            omega
          omega
      exact (h1 (Nat.ceil η)).trans (Nat.pow_le_pow_right (by decide) hmK)
    have hcut_ge : (Nat.ceil η + 1) * N_m ≤ torusSixteenthCutoff M₁ K m := by
      unfold torusSixteenthCutoff twoLoopTorusSide
      have hmul : 16 * ((Nat.ceil η + 1) * N_m) ≤ 2 * (2 ^ K m * N_m) := by
        calc 16 * ((Nat.ceil η + 1) * N_m)
            = 2 * ((8 * (Nat.ceil η + 1)) * N_m) := by ring
          _ ≤ 2 * (2 ^ K m * N_m) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N_m hpow_ge)
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by linarith [hmul])
    have hlt_real : (R : ℝ) < (torusSixteenthCutoff M₁ K m : ℝ) := by
      have hceil_lt : η < ((Nat.ceil η + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil η]
      calc (R : ℝ) ≤ η * (N_m : ℝ) := hR_le
        _ < ((Nat.ceil η + 1 : ℕ) : ℝ) * (N_m : ℝ) := mul_lt_mul_of_pos_right hceil_lt hN_pos
        _ = (((Nat.ceil η + 1) * N_m : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (torusSixteenthCutoff M₁ K m : ℝ) := Nat.cast_le.mpr hcut_ge
    exact_mod_cast hlt_real
  refine hHTEC F hplaq hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band hK_top hβ_top ?_
  filter_upwards [hbern, hmacro_sq, huv_lt] with m hm hmsq huv_m R hR1 hbig hRa
  obtain ⟨hsh_m, htop_m⟩ := hm R hR1 hbig hRa
  let M_m : ℕ := twoLoopTorusSide M₁ K m
  have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m))) :=
    continuous_plaqCubeCellField hs 0
  have hψ_bdd : ∀ U : Link4D (cube4 M_m) → G,
      |plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m)) U| ≤ 1 :=
    fun U ↦ abs_plaqCubeCellField_le F.wilsonPlaq hs_bdd hs1_pos 0 U
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ continuous_const, fun _ ↦ rfl, ?_, ?_⟩
  · intro r hr1 hr2 t ht W hW
    simp only [add_zero]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (hR1.trans hr1)
    have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos hr_pos 4
    set b_r : ℝ := (1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4
    have hb_nn : 0 ≤ b_r := by dsimp [b_r]; positivity
    have htb_half : |t| * b_r ≤ 1 / 2 := by
      dsimp [b_r]
      calc |t| * ((1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4)
          = (1 / 2 : ℝ) * (|t| * (F.c_R * C_ann₀)) / (r : ℝ) ^ 4 := by ring
        _ ≤ (1 / 2 : ℝ) * (r : ℝ) ^ 4 / (r : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hr4_pos.le
        _ = 1 / 2 := by field_simp
    have hsh2 := (ballCondExpect_exp_ballIncrement_le_of_bernstein_moments G hs (β_sc m)
      (by omega : r ≤ 2 * r) 0 hψ0 zero_le_one hψ_bdd hb_nn hb_nn (by linarith) W
      (hsh_m r hr1 hr2 W hW)).2
    refine hsh2.trans (Real.exp_le_exp.mpr ?_)
    have hdenom : 1 ≤ 2 * (1 - |t| * b_r) := by linarith
    have hdiv_le : t ^ 2 * b_r ^ 2 / (2 * (1 - |t| * b_r)) ≤ t ^ 2 * b_r ^ 2 :=
      div_le_self (by positivity) hdenom
    have hbr2 : t ^ 2 * b_r ^ 2 ≤ (1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 := by
      dsimp [b_r]
      have hnonneg : 0 ≤ ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 := by positivity
      calc t ^ 2 * ((1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2
          = (1 / 4 : ℝ) * (((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2) := by linarith
        _ = (1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 := by ring
    exact hdiv_le.trans hbr2
  · intro t ht
    simp only [add_zero]
    have hR_lt : R < M_m / 16 := huv_m R hRa
    have hRtop_le : dyadicTopSixteenth M_m R hR1 ≤ M_m / 2 :=
      (dyadicTop_in_sixteenth_to_eighth hR1 hR_lt).2.2.1
    set v_m : ℝ := C_macro / (dyadicTopSixteenth M_m R hR1 : ℝ) ^ 4
    have hvm_nn : 0 ≤ v_m := div_nonneg hCm_nn (by positivity)
    have hvm_le : v_m ≤ (1 / 2 : ℝ) * (F.c_R * C_ann₀) / (R : ℝ) ^ 4 := hmsq R hR1 hRa
    exact (ymExpect4D_exp_terminal_ballIncrement_le_two_of_bernstein G hs (β_sc m)
      hR1 hRtop_le 0 hψ0 zero_le_one hψ_bdd hcR hvm_nn hvm_nn hvm_le hvm_le ht htop_m).2

/-! ## Section 4 (`ZPBP4`): Rule 15.6 Unconditional Terminal `ymExpect4D ≤ 2` Bound -/

/-- **`ZPBP4` (`terminal_ballIncrement_exp_le_two_of_bdd`, Rule 15.6).**
    Unconditional terminal MGF bound on `cube4 M`: whenever
    `|ballIncrement R_top (M / 2) z Φ V| ≤ B_top`, `B_top ≤ C_sh / R ^ 4`, and `|t| * C_sh ≤ R ^ 4`,
    `HTEC1d` + `SH1` prove `ymExpect4D (exp(t * ballIncrement R_top (M / 2) z Φ)) ≤ 2`! -/
theorem terminal_ballIncrement_exp_le_two_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R_top : ℕ} [NeZero M]
    (hR1 : 1 ≤ R) (hRtop_le : R_top ≤ M / 2)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {C_sh B_top t : ℝ} (_hC_sh : 0 < C_sh) (hB0 : 0 ≤ B_top)
    (hB_le : B_top ≤ C_sh / (R : ℝ) ^ 4)
    (hbdd : ∀ V : Link4D (cube4 M) → G,
      |ballIncrement G s β M R_top (M / 2) z Φ V| ≤ B_top)
    (ht : |t| * C_sh ≤ (R : ℝ) ^ 4) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) z Φ U)) ≤ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos hR_pos 4
  rw [ymExpect4D_exp_terminal_ballIncrement_eq_ballCondExpect_half G hs β z hΦ t 1]
  have hsh1 := ballCondExpect_exp_ballIncrement_le_of_bdd G hs β hRtop_le z hΦ hB0 hbdd t 1
  have htB : |t| * B_top ≤ 1 := by
    calc |t| * B_top ≤ |t| * (C_sh / (R : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hB_le (abs_nonneg t)
      _ = (|t| * C_sh) / (R : ℝ) ^ 4 := by ring
      _ ≤ 1 := (div_le_one hR4_pos).mpr ht
  have hsq : (1 / 2 : ℝ) * B_top ^ 2 * t ^ 2 ≤ 1 / 2 := by
    have hp := pow_le_pow_left₀ (by positivity) htB 2
    rw [mul_pow, sq_abs] at hp
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hsh1.trans ((Real.exp_le_exp.mpr (hsq.trans hlog2)).trans_eq (Real.exp_log two_pos))

end

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D
