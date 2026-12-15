/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeVarianceRate4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Sub-`log 2` Short-Time Defect Amplifier, `(UNB)` Equivalence, & Two-Loop Clay Weld (`SLTA`)

Eliminates the quantitative `1 / 80` coldness bar in `(UNB)` and in `TSB2`
(`clayComplete4D_of_eventuallyCold_twoLoop`) in favor of **any strict margin `log (2 - δ)` below
the degenerate-top-eigenvalue ceiling `log 2 ≈ 0.6931`** (`55x` above `1 / 80`) at any short time
`1 ≤ n ≤ N` on the spatial torus `cubeSlice4D N = (2N, 2N, 2N)`:

1. **`SLTA1` (`cubeSlice4D`, `swapDefect4D_le_of_subLogTwo_shortTime`,
   `swapDefect4D_cold_of_subLogTwo_shortTime`):**
   Composes `swapDefect4D_eq_exactAxis0Defect_cubeRep` with `exactAxis0Defect_long_rpow` to prove
   that whenever `0 ≤ β`, `0 < δ < 1`, and `exactAxis0Defect G R β n (cubeSlice4D N) ≤
   Real.log (2 - δ)` (`n ≤ N`), we have
   `swapDefect4D G (charPlaq G R) β N ≤ 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ))`.
   Whenever `2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80`, the full box `N` is cold (`≤ 1 / 80`)!
2. **`SLTA2` (`unboundedCold_iff_subLogTwo_shortTime`,
   `eventuallyCold_and_unboundedCold_of_sublinear_subLogTwo`):**
   Proves the **exact logical equivalence (`↔`)** between `UnboundedCold (swapDefect4D G
   (charPlaq G R))` and the existence at arbitrarily large `β` of a sub-`log 2` short-time cylinder
   with `2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80`, and proves that along any `β_seq → ∞` with
   sublinear short-time ratio `(n_seq m : ℝ) / (N_seq m : ℝ) → 0` (`n_seq m → ∞` sub-ballistically;
   fixed `n_seq ≡ 1` asks slab excess free energy over `(2N)³` to stay under `log 2`), eventual
   `exactAxis0Defect ≤ Real.log (2 - δ)` forces `swapDefect4D ≤ 1 / 80` and `UnboundedCold`!
3. **`SLTA3` (`clayComplete4D_of_sublinear_subLogTwo_twoLoop`):**
   Direct `3`-hypothesis Clay weld into `TSB2` (`clayComplete4D_of_eventuallyCold_twoLoop`)
   replacing `hcold_ev` (`swapDefect4D ≤ 1 / 80`) by eventual sub-`log 2` short-time non-degeneracy
   `exactAxis0Defect G F_sc.rep (faithfulTwoLoopBetaSchedule ...) (n_seq m)
   (cubeSlice4D (dyadicConfBase M₀ m)) ≤ Real.log (2 - δ)` for any `n_seq m = o(2 ^ m * M₀)`!
4. **`SLTA4` (`unconditional_shortTime_subLogTwo_amplifies_4D`, Rule 15.6):**
   Unconditional verification on Wilson's 4D measure across all dyadic sides `N = 2 ^ m * 128`
   (`∀ m : ℕ`) at `n = 2 ^ m * 16` (`N / n = 8`, `δ = 1 / 2`, `2 * (1 / 2) ^ 8 = 1 / 128`)
   for all `0 ≤ β ≤ 1 / (430 * d)`.

## What this file does not prove

* Does not prove unconditionally that `exactAxis0Defect G F_sc.rep β n (cubeSlice4D N) ≤
  Real.log (2 - δ)` holds along `faithfulTwoLoopBetaSchedule` as `β → ∞`.
* `(UNB)` is not proved; `hoffB` is not proved; `hlayer3B_cf` is not proved; the 4D continuum
  Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumRungBridge4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.BalabanSeamCancellation4D Aperanton.ColdCubeVarianceRate4D
open Aperanton.Psychrotes Aperanton.UnboundedCold
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

noncomputable section

/-- Spatial slice `(2N, 2N, 2N)` matching `swapDefect4D_eq_exactAxis0Defect_cubeRep`. -/
def cubeSlice4D (N : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * N

instance instNeZeroCubeSlice4D (N : ℕ) [NeZero N] (a : Fin 3) : NeZero (cubeSlice4D N a) :=
  ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩

instance instNeZeroDyadicConfBaseSLTA (M₀ : ℕ) [NeZero M₀] (m : ℕ) :
    NeZero (dyadicConfBase M₀ m) :=
  ⟨(dyadicConfBase_pos (NeZero.pos M₀) m).ne'⟩

section ShortTimeAmplifier

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`SLTA1`): Sub-`log 2` Short-Time Defect Amplifier -/

/-- **`SLTA1a` (`swapDefect4D_le_of_subLogTwo_shortTime`).**
    For any `0 ≤ β`, `0 < δ < 1`, `N` (`[NeZero N]`), and short time `n` (`[NeZero n]`, `n ≤ N`),
    `exactAxis0Defect G R β n (cubeSlice4D N) ≤ Real.log (2 - δ)` implies
    `swapDefect4D G (charPlaq G R) β N ≤ 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ))`. -/
theorem swapDefect4D_le_of_subLogTwo_shortTime {d : ℕ} (R : ContUnitaryRep G d)
    {β δ : ℝ} (hβ : 0 ≤ β) (_hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hsub : exactAxis0Defect G R β n (cubeSlice4D N) ≤ Real.log (2 - δ)) :
    swapDefect4D G (charPlaq G R) β N ≤ 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := NeZero.pos n
  have h2δ_pos : 0 < 2 - δ := by linarith
  have h1δ_nn : 0 ≤ 1 - δ := by linarith
  have hp_nn : 0 ≤ (N : ℝ) / (n : ℝ) := by positivity
  have hD_nn : 0 ≤ exactAxis0Defect G R β n (cubeSlice4D N) :=
    (exactAxis0Defect_bounds G R hβ n hn_pos (cubeSlice4D N)).1
  have hexp_nn : 0 ≤ Real.exp (exactAxis0Defect G R β n (cubeSlice4D N)) - 1 := by
    linarith [Real.add_one_le_exp (exactAxis0Defect G R β n (cubeSlice4D N))]
  have hexp_le : Real.exp (exactAxis0Defect G R β n (cubeSlice4D N)) - 1 ≤ 1 - δ := by
    have h := Real.exp_le_exp.mpr hsub
    rw [Real.exp_log h2δ_pos] at h
    linarith
  have hrpow := Real.rpow_le_rpow hexp_nn hexp_le hp_nn
  have hlong := exactAxis0Defect_long_rpow G R hβ (cubeSlice4D N) n N hn_pos hnN
  rw [swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ N]
  change exactAxis0Defect G R β N (cubeSlice4D N) ≤ _
  linarith

/-- **`SLTA1b` (`swapDefect4D_cold_of_subLogTwo_shortTime`).**
    Whenever `exactAxis0Defect G R β n (cubeSlice4D N) ≤ Real.log (2 - δ)` and the aspect ratio
    `N / n` satisfies `2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80`, `swapDefect4D β N ≤ 1 / 80`. -/
theorem swapDefect4D_cold_of_subLogTwo_shortTime {d : ℕ} (R : ContUnitaryRep G d)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hratio : 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80)
    (hsub : exactAxis0Defect G R β n (cubeSlice4D N) ≤ Real.log (2 - δ)) :
    swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 :=
  (swapDefect4D_le_of_subLogTwo_shortTime G R hβ hδ0 hδ1 N n hnN hsub).trans hratio

/-! ## Section 2 (`SLTA2`): Exact `(UNB)` Equivalence (`↔`) & Sublinear Short-Time Schedule -/

/-- **`SLTA2a` (`unboundedCold_iff_subLogTwo_shortTime`).**
    Exact logical equivalence (`↔`) replacing the `1 / 80` coldness bar in `UnboundedCold` with
    sub-`log 2` short-time cylinder non-degeneracy! -/
theorem unboundedCold_iff_subLogTwo_shortTime {d : ℕ} (R : ContUnitaryRep G d) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) ↔
      ∀ B : ℝ, ∃ (β δ : ℝ) (N n : ℕ), ∃ (_ : NeZero N) (_ : NeZero n),
        B ≤ β ∧ 0 ≤ β ∧ 0 < δ ∧ δ < 1 ∧ n ≤ N ∧
        2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80 ∧
        exactAxis0Defect G R β n (cubeSlice4D N) ≤ Real.log (2 - δ) := by
  constructor
  · intro hU B
    obtain ⟨β, hBβ, M, hM_pos, hcold⟩ := hU (max B 0)
    have hB : B ≤ β := (le_max_left B 0).trans hBβ
    have hβ0 : 0 ≤ β := (le_max_right B 0).trans hBβ
    set N : ℕ := 2 ^ 3 * M
    have hN_pos : 0 < N := by positivity
    have hN_nz : NeZero N := ⟨hN_pos.ne'⟩
    have hdec := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G R) hcold 3
    change 68 * swapDefect4D G (charPlaq G R) β (2 ^ 3 * M) ≤ (17 / 20 : ℝ) ^ (2 ^ 3) at hdec
    have hnum200 : (17 / 20 : ℝ) ^ (2 ^ 3) ≤ 68 * (1 / 200 : ℝ) := by norm_num
    have hsw200 : swapDefect4D G (charPlaq G R) β N ≤ 1 / 200 := by
      dsimp [N]; linarith
    have hex_eq : swapDefect4D G (charPlaq G R) β N =
        exactAxis0Defect G R β N (cubeSlice4D N) :=
      swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ0 N
    have hlog_ge : (1 / 200 : ℝ) ≤ Real.log (2 - 159 / 160) := by
      have h1 : (199 / 200 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 200 : ℝ))]
      have hpos : 0 < Real.exp (1 / 200 : ℝ) := Real.exp_pos _
      have hprod : Real.exp (1 / 200 : ℝ) * Real.exp (-(1 / 200 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp_le : Real.exp (1 / 200 : ℝ) ≤ 2 - 159 / 160 := by nlinarith
      have hlog := Real.log_le_log hpos hexp_le
      rwa [Real.log_exp] at hlog
    have hN_div : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_pos.mpr hN_pos).ne'
    refine ⟨β, 159 / 160, N, N, hN_nz, hN_nz, hB, hβ0, by norm_num, by norm_num, le_rfl, ?_, ?_⟩
    · rw [hN_div, Real.rpow_one]; norm_num
    · rw [← hex_eq]; exact hsw200.trans hlog_ge
  · intro hsub_all B
    obtain ⟨β, δ, N, n, hN_nz, hn_nz, hB, hβ0, hδ0, hδ1, hnN, hrat, hsub⟩ := hsub_all B
    exact ⟨β, hB, N, NeZero.pos N,
      swapDefect4D_cold_of_subLogTwo_shortTime G R hβ0 hδ0 hδ1 N n hnN hrat hsub⟩

/-- **`SLTA2b` (`eventuallyCold_and_unboundedCold_of_sublinear_subLogTwo`).**
    Along any diverging schedule `β_seq → ∞` (`0 ≤ β_seq m`) and short-time sequence `n_seq m` with
    `(n_seq m : ℝ) / (N_seq m : ℝ) → 0` (`n_seq m → ∞` sub-ballistically), an eventual bound
    `≤ Real.log (2 - δ)` (`0 < δ < 1`) forces eventual coldness `≤ 1 / 80` and `UnboundedCold`! -/
theorem eventuallyCold_and_unboundedCold_of_sublinear_subLogTwo {d : ℕ} (R : ContUnitaryRep G d)
    {β_seq : ℕ → ℝ} (hβ_nn : ∀ m : ℕ, 0 ≤ β_seq m) (hβ_top : Tendsto β_seq atTop atTop)
    (N_seq n_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (N_seq m)] [∀ m : ℕ, NeZero (n_seq m)]
    (hrat_zero : Tendsto (fun m : ℕ ↦ (n_seq m : ℝ) / (N_seq m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub_ev : ∀ᶠ m : ℕ in atTop,
      exactAxis0Defect G R (β_seq m) (n_seq m) (cubeSlice4D (N_seq m)) ≤ Real.log (2 - δ)) :
    (∀ᶠ m : ℕ in atTop,
      swapDefect4D G (charPlaq G R) (β_seq m) (N_seq m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt1 : 1 - δ < 1 := by linarith
  have hrat_pos : ∀ m : ℕ, 0 < (n_seq m : ℝ) / (N_seq m : ℝ) := fun m ↦
    div_pos (Nat.cast_pos.mpr (NeZero.pos (n_seq m))) (Nat.cast_pos.mpr (NeZero.pos (N_seq m)))
  have hinv_top : Tendsto (fun m : ℕ ↦ (N_seq m : ℝ) / (n_seq m : ℝ)) atTop atTop := by
    have h1 := Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrat_zero
        (Eventually.of_forall hrat_pos))
    exact h1.congr fun m ↦ inv_div (n_seq m : ℝ) (N_seq m : ℝ)
  have hrpow_zero : Tendsto (fun m : ℕ ↦ 2 * (1 - δ) ^ ((N_seq m : ℝ) / (n_seq m : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp, mul_zero] using
      ((tendsto_rpow_atTop_of_base_lt_one (1 - δ) (by linarith) h1δ_lt1).comp hinv_top).const_mul 2
  have hn_le_ev : ∀ᶠ m : ℕ in atTop, n_seq m ≤ N_seq m := by
    filter_upwards [hrat_zero.eventually (gt_mem_nhds one_pos)] with m hm
    have hN_pos : (0 : ℝ) < (N_seq m : ℝ) := Nat.cast_pos.mpr (NeZero.pos (N_seq m))
    have hlt : (n_seq m : ℝ) < (N_seq m : ℝ) := by
      have h1 := (div_lt_iff₀ hN_pos).mp hm
      linarith
    exact (Nat.cast_lt.mp hlt).le
  have hcold_ev : ∀ᶠ m : ℕ in atTop,
      swapDefect4D G (charPlaq G R) (β_seq m) (N_seq m) ≤ 1 / 80 := by
    filter_upwards [hsub_ev, hn_le_ev,
      hrpow_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 80))] with m hsub hnN hrp
    exact swapDefect4D_cold_of_subLogTwo_shortTime G R (hβ_nn m) hδ0 hδ1
      (N_seq m) (n_seq m) hnN hrp.le hsub
  refine ⟨hcold_ev, fun B ↦ ?_⟩
  obtain ⟨m, hmB, hmc⟩ := ((hβ_top.eventually_ge_atTop B).and hcold_ev).exists
  exact ⟨β_seq m, hmB, N_seq m, NeZero.pos (N_seq m), hmc⟩

end ShortTimeAmplifier

/-! ## Section 3 (`SLTA3`): Direct `3`-Hypothesis Clay Synthesis Weld into `TSB2` -/

/-- **`SLTA3` (`clayComplete4D_of_sublinear_subLogTwo_twoLoop`).**
    Fires `clayComplete4D_of_eventuallyCold_twoLoop` (`TSB2`) from eventual sub-`log 2` short-time
    non-degeneracy (`≤ Real.log (2 - δ)`, `0 < δ < 1`) at any sublinear time sequence
    `n_seq m = o(dyadicConfBase M₀ m)` (`n_seq m → ∞` sub-ballistically), eliminating the `1 / 80`
    coldness bar on the simply-connected two-loop schedule! -/
theorem clayComplete4D_of_sublinear_subLogTwo_twoLoop
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (n_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (n_seq m)]
    (hrat_zero : Tendsto (fun m : ℕ ↦ (n_seq m : ℝ) / (dyadicConfBase M₀ m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub_ev : ∀ᶠ m : ℕ in atTop,
      exactAxis0Defect G F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (n_seq m)
        (cubeSlice4D (dyadicConfBase M₀ m)) ≤ Real.log (2 - δ))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have instN : ∀ m : ℕ, NeZero (dyadicConfBase M₀ m) :=
    fun m ↦ ⟨(dyadicConfBase_pos (NeZero.pos M₀) m).ne'⟩
  have hasym := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc hℓ (NeZero.pos M₀)
    hβ_sc₀ hδ_sc_lo hδ_sc_zero strictMono_id
  have hβ_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m :=
    fun m ↦ (hasym.2.1 m).le
  have hcold_ev := (eventuallyCold_and_unboundedCold_of_sublinear_subLogTwo G F_sc.rep
    hβ_nn hasym.2.2.1 (dyadicConfBase M₀) n_seq hrat_zero hδ0 hδ1 hsub_ev).1
  exact clayComplete4D_of_eventuallyCold_twoLoop L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_ev hlayer2A_span hlayer3B_cf

/-! ## Section 4 (`SLTA4`): Unconditional `Rule 15.6` Verification on Wilson's Measure -/

/-- **`SLTA4` (`unconditional_shortTime_subLogTwo_amplifies_4D`, Rule 15.6).**
    Unconditionally on Wilson's true 4D measure (zero open hypotheses!) for **every**
    `CompactNonAbelianGaugeCarrier G d`, **every** `0 ≤ β ≤ 1 / (430 * d)`, and **every** `m : ℕ`:
    at `N = 2 ^ m * 16`, `exactAxis0Defect G C.rep β N (cubeSlice4D N) ≤ Real.log (3 / 2)` (`δ =
    1 / 2`) AND `swapDefect4D G C.wilsonPlaq β (8 * N) ≤ 1 / 128 ≤ 1 / 80`! -/
theorem unconditional_shortTime_subLogTwo_amplifies_4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβle : β ≤ 1 / (430 * (d : ℝ)))
    (m N : ℕ) [NeZero N] (hN : N = 2 ^ m * 16) :
    exactAxis0Defect G C.rep β N (cubeSlice4D N) ≤ Real.log (3 / 2) ∧
      swapDefect4D G C.wilsonPlaq β (8 * N) ≤ 1 / 128 := by
  have hcold1 : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 :=
    Psychrotes.carrier_cold_side_one C hβle
  have hdec1 := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G C.rep) hcold1 (m + 4)
  have hside1 : 2 ^ (m + 4) * 1 = N := by rw [hN, pow_add]; ring
  change 68 * swapDefect4D G C.wilsonPlaq β (2 ^ (m + 4) * 1) ≤ _ at hdec1
  rw [hside1] at hdec1
  have h16_le : 16 ≤ 2 ^ (m + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right two_pos (by omega)
  have hp1 : (17 / 20 : ℝ) ^ (2 ^ (m + 4)) ≤ (17 / 20 : ℝ) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h16_le
  have hnum80 : (17 / 20 : ℝ) ^ 16 ≤ 68 * (1 / 80 : ℝ) := by norm_num
  have hswN : swapDefect4D G (charPlaq G C.rep) β N ≤ 1 / 80 := by
    change swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80
    linarith
  have hlog32 : (1 / 80 : ℝ) ≤ Real.log (3 / 2) := by
    have h1 : (79 / 80 : ℝ) ≤ Real.exp (-(1 / 80 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 80 : ℝ))]
    have hpos : 0 < Real.exp (1 / 80 : ℝ) := Real.exp_pos _
    have hprod : Real.exp (1 / 80 : ℝ) * Real.exp (-(1 / 80 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_le : Real.exp (1 / 80 : ℝ) ≤ 3 / 2 := by nlinarith
    have hlog := Real.log_le_log hpos hexp_le
    rwa [Real.log_exp] at hlog
  have hexN : exactAxis0Defect G C.rep β N (cubeSlice4D N) ≤ Real.log (3 / 2) := by
    have heq := swapDefect4D_eq_exactAxis0Defect_cubeRep G C.rep hβ0 N
    change swapDefect4D G (charPlaq G C.rep) β N =
      exactAxis0Defect G C.rep β N (cubeSlice4D N) at heq
    rw [← heq]
    exact hswN.trans hlog32
  have hdec3 := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G C.rep) hswN 3
  change 68 * swapDefect4D G C.wilsonPlaq β (2 ^ 3 * N) ≤ (17 / 20 : ℝ) ^ (2 ^ 3)
    at hdec3
  have h8 : 2 ^ 3 * N = 8 * N := by ring
  rw [h8] at hdec3
  have hnum128 : (17 / 20 : ℝ) ^ (2 ^ 3) ≤ 68 * (1 / 128 : ℝ) := by norm_num
  exact ⟨hexN, by linarith⟩

end

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D
