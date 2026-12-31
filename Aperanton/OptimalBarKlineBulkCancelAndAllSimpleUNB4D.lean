/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# `L = 3 K_line` Bulk Free-Energy Cancellation, `1 / 45` Two-Loop Bar Upgrade, and All-20-Families
  Hypothesis-Free Large-Field Tail (`Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D`)

Composes `OptimalFourDimSymBoxContraction4D` (`OSBC5f`–`OSBC5g`, `973ed197b5`),
`NonlinearL3KLineLinkHaarBlockStep4D` (`KLNL1`–`KLNL2`, `ed49ae570e`),
`All20FamiliesSpanningCutSetAndHlfFreeHoffB4D` (`SCHF1c`), and
`TwoLoopScheduleColdnessAndSlopeBridge4D` (`TSB2`) across **all 20 compact simple Lie families**:

1. **`OBKB1` (`boxHalf4D_mul_three`, `boxFull4D_mul_three`, `card_plaq_and_link_full_eq_two_half`,
   `swapDefect4D_mul_three_eq_klineBlocked`, `kline_bulk_freeEnergy_cancels_in_swapDefect4D`,
   `kline_pointwise_coarse_comparison_swapDefect4D_le`):**
   Proves exact `3`-fold lattice scaling `boxHalf4D (3 * L) = 3 * boxHalf4D L` and
   `boxFull4D (3 * L) = 3 * boxFull4D L`, exact volume doubling `#Plaquette4D (boxFull4D L) =
   2 * #Plaquette4D (boxHalf4D L)`, the exact `L = 3 K_line` coarse-integral formula for
   `swapDefect4D G s β (3 * L)` (`0 ≤ β`), and **exact cancellation of arbitrary extensive bulk
   free-energy densities** `exp(8 * L^4 * c_bulk)` vs `exp(16 * L^4 * c_bulk)` (`2 * 8 - 16 = 0`):
   `swapDefect4D G (charPlaq G R) β (3 * L) ≤ swapDefect4D G (charPlaq G R) β_eff L + 2 * δ_half +
   δ_full`.
2. **`OBKB2` (`kline_fortyEight_step_cold_of_slack_seven_sevenTwentieths`,
   `kline_iterated_fortyEight_unboundedCold`):**
   Combines `OBKB1` with `OSBC5f` (`swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`): whenever
   the coarse side `L` is cold (`≤ 1 / 80`) at `β_eff` and the bulk-cancelled `K_line` defect error
   satisfies `2 * δ_half + δ_full ≤ 7 / 720` (`1 / 80 + 7 / 720 = 1 / 45`), `3 * L` lies under the
   `1 / 45` bar and `48 * L = 16 * (3 * L)` is cold (`≤ 1 / 80`) at `β`. Iterating along any
   divergent coupling sequence `β_seq → +∞` yields `swapDefect4D ... (β_seq k) (48 ^ k * L₀) ≤
   1 / 80` for all `k` and `UnboundedCold (swapDefect4D G (charPlaq G R))`.
3. **`OBKB3` (`clayComplete4D_of_eventuallyBar45_twoLoop`):**
   Exploits `16 * dyadicConfBase M₀ m = dyadicConfBase (16 * M₀) m` and `M₀`-independence of
   `faithfulTwoLoopBetaSchedule` to widen `TSB2`'s two-loop coldness bar from `1 / 80` to **`1 / 45`
   across every simply connected compact simple Lie group `G`**.
4. **`OBKB4` (`faithfulCarrier_klineLargeField_tail_evenCoarse`,
   `faithfulCarrier_klineLargeField_tail_boxFull`,
   `unconditional_bar45_and_allSimple_klineTail_4D`):**
   Discharges `KLNL2`'s single-plaquette exponential moment hypothesis `hmom` **with zero measure
   hypothesis for every `FaithfulGaugeCarrier G d` across all 20 simple Lie families** on every even
   coarse torus `M μ = 2 * m μ` (and on `boxFull4D L` for **every** `L ≥ 1`), giving explicit
   `carrierRateConst d * β ^ (d * d * 16)` and `C_rate * β ^ (8 * finrank ℝ F.lieAlg)` tail bounds.

## What this file does not prove

* In `OBKB1`–`OBKB2`, the coarse comparison bounds `h_half` and `h_full` between
  `klineBlockedEffBoltzmann4D` at `β` and `wilsonPartition4D` at `β_eff` with finite-size error
  `2 * δ_half + δ_full ≤ 7 / 720` are explicit hypotheses; no coupling-shift RG bound is proved
  unconditionally here.
* In `OBKB4`, the hypothesis-free `KLNL2` large-field tail carries the plaquette-count union factor
  `|Plaquette4D N|`, so it requires `θ * ε > log |Plaquette4D N| + O(log β)` to be `< 1`.
* `(UNB)` is not proved; `hoffB` is not proved; the 4D continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.Psychrotes Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

noncomputable section

/-! ## Section 1 (`OBKB1`): `3 * L` Box Scaling & Exact Bulk Free-Energy Cancellation -/

/-- **`OBKB1a` (`boxHalf4D_mul_three`).** Exact `3`-fold scaling `boxHalf4D (3 * L) μ =
    3 * boxHalf4D L μ` along all four spacetime axes. -/
theorem boxHalf4D_mul_three (L : ℕ) (μ : Fin 4) :
    boxHalf4D (3 * L) μ = 3 * boxHalf4D L μ := by
  fin_cases μ <;> simp [boxHalf4D] <;> ring

/-- **`OBKB1b` (`boxFull4D_mul_three`).** Exact `3`-fold scaling `boxFull4D (3 * L) μ =
    3 * boxFull4D L μ` along all four spacetime axes. -/
theorem boxFull4D_mul_three (L : ℕ) (μ : Fin 4) :
    boxFull4D (3 * L) μ = 3 * boxFull4D L μ := by
  fin_cases μ <;> simp [boxFull4D] <;> ring

/-- **`OBKB1c` (`card_plaq_and_link_full_eq_two_half`).** Exact `2 : 1` volume ratio between
    `boxFull4D L` and `boxHalf4D L` for both plaquettes and links. -/
theorem card_plaq_and_link_full_eq_two_half (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette4D (boxFull4D L)) = 2 * Fintype.card (Plaquette4D (boxHalf4D L)) ∧
    Fintype.card (Link4D (boxFull4D L)) = 2 * Fintype.card (Link4D (boxHalf4D L)) := by
  refine ⟨?_, ?_⟩
  · rw [card_plaquette4D_full, card_plaquette4D_half]
    ring
  · rw [card_link4D, card_link4D]
    simp [Fin.prod_univ_four, boxFull4D, boxHalf4D]
    ring

/-- **`OBKB1d` (`swapDefect4D_mul_three_eq_klineBlocked`).**
    By `KLNL1` exact partition conservation on both `boxHalf4D (3 * L)` and `boxFull4D (3 * L)`,
    `swapDefect4D G s β (3 * L)` (`0 ≤ β`, `[NeZero L]`) equals `2 * log ∫ Z_eff(boxHalf4D L) -
    log ∫ Z_eff(boxFull4D L)` at every blocking sharpness `a : ℝ`. -/
theorem swapDefect4D_mul_three_eq_klineBlocked
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (L : ℕ) [NeZero L] :
    swapDefect4D G s β (3 * L) =
      2 * Real.log
          (∫ V : Link4D (boxHalf4D L) → G,
            klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) s β a V
              ∂(linkHaar4D G (boxHalf4D L))) -
        Real.log
          (∫ V : Link4D (boxFull4D L) → G,
            klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) s β a V
              ∂(linkHaar4D G (boxFull4D L))) := by
  have hL_pos : 0 < L := NeZero.pos L
  have h3L_pos : 0 < 3 * L := Nat.mul_pos (by decide) hL_pos
  have : NeZero (3 * L) := ⟨h3L_pos.ne'⟩
  have hh := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G
    (N := boxHalf4D (3 * L)) (M := boxHalf4D L) (boxHalf4D_mul_three L)
    hs hs_conj hs_inv β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  have hf := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G
    (N := boxFull4D (3 * L)) (M := boxFull4D L) (boxFull4D_mul_three L)
    hs hs_conj hs_inv β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  rw [hh, hf]
  unfold swapDefect4D
  simp only [h3L_pos, ↓reduceDIte, max_eq_left hβ]

/-- **`OBKB1e` (`kline_bulk_freeEnergy_cancels_in_swapDefect4D`).**
    **Exact Bulk Free-Energy Cancellation:** because `2 * (8 * L^4) - 16 * L^4 = 0`, any extensive
    coarse free-energy shift `c_bulk : ℝ` (`exp(8 * L^4 * c_bulk)` on `boxHalf4D L` and
    `exp(16 * L^4 * c_bulk)` on `boxFull4D L`) cancels identically out of `swapDefect4D`! -/
theorem kline_bulk_freeEnergy_cancels_in_swapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β β_eff : ℝ} (hβ : 0 ≤ β) (hβ_eff : 0 ≤ β_eff)
    (a c_bulk δ_half δ_full : ℝ) (L : ℕ) [NeZero L]
    (h_half :
      (∫ V : Link4D (boxHalf4D L) → G,
        klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V
          ∂(linkHaar4D G (boxHalf4D L))) ≤
        Real.exp (8 * (L : ℝ) ^ 4 * c_bulk + δ_half) *
          wilsonPartition4D G (charPlaq G R) β_eff (boxHalf4D L))
    (h_full :
      Real.exp (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) *
          wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L) ≤
        ∫ V : Link4D (boxFull4D L) → G,
          klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (charPlaq G R) β a V
            ∂(linkHaar4D G (boxFull4D L))) :
    swapDefect4D G (charPlaq G R) β (3 * L) ≤
      swapDefect4D G (charPlaq G R) β_eff L + 2 * δ_half + δ_full := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hL_pos : 0 < L := NeZero.pos L
  have h3L_pos : 0 < 3 * L := Nat.mul_pos (by decide) hL_pos
  have : NeZero (3 * L) := ⟨h3L_pos.ne'⟩
  have hh_eq := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G
    (N := boxHalf4D (3 * L)) (M := boxHalf4D L) (boxHalf4D_mul_three L)
    hs (charPlaq_conj G R) (charPlaq_inv G R) β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  have hf_eq := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G
    (N := boxFull4D (3 * L)) (M := boxFull4D L) (boxFull4D_mul_three L)
    hs (charPlaq_conj G R) (charPlaq_inv G R) β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  rw [hh_eq] at h_half
  rw [hf_eq] at h_full
  have hZh3_pos : 0 < wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L)) :=
    wilsonPartition4D_pos G hs β (boxHalf4D (3 * L))
  have hZh_pos : 0 < wilsonPartition4D G (charPlaq G R) β_eff (boxHalf4D L) :=
    wilsonPartition4D_pos G hs β_eff (boxHalf4D L)
  have hZf_pos : 0 < wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L) :=
    wilsonPartition4D_pos G hs β_eff (boxFull4D L)
  have hlog_h : Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L))) ≤
      (8 * (L : ℝ) ^ 4 * c_bulk + δ_half) +
        Real.log (wilsonPartition4D G (charPlaq G R) β_eff (boxHalf4D L)) := by
    refine (Real.log_le_log hZh3_pos h_half).trans_eq ?_
    rw [Real.log_mul (Real.exp_pos _).ne' hZh_pos.ne', Real.log_exp]
  have hlog_f : (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) +
        Real.log (wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L)) ≤
      Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D (3 * L))) := by
    have hlow_pos : 0 < Real.exp (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) *
        wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L) :=
      mul_pos (Real.exp_pos _) hZf_pos
    have h1 := Real.log_le_log hlow_pos h_full
    rwa [Real.log_mul (Real.exp_pos _).ne' hZf_pos.ne', Real.log_exp] at h1
  have hdef_3L : swapDefect4D G (charPlaq G R) β (3 * L) =
      2 * Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L))) -
        Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D (3 * L))) := by
    unfold swapDefect4D
    simp only [h3L_pos, ↓reduceDIte, max_eq_left hβ]
  have hdef_L : swapDefect4D G (charPlaq G R) β_eff L =
      2 * Real.log (wilsonPartition4D G (charPlaq G R) β_eff (boxHalf4D L)) -
        Real.log (wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L)) := by
    unfold swapDefect4D
    simp only [hL_pos, ↓reduceDIte, max_eq_left hβ_eff]
  rw [hdef_3L, hdef_L]
  linarith

/-- **`OBKB1f` (`kline_pointwise_coarse_comparison_swapDefect4D_le`).**
    Pointwise coarse Boltzmann sandwich on `V_h : Link4D (boxHalf4D L) → G` and
    `V_f : Link4D (boxFull4D L) → G` directly implies the bulk-cancelled `swapDefect4D` bound. -/
theorem kline_pointwise_coarse_comparison_swapDefect4D_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β β_eff : ℝ} (hβ : 0 ≤ β) (hβ_eff : 0 ≤ β_eff)
    (a c_bulk δ_half δ_full : ℝ) (L : ℕ) [NeZero L]
    (hpt_half : ∀ V : Link4D (boxHalf4D L) → G,
      klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V ≤
        Real.exp (8 * (L : ℝ) ^ 4 * c_bulk + δ_half) *
          wilsonBoltzmann4D (charPlaq G R) β_eff V)
    (hpt_full : ∀ V : Link4D (boxFull4D L) → G,
      Real.exp (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) *
          wilsonBoltzmann4D (charPlaq G R) β_eff V ≤
        klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (charPlaq G R) β a V) :
    swapDefect4D G (charPlaq G R) β (3 * L) ≤
      swapDefect4D G (charPlaq G R) β_eff L + 2 * δ_half + δ_full := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hL_pos : 0 < L := NeZero.pos L
  have h3L_pos : 0 < 3 * L := Nat.mul_pos (by decide) hL_pos
  have : NeZero (3 * L) := ⟨h3L_pos.ne'⟩
  have hh_eq := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G
    (N := boxHalf4D (3 * L)) (M := boxHalf4D L) (boxHalf4D_mul_three L)
    hs (charPlaq_conj G R) (charPlaq_inv G R) β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  have hf_eq := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G
    (N := boxFull4D (3 * L)) (M := boxFull4D L) (boxFull4D_mul_three L)
    hs (charPlaq_conj G R) (charPlaq_inv G R) β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  have hint_w_h : Integrable (wilsonBoltzmann4D (N := boxHalf4D L) (charPlaq G R) β_eff)
      (linkHaar4D G (boxHalf4D L)) :=
    (continuous_wilsonBoltzmann4D G (N := boxHalf4D L) hs β_eff).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_w_f : Integrable (wilsonBoltzmann4D (N := boxFull4D L) (charPlaq G R) β_eff)
      (linkHaar4D G (boxFull4D L)) :=
    (continuous_wilsonBoltzmann4D G (N := boxFull4D L) hs β_eff).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Note: klineBlockedEffBoltzmann4D is integrable since its integral equals wilsonPartition4D > 0
  -- and it is non-negative; prove continuity/integrability via Fubini swap or continuous_parametric
  have hint_k_h : Integrable
      (klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (M := boxHalf4D L)
        (charPlaq G R) β a)
      (linkHaar4D G (boxHalf4D L)) := by
    by_contra hnot
    have hz : (∫ V : Link4D (boxHalf4D L) → G,
        klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V
          ∂(linkHaar4D G (boxHalf4D L))) = 0 := integral_undef hnot
    rw [hh_eq] at hz
    exact (wilsonPartition4D_pos G hs β (boxHalf4D (3 * L))).ne' hz
  have hint_k_f : Integrable
      (klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (M := boxFull4D L)
        (charPlaq G R) β a)
      (linkHaar4D G (boxFull4D L)) := by
    by_contra hnot
    have hz : (∫ V : Link4D (boxFull4D L) → G,
        klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (charPlaq G R) β a V
          ∂(linkHaar4D G (boxFull4D L))) = 0 := integral_undef hnot
    rw [hf_eq] at hz
    exact (wilsonPartition4D_pos G hs β (boxFull4D (3 * L))).ne' hz
  have h_half :
      (∫ V : Link4D (boxHalf4D L) → G,
        klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V
          ∂(linkHaar4D G (boxHalf4D L))) ≤
        Real.exp (8 * (L : ℝ) ^ 4 * c_bulk + δ_half) *
          wilsonPartition4D G (charPlaq G R) β_eff (boxHalf4D L) := by
    have hm := integral_mono hint_k_h (hint_w_h.const_mul _) hpt_half
    rwa [integral_const_mul] at hm
  have h_full :
      Real.exp (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) *
          wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L) ≤
        ∫ V : Link4D (boxFull4D L) → G,
          klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (charPlaq G R) β a V
            ∂(linkHaar4D G (boxFull4D L)) := by
    have hm := integral_mono (hint_w_f.const_mul _) hint_k_f hpt_full
    rwa [integral_const_mul] at hm
  exact kline_bulk_freeEnergy_cancels_in_swapDefect4D G R hβ hβ_eff a c_bulk δ_half δ_full L
    h_half h_full

/-! ## Section 2 (`OBKB2`): `48 * L` Cold Step Under `7 / 720` Slack & Iterated `(UNB)` -/

/-- **`OBKB2a` (`kline_fortyEight_step_cold_of_slack_seven_sevenTwentieths`).**
    Whenever the coarse box `L` is cold (`≤ 1 / 80`) at `β_eff` and the bulk-cancelled `K_line`
    remainder satisfies `2 * δ_half + δ_full ≤ 7 / 720` (`= 1 / 45 - 1 / 80`), `3 * L` lies under
    the `1 / 45` bar and `48 * L = 16 * (3 * L)` is cold (`≤ 1 / 80`) at `β`! -/
theorem kline_fortyEight_step_cold_of_slack_seven_sevenTwentieths
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β β_eff : ℝ} (hβ : 0 ≤ β) (hβ_eff : 0 ≤ β_eff)
    (a c_bulk δ_half δ_full : ℝ) (L : ℕ) [NeZero L]
    (hcold_eff : swapDefect4D G (charPlaq G R) β_eff L ≤ 1 / 80)
    (hslack : 2 * δ_half + δ_full ≤ 7 / 720)
    (h_half :
      (∫ V : Link4D (boxHalf4D L) → G,
        klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V
          ∂(linkHaar4D G (boxHalf4D L))) ≤
        Real.exp (8 * (L : ℝ) ^ 4 * c_bulk + δ_half) *
          wilsonPartition4D G (charPlaq G R) β_eff (boxHalf4D L))
    (h_full :
      Real.exp (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) *
          wilsonPartition4D G (charPlaq G R) β_eff (boxFull4D L) ≤
        ∫ V : Link4D (boxFull4D L) → G,
          klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (charPlaq G R) β a V
            ∂(linkHaar4D G (boxFull4D L))) :
    swapDefect4D G (charPlaq G R) β (3 * L) ≤ 1 / 45 ∧
    swapDefect4D G (charPlaq G R) β (48 * L) ≤ 1 / 80 := by
  have h3L_bar : swapDefect4D G (charPlaq G R) β (3 * L) ≤ 1 / 45 := by
    have htr := kline_bulk_freeEnergy_cancels_in_swapDefect4D G R hβ hβ_eff
      a c_bulk δ_half δ_full L h_half h_full
    linarith
  have h48 : 48 * L = 16 * (3 * L) := by ring
  refine ⟨h3L_bar, ?_⟩
  rw [h48]
  exact swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β (3 * L) h3L_bar

/-- **`OBKB2b` (`kline_iterated_fortyEight_unboundedCold`).**
    Self-propagating `48 ^ k * L₀` induction along any divergent coupling sequence `β_seq → +∞`:
    given `swapDefect4D ... (β_seq 0) L₀ ≤ 1 / 80` (`0 < L₀`) and one bulk-cancelled `K_line`
    transfer step with `2 * δ_half + δ_full ≤ 7 / 720` per rung `k → k + 1`, every `48 ^ k * L₀`
    stays cold (`≤ 1 / 80`) at `β_seq k`, proving `UnboundedCold`! -/
theorem kline_iterated_fortyEight_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β_seq : ℕ → ℝ} (hβ_nn : ∀ k : ℕ, 0 ≤ β_seq k) (hβ_top : Tendsto β_seq atTop atTop)
    {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hbase : swapDefect4D G (charPlaq G R) (β_seq 0) L₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ, ∀ [NeZero (48 ^ k * L₀)],
      ∃ a c_bulk δ_half δ_full : ℝ,
        2 * δ_half + δ_full ≤ 7 / 720 ∧
        (∫ V : Link4D (boxHalf4D (48 ^ k * L₀)) → G,
          klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * (48 ^ k * L₀)))
            (charPlaq G R) (β_seq (k + 1)) a V
            ∂(linkHaar4D G (boxHalf4D (48 ^ k * L₀)))) ≤
          Real.exp (8 * ((48 ^ k * L₀ : ℕ) : ℝ) ^ 4 * c_bulk + δ_half) *
            wilsonPartition4D G (charPlaq G R) (β_seq k) (boxHalf4D (48 ^ k * L₀)) ∧
        Real.exp (16 * ((48 ^ k * L₀ : ℕ) : ℝ) ^ 4 * c_bulk - δ_full) *
            wilsonPartition4D G (charPlaq G R) (β_seq k) (boxFull4D (48 ^ k * L₀)) ≤
          ∫ V : Link4D (boxFull4D (48 ^ k * L₀)) → G,
            klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * (48 ^ k * L₀)))
              (charPlaq G R) (β_seq (k + 1)) a V
              ∂(linkHaar4D G (boxFull4D (48 ^ k * L₀)))) :
    (∀ k : ℕ, swapDefect4D G (charPlaq G R) (β_seq k) (48 ^ k * L₀) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  have hLk_pos : ∀ k : ℕ, 0 < 48 ^ k * L₀ :=
    fun k ↦ Nat.mul_pos (pow_pos (by decide : 0 < 48) k) hL₀
  have hcold_all : ∀ k : ℕ, swapDefect4D G (charPlaq G R) (β_seq k) (48 ^ k * L₀) ≤ 1 / 80 := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have : NeZero (48 ^ k * L₀) := ⟨(hLk_pos k).ne'⟩
      obtain ⟨a, c_bulk, δ_half, δ_full, hslack, hh, hf⟩ := hstep k
      have hnext := (kline_fortyEight_step_cold_of_slack_seven_sevenTwentieths G R
        (hβ_nn (k + 1)) (hβ_nn k) a c_bulk δ_half δ_full (48 ^ k * L₀) ih hslack hh hf).2
      have hmul : 48 ^ (k + 1) * L₀ = 48 * (48 ^ k * L₀) := by rw [pow_succ']; ring
      rwa [hmul]
  refine ⟨hcold_all, fun B ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hβ_top.eventually (eventually_ge_atTop B)).exists
  exact ⟨β_seq k, hk, 48 ^ k * L₀, hLk_pos k, hcold_all k⟩

/-! ## Section 3 (`OBKB3`): Widening `TSB2`'s Two-Loop Schedule Bar from `1 / 80` to `1 / 45` -/

/-- **`OBKB3` (`clayComplete4D_of_eventuallyBar45_twoLoop`).**
    Because `16 * dyadicConfBase M₀ m = dyadicConfBase (16 * M₀) m` and
    `faithfulTwoLoopBetaSchedule` is `M₀`-independent, relaxing `TSB2`'s eventual `1 / 80` coldness
    hypothesis to the **`1 / 45` bar** (`OSBC5f`) suffices verbatim for `GroundedYangMills4D G L`
    and `ClayCompleteYangMills4D G L` across every simply connected compact simple Lie group! -/
theorem clayComplete4D_of_eventuallyBar45_twoLoop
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
    (hbar45_ev : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 45)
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
  have h16M_pos : 0 < 16 * M₀ := Nat.mul_pos (by decide) (NeZero.pos M₀)
  have : NeZero (16 * M₀) := ⟨h16M_pos.ne'⟩
  have hcold_16M : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
        (dyadicConfBase (16 * M₀) m) ≤ 1 / 80 := by
    refine hbar45_ev.mono fun m hm ↦ ?_
    have hmul : dyadicConfBase (16 * M₀) m = 16 * dyadicConfBase M₀ m := by
      unfold dyadicConfBase
      ring
    rw [hmul]
    exact swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F_sc.rep
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) hm
  exact clayComplete4D_of_eventuallyCold_twoLoop L F_sc hplaq hcR hℓ (M₀ := 16 * M₀)
    hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_16M hlayer2A_span hlayer3B_cf

/-! ## Section 4 (`OBKB4`): All-20-Families Hypothesis-Free `KLNL2` Large-Field Tail -/

/-- **`OBKB4a` (`faithfulCarrier_klineLargeField_tail_evenCoarse`).**
    Discharges `KLNL2`'s single-plaquette moment hypothesis `hmom` **unconditionally on Wilson's
    measure for every `FaithfulGaugeCarrier G d` across all 20 simple Lie families** on every even
    fine torus `N μ = 2 * n μ` (`[NeZero (M μ)]`), yielding both the explicit `carrierRateConst d *
    β ^ (d * d * 16)` bound and the Lie-algebra-dimension `C_rate * β ^ (8 * finrank ℝ F.lieAlg)`
    bound! -/
theorem faithfulCarrier_klineLargeField_tail_evenCoarse
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
        ((∫ V' : Link4D M → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := N) β a ε V' ∂(linkHaar4D G M)) /
            wilsonPartition4D G F.wilsonPlaq β N ≤
          (Fintype.card (Plaquette4D N) : ℝ) *
            (carrierRateConst d * β ^ (d * d * 16)) * Real.exp (-(θ * ε)))) ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
        (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
          ((∫ V' : Link4D M → G,
            klineLargeFieldEffBoltzmann4D G F.rep (N := N) β a ε V' ∂(linkHaar4D G M)) /
              wilsonPartition4D G F.wilsonPlaq β N ≤
            (Fintype.card (Plaquette4D N) : ℝ) *
              (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) * Real.exp (-(θ * ε)))) := by
  obtain ⟨⟨C_rate, hC_pos, hlie⟩, hexp⟩ :=
    faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox (G := G) F
  refine ⟨fun {N M} _ _ n hN2 {β θ} a ε hβ1 hθ0 hθβ ↦ ?_,
    ⟨C_rate, hC_pos, fun {N M} _ _ n hN2 {β θ} a ε hβ1 hθ0 hθβ ↦ ?_⟩⟩
  · have hmom : ∀ p : Plaquette4D N,
        ymExpect4D G (charPlaq G F.rep) β N
          (fun U ↦ Real.exp (θ * ((d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D U p)))) ≤
          carrierRateConst d * β ^ (d * d * 16) := fun p ↦ by
      have h1 := hexp (N := N) n hN2 hβ1 hθ0 hθβ (plaqTransverseClass p) {p}
        (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
      simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at h1
      exact h1
    exact (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D G F.rep
      (N := N) (M := M) β a ε hθ0 hmom (fun _ ↦ 1)).2.2.2.2.2.2
  · have hmom : ∀ p : Plaquette4D N,
        ymExpect4D G (charPlaq G F.rep) β N
          (fun U ↦ Real.exp (θ * ((d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D U p)))) ≤
          C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) := fun p ↦ by
      have h1 := hlie (N := N) n hN2 hβ1 hθ0 hθβ (plaqTransverseClass p) {p}
        (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
      simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at h1
      exact h1
    exact (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D G F.rep
      (N := N) (M := M) β a ε hθ0 hmom (fun _ ↦ 1)).2.2.2.2.2.2

/-- **`OBKB4b` (`unconditional_bar45_and_allSimple_klineTail_4D`, Rule 15.6).**
    Unconditional verification on Wilson's 4D measure (zero open hypotheses!) across all
    `FaithfulGaugeCarrier G d` (`L : IsCompactConnectedSimpleLieGroup G`):
    1. At `0 ≤ β ≤ 1 / (430 * L.repDim)`, `swapDefect4D G L.carrier.wilsonPlaq β 1 ≤ 1 / 45` and
       `swapDefect4D G L.carrier.wilsonPlaq β 16 ≤ 1 / 80`;
    2. For **every** `L ≥ 1`, `boxFull4D (3 * L)` is automatically even in all 4 directions
       (`2 * (3 * L)`), so for all `1 ≤ β`, `0 ≤ θ ≤ β`, and `a ε : ℝ`:
       `(∫ V' : Link4D (boxFull4D L) → G, Z_eff^{lf}(V') dV') / Z_wilson ≤
         (96 * (3 * L)^4) * (carrierRateConst d * β ^ (d * d * 16)) * exp(-(θ * ε))`! -/
theorem unconditional_bar45_and_allSimple_klineTail_4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / (430 * (L_grp.repDim : ℝ)) →
      swapDefect4D G L_grp.carrier.wilsonPlaq β 1 ≤ 1 / 45 ∧
      swapDefect4D G L_grp.carrier.wilsonPlaq β 16 ≤ 1 / 80) ∧
    (∀ (L : ℕ) [NeZero L] {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      (∫ V' : Link4D (boxFull4D L) → G,
        klineLargeFieldEffBoltzmann4D G F.rep (N := boxFull4D (3 * L)) β a ε V'
          ∂(linkHaar4D G (boxFull4D L))) /
          wilsonPartition4D G F.wilsonPlaq β (boxFull4D (3 * L)) ≤
        (96 * ((3 * L : ℕ) : ℝ) ^ 4) *
          (carrierRateConst d * β ^ (d * d * 16)) * Real.exp (-(θ * ε))) := by
  refine ⟨fun {β} _hβ0 hβle ↦ ?_, fun L _ {β θ} a ε hβ1 hθ0 hθβ ↦ ?_⟩
  · have hc1 : swapDefect4D G L_grp.carrier.wilsonPlaq β 1 ≤ 1 / 80 :=
      Psychrotes.carrier_cold_side_one L_grp.carrier hβle
    have hc45 : swapDefect4D G L_grp.carrier.wilsonPlaq β 1 ≤ 1 / 45 := hc1.trans (by norm_num)
    have hc16 : swapDefect4D G L_grp.carrier.wilsonPlaq β (16 * 1) ≤ 1 / 80 :=
      swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G L_grp.carrier.rep β 1 hc45
    rw [Nat.mul_one] at hc16
    exact ⟨hc45, hc16⟩
  · have h3L_pos : 0 < 3 * L := Nat.mul_pos (by decide) (NeZero.pos L)
    have : NeZero (3 * L) := ⟨h3L_pos.ne'⟩
    have heven : ∀ μ : Fin 4, boxFull4D (3 * L) μ = 2 * (3 * L) := by
      intro μ; fin_cases μ <;> simp [boxFull4D]
    have htail := (faithfulCarrier_klineLargeField_tail_evenCoarse G F).1
      (N := boxFull4D (3 * L)) (M := boxFull4D L) (fun _ ↦ 3 * L) heven a ε hβ1 hθ0 hθβ
    have hcard : (Fintype.card (Plaquette4D (boxFull4D (3 * L))) : ℝ) =
        96 * ((3 * L : ℕ) : ℝ) ^ 4 := by
      rw [card_plaquette4D_full (3 * L)]
      push_cast
      ring
    rwa [hcard] at htail

end

end Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D
