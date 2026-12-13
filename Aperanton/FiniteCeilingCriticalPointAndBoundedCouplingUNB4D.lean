/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SublevelSlopeOnFrequentSides4D
import Aperanton.UnboundedColdCouplings4D

/-!
# Strict Dyadic `lastColdOf` Monotonicity, Sharp Critical Ceiling Under `¬ (UNB)`, and the Exact
# Compact-Coupling Equivalence for `(UNB)`
# (`Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`, `FCCP1`–`FCCP4`)

Manual Wave-6 `HEAD`-only investigation of `(UNB)` (`UnboundedCold`), resolving the ultraviolet
coupling-growth barrier of `UR6b` (`TRANSPORT_SLOPE_IDENTITY.md` §"A finding about the walk" &
`99_MOVES_LEFT.md` §2 `LW1`):
1. **Strict dyadic `lastColdOf` monotonicity & sublevel trapping (`FCCP1`):**
   Every coupling `β` with `swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75` (`0 < N`) satisfies
   `β ≤ lastColdOf G L (2 * N)`. Consequently, right at `lastColdOf G L (2 * N)`, the smaller side
   `N` satisfies `1 / 75 ≤ swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * N)) N`, so
   `lastColdOf G L N < lastColdOf G L (2 * N)` holds **strictly** for every `0 < N` and every
   compact connected simple Lie group `(G, L)`.
2. **Converse sublevel slope witness on every dyadic step (`FCCP2`):**
   Dual to `Klitys.lastColdOf_double_of_sublevel_slope`, on every dyadic step `N → 2 * N` there
   exists a witness coupling `c ∈ [lastColdOf G L N, lastColdOf G L (2 * N)]` inside the `1 / 75`
   sublevel with `0 < defectSlope L.carrier.wilsonPlaq c N` and
   `1 / (2400 * defectSlope L.carrier.wilsonPlaq c N) < lastColdOf G L (2 * N) - lastColdOf G L N`.
3. **Sharp critical coupling `β_crit` under `¬ UnboundedCold` (`FCCP3`):**
   If `(UNB)` fails, `lastColdOf G L (2 ^ k * M)` increases strictly to a finite critical coupling
   `β_crit > lastColdOf G L M`: every `β ≥ β_crit` and `N > 0` has `1 / 80 < swapDefect4D ... β N`,
   cold `1 / 700` boxes accumulate arbitrarily close to `β_crit` from below, and a sequence of
   sublevel witnesses `c_k → β_crit` satisfies the convergent reciprocal slope bound
   `∑_{k < m} 1 / (2400 * defectSlope (c_k) (2 ^ k * M)) ≤ β_crit - lastColdOf G L M`.
4. **Exact compact-coupling equivalence (`IFF`) & arbitrary continuous `β`-envelopes (`FCCP4`):**
   `UnboundedCold` holds **if and only if** for every finite ceiling `B > 0`, sublevel slopes on
   the **compact** coupling slice `[lastColdOf G L (2 ^ k * M), B]` admit a divergent reciprocal
   series. In particular, **any** bound `defectSlope β (2 ^ k * M) ≤ F_env β * (k + 1)` with a
   continuous (even super-exponential!) coupling envelope `F_env : ℝ → ℝ` implies `(UNB)` outright.

`W = 0` on completeness of `ℝ` (`ciSup`), topological openness, and telescoping series.

## What this file proves

- `FCCP1` (`sublevel_le_lastColdOf_double`, `one_div_seventy_five_le_at_lastColdOf_double`,
  `lastColdOf_lt_double`):
  Traps the entire `≤ 1 / 75` sublevel of side `N` below `lastColdOf G L (2 * N)`, proves
  `1 / 75 ≤ swapDefect4D ... (lastColdOf G L (2 * N)) N`, and establishes strict dyadic increase
  `lastColdOf G L N < lastColdOf G L (2 * N)` for all `0 < N`.
- `FCCP2` (`exists_sublevel_slope_gt_inv_step`):
  Exhibits on every dyadic step a `1 / 75`-sublevel coupling `c ∈ [lastColdOf N, lastColdOf (2 N)]`
  with `0 < defectSlope ... c N` and `1 / (2400 * defectSlope ... c N) < lastColdOf (2 N) -
  lastColdOf N`.
- `FCCP3` (`sharp_critical_coupling_of_not_unboundedCold`):
  Extracts under `¬ UnboundedCold` the finite critical coupling `β_crit > lastColdOf G L M` with
  strict dyadic convergence, universal hotness `> 1 / 80` on `[β_crit, +∞)`, left-accumulating
  `1 / 700` cold boxes, and summable reciprocal sublevel slopes converging to `β_crit`.
- `FCCP4` (`unboundedCold_iff_compact_ceiling_divergent_slopes`,
  `unboundedCold_of_continuous_envelope_linear_slopes`):
  Proves the exact `↔` equivalence between `UnboundedCold` and compact-interval `[lastColdOf, B]`
  divergent-series slope bounds, and deduces `UnboundedCold` from any continuous-in-`β` envelope
  `F_env β * (k + 1)`.

## Candor (`Law 51`)

`FCCP1`–`FCCP4` are proved unconditionally with `HEAD`-only imports, zero proof holes, zero custom
axioms, and zero direct `Mathlib.*` imports.

## What this file does not prove

This file does not prove a `k`-linear sublevel slope bound `defectSlope β (2 ^ k * M) ≤ F_env β *
(k + 1)` on compact coupling intervals `[0, B]` for 4D Wilson Yang–Mills, nor does it exclude a
finite-`β_crit` phase transition unconditionally.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D

noncomputable section

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-! ## Section 1 (`FCCP1`). Sublevel Trapping & Strict Dyadic Increase of `lastColdOf` -/

/-- **`FCCP1a` (`sublevel_le_lastColdOf_double`).**
    For every `0 < N` and every `β : ℝ`, `swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75` traps
    `β ≤ lastColdOf G L (2 * N)`. -/
theorem sublevel_le_lastColdOf_double {N : ℕ} (hN : 0 < N) {β : ℝ}
    (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75) :
    β ≤ lastColdOf G L (2 * N) :=
  le_lastColdOf G L (Nat.mul_pos two_pos hN) (general_double_of_le_seventy_five G L β N h)

/-- **`FCCP1b` (`one_div_seventy_five_le_at_lastColdOf_double`).**
    At `lastColdOf G L (2 * N)`, the half-scale defect at side `N` (`0 < N`) is at least `1 / 75`.
-/
theorem one_div_seventy_five_le_at_lastColdOf_double {N : ℕ} (hN : 0 < N) :
    (1 / 75 : ℝ) ≤ swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * N)) N := by
  by_contra hlt
  have hlt' : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * N)) N < 1 / 75 :=
    not_le.mp hlt
  have hopen : IsOpen {b : ℝ | swapDefect4D G L.carrier.wilsonPlaq b N < 1 / 75} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
      continuous_const
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hlt')
  set b₁ : ℝ := lastColdOf G L (2 * N) + ε / 2
  have hb₁_mem : b₁ ∈ Metric.ball (lastColdOf G L (2 * N)) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : b₁ - lastColdOf G L (2 * N) = ε / 2 := by dsimp only [b₁]; ring
    rw [hdiff, abs_of_pos (by linarith)]
    linarith
  have hb₁_le : swapDefect4D G L.carrier.wilsonPlaq b₁ N ≤ 1 / 75 := (hball hb₁_mem).le
  have hle := sublevel_le_lastColdOf_double G L hN hb₁_le
  dsimp only [b₁] at hle
  linarith

/-- **`FCCP1c` (`lastColdOf_lt_double`).**
    For every `0 < N`, `lastColdOf G L N < lastColdOf G L (2 * N)` holds strictly! -/
theorem lastColdOf_lt_double {N : ℕ} (hN : 0 < N) :
    lastColdOf G L N < lastColdOf G L (2 * N) := by
  refine lt_of_le_of_ne (lastColdOf_le_double G L hN) fun heq ↦ ?_
  have h80 := lastColdOf_bar G L hN
  have h75 := one_div_seventy_five_le_at_lastColdOf_double G L hN
  rw [← heq, h80] at h75
  norm_num at h75

/-! ## Section 2 (`FCCP2`). Converse Sublevel Slope Witness on Every Dyadic Step -/

/-- **`FCCP2` (`exists_sublevel_slope_gt_inv_step`).**
    On every dyadic step `N → 2 * N` (`0 < N`), there exists a coupling `c` trapped in
    `[lastColdOf G L N, lastColdOf G L (2 * N)]` with `swapDefect4D ... c N ≤ 1 / 75`,
    `0 < defectSlope L.carrier.wilsonPlaq c N`, and
    `1 / (2400 * defectSlope L.carrier.wilsonPlaq c N) < lastColdOf G L (2 * N) - lastColdOf G L N`.
-/
theorem exists_sublevel_slope_gt_inv_step {N : ℕ} (hN : 0 < N) :
    ∃ c : ℝ,
      lastColdOf G L N ≤ c ∧
      c ≤ lastColdOf G L (2 * N) ∧
      swapDefect4D G L.carrier.wilsonPlaq c N ≤ 1 / 75 ∧
      0 < defectSlope L.carrier.wilsonPlaq c N ∧
      1 / (2400 * defectSlope L.carrier.wilsonPlaq c N) <
        lastColdOf G L (2 * N) - lastColdOf G L N := by
  have hlt : lastColdOf G L N < lastColdOf G L (2 * N) := lastColdOf_lt_double G L hN
  set Δ : ℝ := lastColdOf G L (2 * N) - lastColdOf G L N
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  set K : ℝ := 1 / (2400 * Δ)
  have hK : 0 < K := by positivity
  have hex : ∃ c : ℝ, lastColdOf G L N ≤ c ∧
      swapDefect4D G L.carrier.wilsonPlaq c N ≤ 1 / 75 ∧
      K < defectSlope L.carrier.wilsonPlaq c N := by
    by_contra hno
    have hle_K : ∀ β : ℝ, lastColdOf G L N ≤ β →
        swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75 →
        defectSlope L.carrier.wilsonPlaq β N ≤ K := fun β h1 h2 ↦ by
      by_contra hgt
      exact hno ⟨β, h1, h2, not_le.mp hgt⟩
    have hstep := lastColdOf_double_of_sublevel_slope G L hN hK hle_K
    have h2Δ : 1 / (1200 * K) = 2 * Δ := by
      dsimp only [K]
      field_simp [hΔ.ne']
      ring
    rw [h2Δ] at hstep
    dsimp only [Δ] at hstep
    linarith
  obtain ⟨c, hc_lo, hc_75, hc_gt⟩ := hex
  have hc_hi : c ≤ lastColdOf G L (2 * N) := sublevel_le_lastColdOf_double G L hN hc_75
  have hsl_pos : 0 < defectSlope L.carrier.wilsonPlaq c N := hK.trans hc_gt
  have hinv : 1 / (2400 * defectSlope L.carrier.wilsonPlaq c N) < Δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hm := (div_lt_iff₀ (by positivity : 0 < 2400 * Δ)).mp hc_gt
    linarith
  exact ⟨c, hc_lo, hc_hi, hc_75, hsl_pos, hinv⟩

/-! ## Section 3 (`FCCP3`). Sharp Finite Critical Coupling Under `¬ UnboundedCold` -/

/-- **`FCCP3` (`sharp_critical_coupling_of_not_unboundedCold`).**
    If `¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` (`0 < M`), there exists a finite
    critical coupling `β_crit > lastColdOf G L M` such that:
    1. `StrictMono (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M))` and
       `Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop (𝓝 β_crit)`;
    2. Every `β ≥ β_crit` and `N > 0` is strictly hot (`1 / 80 < swapDefect4D ... β N`);
    3. Every `β < β_crit` admits a coupling `b ∈ (β, β_crit)` and `N₀ > 0` with `∀ N ≥ N₀`,
       `swapDefect4D ... b N ≤ 1 / 700`;
    4. There exists a sequence `c : ℕ → ℝ` converging to `β_crit` from below with
       `swapDefect4D ... (c k) (2 ^ k * M) ≤ 1 / 75`, `0 < defectSlope ... (c k) (2 ^ k * M)`, and
       `∀ m : ℕ, ∑ k ∈ range m, 1 / (2400 * defectSlope ... (c k) (2 ^ k * M)) ≤
       β_crit - lastColdOf G L M`. -/
theorem sharp_critical_coupling_of_not_unboundedCold {M : ℕ} (hM : 0 < M)
    (hnot : ¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    ∃ β_crit : ℝ,
      lastColdOf G L M < β_crit ∧
      StrictMono (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) ∧
      Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop (𝓝 β_crit) ∧
      (∀ (β : ℝ), β_crit ≤ β → ∀ (N : ℕ), 0 < N →
        (1 / 80 : ℝ) < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
      (∀ (β : ℝ), β < β_crit → ∃ b : ℝ, β < b ∧ b < β_crit ∧
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          swapDefect4D G L.carrier.wilsonPlaq b N ≤ 1 / 700) ∧
      (∃ c : ℕ → ℝ,
        Tendsto c atTop (𝓝 β_crit) ∧
        (∀ k : ℕ, lastColdOf G L (2 ^ k * M) ≤ c k ∧ c k < β_crit ∧
          swapDefect4D G L.carrier.wilsonPlaq (c k) (2 ^ k * M) ≤ 1 / 75 ∧
          0 < defectSlope L.carrier.wilsonPlaq (c k) (2 ^ k * M)) ∧
        (∀ m : ℕ, ∑ k ∈ Finset.range m,
          1 / (2400 * defectSlope L.carrier.wilsonPlaq (c k) (2 ^ k * M)) ≤
            β_crit - lastColdOf G L M)) := by
  unfold UnboundedCold at hnot
  push Not at hnot
  obtain ⟨B₀, hB₀⟩ := hnot
  let s_seq : ℕ → ℝ := fun k ↦ lastColdOf G L (2 ^ k * M)
  have hpos_k : ∀ k : ℕ, 0 < 2 ^ k * M := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
  have hsucc_eq : ∀ k : ℕ, 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := fun k ↦ by ring
  have hs_strict : StrictMono s_seq := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [s_seq]
    rw [hsucc_eq k]
    exact lastColdOf_lt_double G L (hpos_k k)
  have hs_lt_B₀ : ∀ k : ℕ, s_seq k < B₀ := fun k ↦ by
    by_contra hge
    have h1 := hB₀ (s_seq k) (not_lt.mp hge) (2 ^ k * M) (hpos_k k)
    have h2 : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (2 ^ k * M) ≤
        1 / 80 := lastColdOf_mem G L (hpos_k k)
    dsimp only [s_seq] at h1
    linarith
  have hs_bdd : BddAbove (Set.range s_seq) := by
    refine ⟨B₀, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hs_lt_B₀ k).le
  set β_crit : ℝ := ⨆ k : ℕ, s_seq k
  have hs_le_crit : ∀ k : ℕ, s_seq k ≤ β_crit := fun k ↦ le_ciSup hs_bdd k
  have hs_lt_crit : ∀ k : ℕ, s_seq k < β_crit :=
    fun k ↦ (hs_strict (Nat.lt_succ_self k)).trans_le (hs_le_crit (k + 1))
  have htend_s : Tendsto s_seq atTop (𝓝 β_crit) :=
    tendsto_atTop_ciSup hs_strict.monotone hs_bdd
  have hhot_above : ∀ (β : ℝ), β_crit ≤ β → ∀ (N : ℕ), 0 < N →
      (1 / 80 : ℝ) < swapDefect4D G L.carrier.wilsonPlaq β N := by
    intro β hβ N hN
    by_contra hle
    have hcold : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 := not_lt.mp hle
    have hnhds := (isOpen_coldCouplingsOf G L).mem_nhds ⟨N, hN, hcold⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set b' : ℝ := β + ε / 2
    have hb'_mem : b' ∈ Metric.ball β ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hd : b' - β = ε / 2 := by dsimp only [b']; ring
      rw [hd, abs_of_pos (by linarith)]
      linarith
    obtain ⟨N₁, hN₁_pos, hcold₁⟩ := hball hb'_mem
    have h2_ge : ∀ m : ℕ, m ≤ 2 ^ m * M := fun m ↦ by
      have hm2 : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact hm2.trans (Nat.le_mul_of_pos_right _ hM)
    have h32 : 32 * N₁ ≤ 2 ^ (32 * N₁) * M := h2_ge (32 * N₁)
    have hfar := (carrier_far L.carrier b' hN₁_pos hcold₁ h32).2
    have h80_far : swapDefect4D G L.carrier.wilsonPlaq b' (2 ^ (32 * N₁) * M) ≤ 1 / 80 := by
      linarith
    have hb'_le : b' ≤ s_seq (32 * N₁) := le_lastColdOf G L (hpos_k (32 * N₁)) h80_far
    have hs_lt := hs_lt_crit (32 * N₁)
    dsimp only [b'] at hb'_le
    linarith
  have hleft_cold : ∀ (β : ℝ), β < β_crit → ∃ b : ℝ, β < b ∧ b < β_crit ∧
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        swapDefect4D G L.carrier.wilsonPlaq b N ≤ 1 / 700 := by
    intro β hβ
    obtain ⟨k, hk⟩ := (tendsto_order.mp htend_s).1 β hβ |>.exists
    refine ⟨s_seq k, hk, hs_lt_crit k, 32 * (2 ^ k * M),
      Nat.mul_pos (by norm_num) (hpos_k k), fun N hN ↦ ?_⟩
    exact (carrier_far L.carrier (s_seq k) (hpos_k k) (lastColdOf_mem G L (hpos_k k)) hN).2
  have hex_c : ∀ k : ℕ, ∃ c : ℝ,
      s_seq k ≤ c ∧ c ≤ s_seq (k + 1) ∧
      swapDefect4D G L.carrier.wilsonPlaq c (2 ^ k * M) ≤ 1 / 75 ∧
      0 < defectSlope L.carrier.wilsonPlaq c (2 ^ k * M) ∧
      1 / (2400 * defectSlope L.carrier.wilsonPlaq c (2 ^ k * M)) <
        s_seq (k + 1) - s_seq k := fun k ↦ by
    dsimp only [s_seq]
    rw [hsucc_eq k]
    exact exists_sublevel_slope_gt_inv_step G L (hpos_k k)
  choose c hc_spec using hex_c
  have htend_c : Tendsto c atTop (𝓝 β_crit) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htend_s
      (htend_s.comp (tendsto_add_atTop_nat 1))
      (fun k ↦ (hc_spec k).1) (fun k ↦ (hc_spec k).2.1)
  have hsum_c : ∀ m : ℕ, ∑ k ∈ Finset.range m,
      1 / (2400 * defectSlope L.carrier.wilsonPlaq (c k) (2 ^ k * M)) ≤
        β_crit - lastColdOf G L M := by
    intro m
    have htelesc : ∑ k ∈ Finset.range m, (s_seq (k + 1) - s_seq k) = s_seq m - s_seq 0 := by
      induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hle1 : ∑ k ∈ Finset.range m,
        1 / (2400 * defectSlope L.carrier.wilsonPlaq (c k) (2 ^ k * M)) ≤
        ∑ k ∈ Finset.range m, (s_seq (k + 1) - s_seq k) :=
      Finset.sum_le_sum fun k _ ↦ (hc_spec k).2.2.2.2.le
    rw [htelesc] at hle1
    have hs0 : s_seq 0 = lastColdOf G L M := by dsimp only [s_seq]; simp
    rw [hs0] at hle1
    linarith [hs_le_crit m]
  have hM0 : s_seq 0 = lastColdOf G L M := by dsimp only [s_seq]; simp
  refine ⟨β_crit, by rw [← hM0]; exact hs_lt_crit 0, hs_strict, htend_s, hhot_above,
    hleft_cold, c, htend_c, fun k ↦ ?_, hsum_c⟩
  exact ⟨(hc_spec k).1, (hc_spec k).2.1.trans_lt (hs_lt_crit (k + 1)),
    (hc_spec k).2.2.1, (hc_spec k).2.2.2.1⟩

/-! ## Section 4 (`FCCP4`). Exact Compact-Ceiling Equivalence (`IFF`) & Continuous `β`-Envelopes -/

/-- **`FCCP4a` (`unboundedCold_iff_compact_ceiling_divergent_slopes`).**
    **Exact Compact-Coupling Equivalence for `(UNB)`:** for any `0 < M`,
    `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` holds **if and only if** for every finite
    ceiling `0 < B`, there exist `J : Set ℕ` and `K : ℕ → ℝ` (`0 < K k` on `J`, divergent
    reciprocal series on `J`) bounding `defectSlope` on the **compact** slice
    `[lastColdOf G L (2 ^ k * M), B] ∩ {swapDefect4D ≤ 1 / 75}`! -/
theorem unboundedCold_iff_compact_ceiling_divergent_slopes {M : ℕ} (hM : 0 < M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      ∀ {B : ℝ}, 0 < B →
        ∃ (J : Set ℕ) (K : ℕ → ℝ),
          (∀ k ∈ J, 0 < K k) ∧
          (∀ k ∈ J, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K k) ∧
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
            atTop atTop := by
  constructor
  · intro hunb B _hB
    have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop := by
      have h2_ge : ∀ k : ℕ, k ≤ 2 ^ k * M := fun k ↦
        (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM)
      exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hunb).comp
        (tendsto_atTop_mono h2_ge tendsto_id)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (B + 1))
    set J : Set ℕ := {k : ℕ | k₀ ≤ k}
    have hJ_inf : J.Infinite := Set.Ici_infinite k₀
    refine ⟨J, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun k hk β hlo hhi _ ↦ ?_, ?_⟩
    · have hgt : B + 1 ≤ lastColdOf G L (2 ^ k * M) := hk₀ k hk
      linarith
    · simpa only [mul_one] using
        tendsto_sum_indicator_const_of_infinite hJ_inf (by norm_num : (0 : ℝ) < 1 / 1200)
  · intro h_cpt
    by_contra hnot
    obtain ⟨β_crit, hM_lt, _, _, hhot_crit, _, _⟩ :=
      sharp_critical_coupling_of_not_unboundedCold G L hM hnot
    have hcrit_pos : 0 < β_crit := (lastColdOf_pos G L hM).trans hM_lt
    obtain ⟨J, K, hK_pos, hslope_B, hdiv⟩ := h_cpt hcrit_pos
    have hpos_k : ∀ k : ℕ, 0 < 2 ^ k * M := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
    have hsucc_eq : ∀ k : ℕ, 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := fun k ↦ by ring
    have hall_le_crit : ∀ k : ℕ, lastColdOf G L (2 ^ k * M) ≤ β_crit := fun k ↦ by
      by_contra hgt
      have h1 := hhot_crit (lastColdOf G L (2 ^ k * M)) (not_le.mp hgt).le
        (2 ^ k * M) (hpos_k k)
      have h2 : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (2 ^ k * M) ≤
          1 / 80 := lastColdOf_mem G L (hpos_k k)
      linarith
    exact hnot (unboundedCold_of_slopes_on G L hM J K hK_pos
      (fun k hk β hlo h75 ↦ hslope_B k hk β hlo
        ((sublevel_le_lastColdOf_double G L (hpos_k k) h75).trans
          (by rw [← hsucc_eq k]; exact hall_le_crit (k + 1))) h75) hdiv)

/-- **`FCCP4b` (`unboundedCold_of_continuous_envelope_linear_slopes`).**
    **Elimination of UV Coupling-Growth Stalling for `(UNB)`:** for **any** continuous coupling
    envelope `F_env : ℝ → ℝ` (for example `F_env β = C₀ * exp (C₁ * β)` or `C₀ * (1 + β) ^ p`), if
    `defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ F_env β * ((k : ℝ) + 1)` on the `[1/80, 1/75]`
    sublevel of every side `2 ^ k * M`, then `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`
    holds unconditionally! -/
theorem unboundedCold_of_continuous_envelope_linear_slopes {M : ℕ} (hM : 0 < M)
    {F_env : ℝ → ℝ} (hF : Continuous F_env)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ F_env β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine (unboundedCold_iff_compact_ceiling_divergent_slopes G L hM).mpr fun {B} hB ↦ ?_
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).bddAbove_image hF.continuousOn
  set C_B : ℝ := max 1 C₀
  have hCB_pos : 0 < C_B := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hpos : (0 : ℝ) < 1 / (1200 * C_B) := one_div_pos.mpr (mul_pos (by norm_num) hCB_pos)
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (Set.univ : Set ℕ).indicator (fun j : ℕ ↦ 1 / (1200 * (C_B * ((j : ℝ) + 1)))) j)
      atTop atTop := by
    refine h2.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.indicator_univ, one_div_mul_one_div, mul_assoc]
  refine ⟨Set.univ, fun k ↦ C_B * ((k : ℝ) + 1),
    fun k _ ↦ mul_pos hCB_pos (by positivity),
    fun k _ β hlo hhi h75 ↦ ?_, hdiv⟩
  have hpos_k : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hβ_nn : 0 ≤ β := (lastColdOf_pos G L hpos_k).le.trans hlo
  have hF_le : F_env β ≤ C_B :=
    (hC₀ (Set.mem_image_of_mem F_env ⟨hβ_nn, hhi⟩)).trans (le_max_right 1 C₀)
  exact (hslope k β hlo h75).trans (mul_le_mul_of_nonneg_right hF_le (by positivity))

end Simple

end

end Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
