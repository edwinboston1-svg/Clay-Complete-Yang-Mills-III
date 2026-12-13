/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SublevelSlopeOnFrequentSides4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Zero-Derivative Compact-Window Equivalence for `(UNB)` and Pointwise Neutral-Plus-Flux Steps
# (`Aperanton.FrequentCompactWindowNeutralFluxUNB4D`, `FCWN1`–`FCWN4`)

Manual Wave-7 `HEAD`-only investigation of `(UNB)` (`UnboundedCold`), resolving two structural
barriers simultaneously:
1. **Zero-derivative compact-ceiling equivalence (`FCWN1`):**
   Formalizes the exact `↔` equivalence between
   `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`
   and the zero-derivative frequent-side compact-ceiling step condition: for every finite ceiling
   `0 < B`, there exists `0 < δ` such that for infinitely many `k : ℕ`, either
   `B ≤ lastColdOf G L (2 ^ k * M)` or
   `swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75`,
   together with the divergent-series compact-ceiling step theorem (`FCWN1b`) requiring zero
   derivatives of `swapDefect4D`.
2. **Universal class-function neutral-plus-flux upper bound (`FCWN2`):**
   Using `CB6` (`fluxSum_nonneg` on `boxFull4D L`) and `log (1 + x) ≤ x` on `1 + fluxSum > 0`
   (`one_add_fluxSum_pos`), proves for **every** compact group `G`, continuous class function `s`
   with `s u⁻¹ = s u`, `0 ≤ β`, and central twist homomorphism `τ : A → Fin 4 → G` (`τ 0 = 1`,
   zero unitary-representation sign character `η` needed) that
   `swapDefect4D G s β L ≤ neutralStepDefect G s β L τ + 2 * fluxSum G s β (boxHalf4D L) τ`,
   deducing `lastColdOf G L N + δ ≤ lastColdOf G L (2 * N)` from a **single-point** check at
   `b = lastColdOf G L N + δ`.
3. **Compact-window neutral-plus-flux `(UNB)` weld (`FCWN3`):**
   Welds `FCWN1b` and `FCWN2` so that `neutralStepDefect ≤ 19 / 1500` and `fluxSum ≤ 1 / 3000`
   need ONLY hold at the single target point `b_k = lastColdOf G L (2 ^ k * M) + δ k` whenever
   `lastColdOf G L (2 ^ k * M) < B` (never at `b → +∞` where a fixed box deconfines), specialized
   directly to 4D `SU(2)` (`su2NeutralDefect` and `su2FluxHalf`).
4. **Zero-coupling exact anchor & center-blind contrast (`FCWN4`):**
   Proves `Zt = 1`, `sector 0 = 1`, `fluxSum = 0`, and `neutralStepDefect = 0` identically at
   `β = 0` for every non-trivial character group `A`.

`W = 0` on monotone real sequences, `Real.add_one_le_exp`, and finite abelian character sums.

## What this file proves

- `FCWN1` (`monotone_lastColdOf_dyadic`, `exists_pos_strict_upper_of_not_unboundedCold`,
  `unboundedCold_of_compact_ceiling_divergent_steps`,
  `unboundedCold_iff_frequent_compact_ceiling_step`):
  Monotonicity of `k ↦ lastColdOf G L (2 ^ k * M)`, finite strict upper ceiling under
  `¬ UnboundedCold`, divergent-series zero-derivative compact-ceiling `(UNB)` theorem, and exact
  `↔` frequent-side compact-ceiling equivalence.
- `FCWN2` (`neutralStepDefect`, `swapDefect4D_le_neutralStepDefect_add_two_fluxSum_half`,
  `lastColdOf_step_of_target_neutral_and_flux`):
  Representation-free neutral-plus-flux upper bound on `swapDefect4D` and single-point step gain
  `lastColdOf G L N + δ ≤ lastColdOf G L (2 * N)` from `neutralStepDefect ≤ 19 / 1500` and
  `fluxSum ≤ 1 / 3000` at `lastColdOf G L N + δ`.
- `FCWN3` (`unboundedCold_of_compact_ceiling_neutral_and_flux_steps`,
  `su2_unboundedCold_of_compact_ceiling_neutral_and_flux_steps`):
  Deduces `UnboundedCold` for general `(G, L)` and specifically `SU2Group` from compact-ceiling
  pointwise neutral (`≤ 19 / 1500`) and half-box flux (`≤ 1 / 3000`) bounds along any divergent
  step series on `J ⊆ ℕ`.
- `FCWN4` (`Zt_beta_zero_eq_one`, `fluxSum_and_neutralStepDefect_beta_zero`):
  Exact `β = 0` evaluations `Zt = 1`, `sector 0 = 1`, `fluxSum = 0`, and `neutralStepDefect = 0`.

## What this file does not prove

- `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
- `unboundedCold_of_compact_ceiling_divergent_steps`,
  `unboundedCold_of_compact_ceiling_neutral_and_flux_steps`, and
  `su2_unboundedCold_of_compact_ceiling_neutral_and_flux_steps` take the step defect bounds on `J`
  as explicit hypotheses and do not prove them unconditionally for 4D Wilson Yang–Mills.
-/

set_option autoImplicit false

namespace Aperanton.FrequentCompactWindowNeutralFluxUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-! ## Section 1 (`FCWN1`): Zero-Derivative Compact-Ceiling Step Theorems & `IFF` Equivalence -/

section SimpleGroupSteps

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`FCWN1a` (`monotone_lastColdOf_dyadic`).**
    For every `0 < M`, the dyadic sequence `k ↦ lastColdOf G L (2 ^ k * M)` is monotone. -/
theorem monotone_lastColdOf_dyadic {M : ℕ} (hM : 0 < M) :
    Monotone (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h2 : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
  rw [h2]
  exact lastColdOf_le_double G L (Nat.mul_pos (pow_pos two_pos k) hM)

/-- **`FCWN1b` (`exists_pos_strict_upper_of_not_unboundedCold`).**
    If `¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`, there exists `0 < B` strictly
    bounding `lastColdOf G L (2 ^ k * M) < B` at every dyadic scale `k : ℕ`. -/
theorem exists_pos_strict_upper_of_not_unboundedCold {M : ℕ} (hM : 0 < M)
    (hnot : ¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, lastColdOf G L (2 ^ k * M) < B := by
  have hnot_tend : ¬ Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop :=
    fun ht ↦ hnot (RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM ht)
  rw [tendsto_atTop] at hnot_tend
  push Not at hnot_tend
  obtain ⟨B₀, hB₀⟩ := hnot_tend
  have hfreq := Filter.frequently_atTop.mp hB₀
  have hmono := monotone_lastColdOf_dyadic G L hM
  refine ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1), fun k ↦ ?_⟩
  obtain ⟨m, hkm, hm_lt⟩ := hfreq k
  exact lt_of_le_of_lt (hmono hkm) (hm_lt.trans_le (le_max_left B₀ 1))

/-- **`FCWN1c` (`unboundedCold_of_compact_ceiling_divergent_steps`).**
    **Zero-Derivative Divergent-Series Compact-Ceiling Criterion for `(UNB)`:**
    Suppose for every finite ceiling `0 < B`, there exist `J : Set ℕ` and steps `δ : ℕ → ℝ` whose
    partial sums on `J` tend to `+∞` such that whenever `k ∈ J` and
    `lastColdOf G L (2 ^ k * M) < B`,
    `swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) ≤ 1 / 75`.
    Then `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` holds. -/
theorem unboundedCold_of_compact_ceiling_divergent_steps {M : ℕ} (hM : 0 < M)
    (hstep : ∀ {B : ℝ}, 0 < B →
      ∃ (J : Set ℕ) (δ : ℕ → ℝ),
        (∀ k ∈ J, lastColdOf G L (2 ^ k * M) < B →
          swapDefect4D G L.carrier.wilsonPlaq
            (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) ≤ 1 / 75) ∧
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  by_contra hnot
  obtain ⟨B, hB_pos, hlt_B⟩ := exists_pos_strict_upper_of_not_unboundedCold G L hM hnot
  obtain ⟨J, δ, hJ_step, hdiv⟩ := hstep hB_pos
  have hgain : ∀ k ∈ J,
      lastColdOf G L (2 ^ k * M) + δ k ≤ lastColdOf G L (2 * (2 ^ k * M)) := fun k hk ↦
    lastColdOf_add_le_double G L (Nat.mul_pos (pow_pos two_pos k) hM) (hJ_step k hk (hlt_B k))
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop :=
    tendsto_atTop_mono (lastColdOf_dyadic_ge_on G L hM J δ hgain)
      (tendsto_atTop_add_const_left _ _ hdiv)
  exact hnot (RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM htend)

/-- **`FCWN1d` (`unboundedCold_iff_frequent_compact_ceiling_step`).**
    **Exact Zero-Derivative Frequent-Side Compact-Ceiling Equivalence (`IFF`) for `(UNB)`:**
    `UnboundedCold` holds if and only if for every `0 < B`, some uniform step `0 < δ` keeps
    `swapDefect4D (lastColdOf (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75` or `B ≤ lastColdOf (2 ^ k * M)`
    for infinitely many `k : ℕ`. -/
theorem unboundedCold_iff_frequent_compact_ceiling_step {M : ℕ} (hM : 0 < M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      ∀ {B : ℝ}, 0 < B →
        ∃ δ : ℝ, 0 < δ ∧
          ∃ᶠ k : ℕ in atTop,
            B ≤ lastColdOf G L (2 ^ k * M) ∨
              swapDefect4D G L.carrier.wilsonPlaq
                (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75 := by
  constructor
  · intro hunb B _hB
    have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop := by
      have h2_ge : ∀ k : ℕ, k ≤ 2 ^ k * M := fun k ↦
        (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM)
      exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hunb).comp
        (tendsto_atTop_mono h2_ge tendsto_id)
    refine ⟨1, zero_lt_one, ?_⟩
    exact ((tendsto_atTop.mp htend B).mono fun k hk ↦ Or.inl hk).frequently
  · intro hfreq_all
    refine unboundedCold_of_compact_ceiling_divergent_steps G L hM fun {B} hB ↦ ?_
    obtain ⟨δ, hδ_pos, hfreq⟩ := hfreq_all hB
    set J : Set ℕ := {k : ℕ |
      B ≤ lastColdOf G L (2 ^ k * M) ∨
        swapDefect4D G L.carrier.wilsonPlaq
          (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75}
    have hJ_inf : J.Infinite := Nat.frequently_atTop_iff_infinite.mp hfreq
    refine ⟨J, fun _ ↦ δ, fun k hk hlt ↦ ?_, tendsto_sum_indicator_const_of_infinite hJ_inf hδ_pos⟩
    rcases hk with hge | hle
    · exfalso; linarith
    · exact hle

end SimpleGroupSteps

/-! ## Section 2 (`FCWN2`): Representation-Free Neutral-Plus-Flux Upper Bound & Pointwise Step -/

/-- Neutral-sector swap defect `2 * log Z_{half, 0} - log Z_{full, 0}` for a finite abelian twist
    group `A` and twist family `τ : A → Fin 4 → G`. -/
def neutralStepDefect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) : ℝ :=
  2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
    Real.log (sector G s β (boxFull4D L) τ 0)

section NeutralFluxStep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`FCWN2a` (`swapDefect4D_le_neutralStepDefect_add_two_fluxSum_half`).**
    For any continuous class function `s : G → ℝ` with `s u⁻¹ = s u`, `0 ≤ β`, `L ≥ 1`, and any
    central twist homomorphism `τ : A → Fin 4 → G` (`τ 0 = 1`, `τ (a + b) = τ a * τ b`),
    `swapDefect4D G s β L ≤ neutralStepDefect G s β L τ + 2 * fluxSum G s β (boxHalf4D L) τ`
    (no unitary representation or spatial sign character `η` required). -/
theorem swapDefect4D_le_neutralStepDefect_add_two_fluxSum_half
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G)
    (hτ0 : τ 0 = 1) (hτadd : ∀ a b : A, τ (a + b) = τ a * τ b)
    (hτc : ∀ (a : A) (ν : Fin 4), τ a ν ∈ Subgroup.center G) :
    swapDefect4D G s β L ≤
      neutralStepDefect G s β L τ + 2 * fluxSum G s β (boxHalf4D L) τ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN0 : boxFull4D L 0 = 2 * L := by simp [boxFull4D]
  have hfull_nn : 0 ≤ fluxSum G s β (boxFull4D L) τ :=
    fluxSum_nonneg G hN0 hL hs hs_conj hs_inv β τ hτadd hτc
  have hhalf_pos : 0 < 1 + fluxSum G s β (boxHalf4D L) τ :=
    one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0
  have hlog_half :
      Real.log (1 + fluxSum G s β (boxHalf4D L) τ) ≤ fluxSum G s β (boxHalf4D L) τ := by
    have h := Real.log_le_sub_one_of_pos hhalf_pos
    linarith
  have hlog_full : 0 ≤ Real.log (1 + fluxSum G s β (boxFull4D L) τ) :=
    Real.log_nonneg (by linarith)
  rw [swapDefect4D_eq_neutral_add_flux G hs hβ L τ hτ0]
  unfold neutralStepDefect
  linarith

/-- **`FCWN2b` (`lastColdOf_step_of_target_neutral_and_flux`).**
    Single-point dyadic step: if at `b = lastColdOf G L N + δ` (`0 ≤ b`),
    `neutralStepDefect ≤ 19 / 1500` and `fluxSum ... (boxHalf4D N) ≤ 1 / 3000`, then
    `swapDefect4D G L.carrier.wilsonPlaq b N ≤ 1 / 75` and
    `lastColdOf G L N + δ ≤ lastColdOf G L (2 * N)`. -/
theorem lastColdOf_step_of_target_neutral_and_flux
    (L : IsCompactConnectedSimpleLieGroup G)
    {A : Type*} [AddCommGroup A] [Fintype A]
    {N : ℕ} [NeZero N] (τ : A → Fin 4 → G)
    (hτ0 : τ 0 = 1) (hτadd : ∀ a b : A, τ (a + b) = τ a * τ b)
    (hτc : ∀ (a : A) (ν : Fin 4), τ a ν ∈ Subgroup.center G)
    {δ : ℝ} (hb_nn : 0 ≤ lastColdOf G L N + δ)
    (hneut : neutralStepDefect G L.carrier.wilsonPlaq (lastColdOf G L N + δ) N τ ≤ 19 / 1500)
    (hflux : fluxSum G L.carrier.wilsonPlaq (lastColdOf G L N + δ) (boxHalf4D N) τ ≤ 1 / 3000) :
    swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + δ) N ≤ 1 / 75 ∧
    lastColdOf G L N + δ ≤ lastColdOf G L (2 * N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hub := swapDefect4D_le_neutralStepDefect_add_two_fluxSum_half G
    L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    hb_nn N τ hτ0 hτadd hτc
  have h75 : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + δ) N ≤ 1 / 75 := by linarith
  exact ⟨h75, lastColdOf_add_le_double G L hN h75⟩

/-! ## Section 3 (`FCWN3`): Compact-Window Pointwise Neutral-Plus-Flux `(UNB)` Welds -/

/-- **`FCWN3a` (`unboundedCold_of_compact_ceiling_neutral_and_flux_steps`).**
    **Compact-Window Pointwise Neutral + Flux `(UNB)` Theorem:**
    If for every finite ceiling `0 < B`, there exist `J : Set ℕ` and non-negative steps `δ : ℕ → ℝ`
    on `J` with divergent sum on `J` such that whenever `k ∈ J` and
    `lastColdOf G L (2 ^ k * M) < B`,
    at the single target point `b_k = lastColdOf G L (2 ^ k * M) + δ k` we have
    `neutralStepDefect ≤ 19 / 1500` and `fluxSum (boxHalf4D (2 ^ k * M)) ≤ 1 / 3000`, then
    `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` holds. -/
theorem unboundedCold_of_compact_ceiling_neutral_and_flux_steps
    (L : IsCompactConnectedSimpleLieGroup G)
    {A : Type*} [AddCommGroup A] [Fintype A]
    (τ : A → Fin 4 → G)
    (hτ0 : τ 0 = 1) (hτadd : ∀ a b : A, τ (a + b) = τ a * τ b)
    (hτc : ∀ (a : A) (ν : Fin 4), τ a ν ∈ Subgroup.center G)
    (M : ℕ) [NeZero M]
    (hsteps : ∀ {B : ℝ}, 0 < B →
      ∃ (J : Set ℕ) (δ : ℕ → ℝ),
        (∀ k ∈ J, 0 ≤ δ k) ∧
        (∀ k ∈ J, lastColdOf G L (2 ^ k * M) < B →
          neutralStepDefect G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ k) (2 ^ k * M) τ ≤ 19 / 1500 ∧
            fluxSum G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ k) (boxHalf4D (2 ^ k * M)) τ ≤ 1 / 3000) ∧
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine unboundedCold_of_compact_ceiling_divergent_steps G L hM fun {B} hB ↦ ?_
  obtain ⟨J, δ, hδ_nn, hnf, hdiv⟩ := hsteps hB
  refine ⟨J, δ, fun k hk hlt ↦ ?_, hdiv⟩
  have hNk_pos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hb_nn : 0 ≤ lastColdOf G L (2 ^ k * M) + δ k :=
    add_nonneg (lastColdOf_pos G L hNk_pos).le (hδ_nn k hk)
  obtain ⟨hneut, hflux⟩ := hnf k hk hlt
  exact (lastColdOf_step_of_target_neutral_and_flux G L τ hτ0 hτadd hτc hb_nn hneut hflux).1

/-- **`FCWN3b` (`su2_unboundedCold_of_compact_ceiling_neutral_and_flux_steps`).**
    Concrete 4D `SU(2)` specialization of `FCWN3a` in terms of `su2NeutralDefect` and
    `su2FluxHalf`: pointwise bounds `su2NeutralDefect ≤ 19 / 1500` and `su2FluxHalf ≤ 1 / 3000` at
    `lastColdOf (2 ^ k * M) + δ k` whenever `lastColdOf (2 ^ k * M) < B` give `UnboundedCold`. -/
theorem su2_unboundedCold_of_compact_ceiling_neutral_and_flux_steps
    (M : ℕ) [NeZero M]
    (hsteps : ∀ {B : ℝ}, 0 < B →
      ∃ (J : Set ℕ) (δ : ℕ → ℝ),
        (∀ k ∈ J, 0 ≤ δ k) ∧
        (∀ k ∈ J, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) < B →
          su2NeutralDefect
              (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) + δ k)
              (2 ^ k * M) ≤ 19 / 1500 ∧
            su2FluxHalf
              (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) + δ k)
              (2 ^ k * M) ≤ 1 / 3000) ∧
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  rw [← wilsonPlaq_eq_charPlaq]
  refine unboundedCold_of_compact_ceiling_neutral_and_flux_steps SU2Group
    su2IsCompactConnectedSimpleLieGroup su2Twist su2Twist_zero su2Twist_add su2Twist_mem_center M
    fun {B} hB ↦ ?_
  obtain ⟨J, δ, hδ_nn, hnf, hdiv⟩ := hsteps hB
  refine ⟨J, δ, hδ_nn, fun k hk hlt ↦ ?_, hdiv⟩
  obtain ⟨hn, hf⟩ := hnf k hk hlt
  rw [wilsonPlaq_eq_charPlaq]
  exact ⟨hn, hf⟩

/-! ## Section 4 (`FCWN4`): Exact `β = 0` Anchor Identities -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`FCWN4a` (`Zt_beta_zero_eq_one`).**
    At `β = 0`, every twisted partition function `Zt G s 0 N z` equals `1`. -/
theorem Zt_beta_zero_eq_one (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) :
    Zt G s 0 N z = 1 := by
  unfold Zt twPartition twBoltzmann
  simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul]

/-- **`FCWN4b` (`fluxSum_and_neutralStepDefect_beta_zero`).**
    At `β = 0`, `sector G s 0 N τ 0 = 1`, `fluxSum G s 0 N τ = 0`, and
    `neutralStepDefect G s 0 L τ = 0` identically for every finite abelian twist group `A`. -/
theorem fluxSum_and_neutralStepDefect_beta_zero
    {A : Type*} [AddCommGroup A] [Fintype A]
    (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) [NeZero L]
    (τ : A → Fin 4 → G) :
    sector G s 0 N τ 0 = 1 ∧
    fluxSum G s 0 N τ = 0 ∧
    neutralStepDefect G s 0 L τ = 0 := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsec0 : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], sector G s 0 M τ 0 = 1 := fun M _ ↦ by
    unfold sector
    have hsum : (∑ a : A, ((0 : AddChar A ℂ) a).re * Zt G s 0 M (τ a)) = (Fintype.card A : ℝ) := by
      calc (∑ a : A, ((0 : AddChar A ℂ) a).re * Zt G s 0 M (τ a))
          = ∑ _a : A, (1 : ℝ) := Finset.sum_congr rfl fun a _ ↦ by
              rw [Zt_beta_zero_eq_one G s M, AddChar.zero_apply, Complex.one_re, mul_one]
        _ = (Fintype.card A : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_cancel₀ hcard.ne']
  have hsec_ne : ∀ (ψ : AddChar A ℂ), ψ ≠ 0 → sector G s 0 N τ ψ = 0 := fun ψ hψ ↦ by
    unfold sector
    simp_rw [Zt_beta_zero_eq_one G s N, mul_one, ← Complex.re_sum,
      AddChar.sum_eq_ite ψ, ite_eq_right_iff.mpr fun h ↦ absurd h hψ, Complex.zero_re, mul_zero]
  have hflux0 : fluxSum G s 0 N τ = 0 := by
    classical
    unfold fluxSum
    refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
    rw [hsec_ne ψ (Finset.ne_of_mem_erase hψ), zero_div]
  refine ⟨hsec0 N, hflux0, ?_⟩
  unfold neutralStepDefect
  rw [hsec0 (boxHalf4D L), hsec0 (boxFull4D L), Real.log_one]
  ring

end NeutralFluxStep

end

end Aperanton.FrequentCompactWindowNeutralFluxUNB4D
