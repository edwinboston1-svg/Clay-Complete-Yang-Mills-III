/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D
import Aperanton.CutSlabHeatBathCrossover4D

/-!
# Graded Kotecký–Preiss Dobrushin cold base and the realized-exit weld (`GKPD1`–`GKPD4`)

Pre-code stake: `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 103 (`95a8307db7`, `GKPD1`–`GKPD4`, `14` public declarations + `1 + 4` probes), staked
before any file of this module existed in `LEAN/`.

## What this file proves (`GKPD1`–`GKPD4`)

- `GKPD1` (`embedPatchIdx`, `gradedKPPatchPotential`, `sum_succ_pow_mul_geom_le`,
  `gradedKPPatchPotential_oscBound`):
  Embeds nested patches `PatchLinkIdx k ↪ PatchLinkIdx K_*` (`k ≤ K_*`) preserving
  `offsetSite4D` identically; proves the exact `K`-independent polynomial-geometric bound
  `∑_{k=1}^{K} (k + 1)^m ρ^k ≤ 2^m * m! * ρ / (1 - ρ)^{m+1}` via Pascal telescoping; and proves
  `Measure.OscBound (gradedKPPatchPotential K_* w) d_Φ` with `K_*`-independent total coordinate
  oscillation `∑ i, d_Φ i ≤ 3072 * A * ρ / (1 - ρ)^5`.
- `GKPD2` (`gradedPatchPairOsc`, `gradedKPDobrushinAlpha`,
  `gradedKP_dressedBoltzmann_interdep_and_rangeOne`,
  `gradedKP_dressedCutMid_heatBath_poincare_unconditional`,
  `gradedKP_dressedSwapDefect_cold_at_logCutoff`):
  Builds the scale-graded Dobrushin matrix `gradedPatchPairOsc` with `K_*`-independent and
  `M₀`-independent contraction constant `gradedKPDobrushinAlpha b β c_rect A ρ :=
  18 * b * |β| + 90 * b * |c_rect| + 82575360 * A * ρ / (1 - ρ)^9`; proves a heat-bath Poincaré
  gap `γ₀ * gibbsVar ≤ heatBathDirichlet` on `dressedCutMidBoltzmann4D` for all `τ, u ∈ [0, 1]`,
  all `K_*`, and all bounded observables `h` whenever `gradedKPDobrushinAlpha ≤ 1 - γ₀`; and
  produces `M₀ = 2 ^ m` such that at `K_* = O(ln M₀)`,
  `|dressedSwapDefect4D ... (gradedKPPatchPotential K_* w)| ≤ 1 / 160` whenever
  `gradedKPDobrushinAlpha ≤ 1 / 2`, via `DDB5a`.
- `GKPD3` (`RealizedExitColdAt`, `realizedExit_unboundedCold_noWholeBallPoincare`,
  `gradedKPDobrushin_unboundedCold_of_rgEntrance_noPoincare`):
  Replaces the whole-ball `∀ Φ` quantifier of `UMST4c`'s hypothesis `hpoinc_win`
  (`Reading Log §§62.41(2), 62.60(6)`) by the cold dressed swap defect of each exit record
  (`RealizedExitColdAt`), and proves an `UnboundedCold` bridge on the graded Dobrushin cold base
  (`gradedKPDobrushinAlpha ≤ 1 / 2`) at `K_* = O(ln M₀)` from the hypothesis that the blocked
  weight of bare theories at arbitrarily large coupling equals a dressed weight in that base.
  In the statement of `gradedKPDobrushin_unboundedCold_of_rgEntrance_noPoincare` the conjunct
  `2 ≤ K_s` stands in the antecedent, beside the entrance hypothesis; it holds by the definition
  of `K_s` (a maximum with `2`), so it asks nothing.
- `GKPD4` (`unstructured_vs_graded_dobrushin_separation_4D`, `gkpd_su3_su2_anchor_and_candor`):
  Quantitative separation of `§62.60(6)`'s unstructured `(K_* + 1)^8 B_Φ → ∞` blowup vs graded
  `O(A ρ / (1 - ρ)^9)` stability, plus anchors on `SU(3)` (`SUNGroup 3`) and `SU(2)`
  (`SUNGroup 2`) at `|β| ≤ 1 / 200` and `¬ SimplyConnectedSpace (SONGroup 3)`.

## Attribution (`W = 0` on classical tools)

Dobrushin interdependence, Pascal telescoping, and the `DDB5a` / `CSH3` composition are
classical; the build is the earning.

## What this file does not prove

- The statements of `GKPD2` that carry no hypothesis on the measure hold where
  `gradedKPDobrushinAlpha` is below one, that is at `18 * b * |β| < 1`: strong coupling.
- This file does NOT prove that raw 4D fine-link RG integration descends from arbitrary
  `β_bare → ∞` into the graded Dobrushin cold base `gradedKPDobrushinAlpha ≤ 1 / 2`
  (`5.1(i)` / `52.8(1)–(2)`): the two welds of `GKPD3` take that descent as a hypothesis.
- This file does NOT prove a spectral gap or a coldness bound for the realized exit weight at
  intermediate coupling `β_eff = O(1)`, where `gradedKPDobrushinAlpha > 1`.
- **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.Klitys
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D
open Aperanton.SUNCompactSimpleLieGroup4D

namespace Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

noncomputable section

/-! ## Section 1 (`GKPD1`). Nested Graded Patch Hierarchy, Pascal Tail Sum, & Oscillation -/

section GKPD1GradedHierarchy

/-- Canonical offset embedding `PatchLinkIdx k → PatchLinkIdx r₀` for `k ≤ r₀`,
    preserving `offsetSite4D` definitionally. -/
def embedPatchIdx {k r₀ : ℕ} (hk : k ≤ r₀) (p : PatchLinkIdx k) : PatchLinkIdx r₀ :=
  (fun μ ↦ Fin.castLE (Nat.succ_le_succ hk) (p.1 μ), p.2)

/-- Graded Kotecký–Preiss truncated patch potential `Φ_{K_*}(P) = ∑_{k=1}^{K_*} w_k(P|_k)`
    combining scale-`k` potentials `w k : (PatchLinkIdx k → G) → ℝ` on nested hypercubes. -/
def gradedKPPatchPotential {G : Type*} (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ) (P : PatchLinkIdx K_s → G) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K_s,
    if hk : k ≤ K_s then w k (fun p ↦ P (embedPatchIdx hk p)) else 0

private lemma gradedKPPatchPotential_patchAt4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*}
    (K_s : ℕ) (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ) (U : Link4D N → G) (x : Site4D N) :
    gradedKPPatchPotential K_s w (patchAt4D K_s U x) =
      ∑ k ∈ Finset.Icc 1 K_s, w k (patchAt4D k U x) := by
  unfold gradedKPPatchPotential
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
  simp only [hkle, ↓reduceDIte]
  congr 1

private lemma continuous_gradedKPPatchPotential {G : Type*} [TopologicalSpace G] (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) :
    Continuous (gradedKPPatchPotential K_s w) := by
  unfold gradedKPPatchPotential
  refine continuous_finsetSum _ fun k hk ↦ ?_
  have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
  simp only [hkle, ↓reduceDIte]
  exact (hw_cont k hk).comp (continuous_pi fun p ↦ continuous_apply (embedPatchIdx hkle p))

private lemma isPatchGaugeInvariant_gradedKPPatchPotential {G : Type*} [Group G] (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_gi : ∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k)) :
    IsPatchGaugeInvariant (gradedKPPatchPotential K_s w) := by
  intro g P
  unfold gradedKPPatchPotential
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
  simp only [hkle, ↓reduceDIte]
  let g_k : (Fin 4 → Fin (k + 2)) → G :=
    fun v ↦ g (fun ρ ↦ Fin.castLE (by omega) (v ρ))
  have hrestrict : (fun p : PatchLinkIdx k ↦
      patchGaugeTransform g P (embedPatchIdx hkle p)) =
      patchGaugeTransform g_k (fun q ↦ P (embedPatchIdx hkle q)) := by
    funext p
    unfold patchGaugeTransform
    dsimp only [g_k]
    congr 1
    apply congrArg (fun u ↦ (g u)⁻¹)
    funext ρ; ext
    by_cases hρ : ρ = p.2
    · subst hρ; simp only [embedPatchIdx, Function.update_self, Fin.val_castLE]
    · simp only [embedPatchIdx, Function.update_of_ne hρ, Fin.val_castLE]
  rw [hrestrict]
  exact hw_gi k hk g_k (fun q ↦ P (embedPatchIdx hkle q))

private lemma pow_le_factorial_mul_choose (m k : ℕ) :
    (k + 1) ^ m ≤ Nat.factorial m * Nat.choose (k + m) m := by
  have hfac : Nat.factorial k * (k + 1) ^ m ≤ Nat.factorial (k + m) := by
    induction m with
    | zero => simp only [pow_zero, mul_one, add_zero, le_refl]
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (k + j + 1)]
      exact Nat.mul_le_mul ih (by omega)
  have hch : Nat.choose (k + m) m * Nat.factorial m * Nat.factorial k = Nat.factorial (k + m) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
    have hsub : k + m - m = k := Nat.add_sub_cancel k m
    rw [hsub] at h
    exact h
  have hmul : Nat.factorial k * (k + 1) ^ m ≤
      Nat.factorial k * (Nat.factorial m * Nat.choose (k + m) m) := by
    have hrew : Nat.factorial k * (Nat.factorial m * Nat.choose (k + m) m) =
        Nat.choose (k + m) m * Nat.factorial m * Nat.factorial k := by ring
    rw [hrew, hch]
    exact hfac
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos k)

private lemma sum_choose_mul_geom_le (m K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ k ∈ Finset.range (K + 1), (Nat.choose (k + m) m : ℝ) * ρ ^ k ≤
      1 / (1 - ρ) ^ (m + 1) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction m with
  | zero =>
    have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.range (n + 1), ρ ^ k = 1 - ρ ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hrew : (∑ k ∈ Finset.range (K + 1), (Nat.choose (k + 0) 0 : ℝ) * ρ ^ k) =
        ∑ k ∈ Finset.range (K + 1), ρ ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [hrew, pow_one, le_div_iff₀' h1m, htel K]
    have hnn : 0 ≤ ρ ^ (K + 1) := pow_nonneg hρ0 _
    linarith
  | succ m ih =>
    have htel : ∀ n : ℕ,
        (1 - ρ) * ∑ k ∈ Finset.range (n + 1), (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * ρ ^ k =
          (∑ k ∈ Finset.range (n + 1), (Nat.choose (k + m) m : ℝ) * ρ ^ k) -
          (Nat.choose (n + (m + 1)) (m + 1) : ℝ) * ρ ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
          Nat.cast_one, one_mul, pow_zero, mul_one, pow_one]
      | succ j ihj =>
        have hpas : (Nat.choose (j + 1 + (m + 1)) (m + 1) : ℝ) =
            (Nat.choose (j + 1 + m) m : ℝ) + (Nat.choose (j + (m + 1)) (m + 1) : ℝ) := by
          have hnat : Nat.choose (j + 1 + (m + 1)) (m + 1) =
              Nat.choose (j + 1 + m) m + Nat.choose (j + (m + 1)) (m + 1) := by
            have heq2 : j + (m + 1) = j + 1 + m := by omega
            rw [heq2]
            exact Nat.choose_succ_succ (j + 1 + m) m
          rw [hnat, Nat.cast_add]
        have hL : ∑ k ∈ Finset.range (j + 1 + 1),
              (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * ρ ^ k =
            ∑ k ∈ Finset.range (j + 1), (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * ρ ^ k +
              (Nat.choose (j + 1 + (m + 1)) (m + 1) : ℝ) * ρ ^ (j + 1) :=
          Finset.sum_range_succ _ _
        have hR : ∑ k ∈ Finset.range (j + 1 + 1), (Nat.choose (k + m) m : ℝ) * ρ ^ k =
            ∑ k ∈ Finset.range (j + 1), (Nat.choose (k + m) m : ℝ) * ρ ^ k +
              (Nat.choose (j + 1 + m) m : ℝ) * ρ ^ (j + 1) :=
          Finset.sum_range_succ _ _
        rw [hL, hR, mul_add, ihj, hpas, pow_succ ρ (j + 1)]
        ring
    have hnn : 0 ≤ (Nat.choose (K + (m + 1)) (m + 1) : ℝ) * ρ ^ (K + 1) := by positivity
    have hmul : (1 - ρ) *
        ∑ k ∈ Finset.range (K + 1), (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * ρ ^ k ≤
        1 / (1 - ρ) ^ (m + 1) := by
      rw [htel K]
      linarith
    have hdiv : ∑ k ∈ Finset.range (K + 1), (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * ρ ^ k ≤
        (1 / (1 - ρ) ^ (m + 1)) / (1 - ρ) := (le_div_iff₀' h1m).mpr hmul
    have hrew_rhs : (1 / (1 - ρ) ^ (m + 1)) / (1 - ρ) = 1 / (1 - ρ) ^ (m + 1 + 1) := by
      rw [div_div, ← pow_succ]
    rwa [hrew_rhs] at hdiv

/-- **GKPD1a (`sum_succ_pow_mul_geom_le`):**
    Exact `K`-independent polynomial-geometric bound
    `∑_{k=1}^{K} (k + 1)^m ρ^k ≤ 2^m * m! * ρ / (1 - ρ)^{m+1}`
    for every `m, K : ℕ` and `0 ≤ ρ < 1`. -/
theorem sum_succ_pow_mul_geom_le (m K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℝ) ^ m * ρ ^ k ≤
      (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ / (1 - ρ) ^ (m + 1) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  cases K with
  | zero =>
    have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty]
    positivity
  | succ K' =>
    have hbij : ∑ k ∈ Finset.Icc 1 (K' + 1), ((k + 1 : ℕ) : ℝ) ^ m * ρ ^ k =
        ∑ j ∈ Finset.range (K' + 1), ((j + 2 : ℕ) : ℝ) ^ m * ρ ^ (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have h1 : k - 1 + 2 = k + 1 := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2]
    rw [hbij]
    have hterm : ∀ j : ℕ, ((j + 2 : ℕ) : ℝ) ^ m * ρ ^ (j + 1) ≤
        ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ) * ((Nat.choose (j + m) m : ℝ) * ρ ^ j) := by
      intro j
      have h2j : ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hpow1 : ((j + 2 : ℕ) : ℝ) ^ m ≤ (2 : ℝ) ^ m * ((j + 1 : ℕ) : ℝ) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2j m
      have hpow2 : ((j + 1 : ℕ) : ℝ) ^ m ≤ (Nat.factorial m : ℝ) * (Nat.choose (j + m) m : ℝ) := by
        exact_mod_cast pow_le_factorial_mul_choose m j
      have hcomb : ((j + 2 : ℕ) : ℝ) ^ m ≤
          (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * (Nat.choose (j + m) m : ℝ) := by
        calc ((j + 2 : ℕ) : ℝ) ^ m
            ≤ (2 : ℝ) ^ m * ((j + 1 : ℕ) : ℝ) ^ m := hpow1
          _ ≤ (2 : ℝ) ^ m * ((Nat.factorial m : ℝ) * (Nat.choose (j + m) m : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * (Nat.choose (j + m) m : ℝ) := by ring
      have hpow_r : ρ ^ (j + 1) = ρ * ρ ^ j := by rw [pow_succ, mul_comm]
      rw [hpow_r]
      calc ((j + 2 : ℕ) : ℝ) ^ m * (ρ * ρ ^ j)
          ≤ ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * (Nat.choose (j + m) m : ℝ)) * (ρ * ρ ^ j) :=
            mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ) * ((Nat.choose (j + m) m : ℝ) * ρ ^ j) := by
            ring
    calc ∑ j ∈ Finset.range (K' + 1), ((j + 2 : ℕ) : ℝ) ^ m * ρ ^ (j + 1)
        ≤ ∑ j ∈ Finset.range (K' + 1),
            ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ) * ((Nat.choose (j + m) m : ℝ) * ρ ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ) *
            ∑ j ∈ Finset.range (K' + 1), (Nat.choose (j + m) m : ℝ) * ρ ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ) * (1 / (1 - ρ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (sum_choose_mul_geom_le m K' hρ0 hρ1) (by positivity)
      _ = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ / (1 - ρ) ^ (m + 1) := by ring

private lemma card_patchLinkIdx (k : ℕ) :
    (Fintype.card (PatchLinkIdx k) : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) ^ 4 := by
  have hnat : Fintype.card (PatchLinkIdx k) = 4 * (k + 1) ^ 4 := by
    unfold PatchLinkIdx
    rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [hnat]
  push_cast
  ring

private lemma geom_Icc_sum_le_gkpd {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ρ ^ k ≤ ρ / (1 - ρ) := by
  have h := sum_succ_pow_mul_geom_le 0 K hρ0 hρ1
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one] at h
  exact h

/-- **GKPD1b (`gradedKPPatchPotential_oscBound`):**
    Proves `Measure.OscBound (gradedKPPatchPotential K_* w) d_Φ` with **`K_*`-independent**
    total coordinate oscillation `∑ i, d_Φ i ≤ 3072 * A * ρ / (1 - ρ)^5` and sup-norm
    `|gradedKPPatchPotential K_* w P| ≤ A * ρ / (1 - ρ)`. -/
theorem gradedKPPatchPotential_oscBound {G : Type*} (K_s : ℕ) {A ρ : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) :
    ∃ d_Φ : PatchLinkIdx K_s → ℝ,
      (∀ i, 0 ≤ d_Φ i) ∧
      Measure.OscBound (gradedKPPatchPotential K_s w) d_Φ ∧
      (∑ i : PatchLinkIdx K_s, d_Φ i) ≤ 3072 * A * ρ / (1 - ρ) ^ 5 ∧
      (∀ P, |gradedKPPatchPotential K_s w P| ≤ A * ρ / (1 - ρ)) := by
  let d_Φ : PatchLinkIdx K_s → ℝ := fun i ↦
    ∑ k ∈ Finset.Icc 1 K_s, if (∀ μ : Fin 4, (i.1 μ).val ≤ k) then 2 * A * ρ ^ k else 0
  have hd_nn : ∀ i : PatchLinkIdx K_s, 0 ≤ d_Φ i := fun i ↦
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  have hosc : Measure.OscBound (gradedKPPatchPotential K_s w) d_Φ := by
    intro i P g₁ g₂
    unfold gradedKPPatchPotential
    dsimp only [d_Φ]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
    simp only [hkle, ↓reduceDIte]
    by_cases hle : ∀ μ : Fin 4, (i.1 μ).val ≤ k
    · rw [ite_eq_left hle]
      have h1 := hw_bd k hk (fun p ↦ Function.update P i g₁ (embedPatchIdx hkle p))
      have h2 := hw_bd k hk (fun p ↦ Function.update P i g₂ (embedPatchIdx hkle p))
      have h3 := abs_sub (w k (fun p ↦ Function.update P i g₁ (embedPatchIdx hkle p)))
        (w k (fun p ↦ Function.update P i g₂ (embedPatchIdx hkle p)))
      linarith
    · simp only [hle, ↓reduceIte]
      have hne_all : ∀ p : PatchLinkIdx k, embedPatchIdx hkle p ≠ i := by
        intro p heq
        apply hle
        intro μ
        have hμ := congrArg (fun q : PatchLinkIdx K_s ↦ (q.1 μ).val) heq
        dsimp only [embedPatchIdx, Fin.val_castLE] at hμ
        rw [← hμ]
        exact Nat.lt_succ_iff.mp (p.1 μ).isLt
      have hsame : (fun p : PatchLinkIdx k ↦ Function.update P i g₁ (embedPatchIdx hkle p)) =
          (fun p : PatchLinkIdx k ↦ Function.update P i g₂ (embedPatchIdx hkle p)) := by
        funext p
        rw [Function.update_of_ne (hne_all p), Function.update_of_ne (hne_all p)]
      rw [hsame, sub_self, abs_zero]
  have hsum : (∑ i : PatchLinkIdx K_s, d_Φ i) ≤ 3072 * A * ρ / (1 - ρ) ^ 5 := by
    dsimp only [d_Φ]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.Icc 1 K_s,
        (∑ i : PatchLinkIdx K_s, if (∀ μ : Fin 4, (i.1 μ).val ≤ k) then 2 * A * ρ ^ k else 0) =
          8 * A * (((k + 1 : ℕ) : ℝ) ^ 4 * ρ ^ k) := by
      intro k hk
      have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : PatchLinkIdx K_s ↦
          ∀ μ : Fin 4, (i.1 μ).val ≤ k)).card = Fintype.card (PatchLinkIdx k) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij' (fun i hi ↦ (fun μ ↦ ⟨(i.1 μ).val,
            Nat.lt_succ_of_le ((Finset.mem_filter.mp hi).2 μ)⟩, i.2))
          (fun p _ ↦ embedPatchIdx hkle p) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun μ ↦ ?_⟩
          exact Nat.lt_succ_iff.mp (p.1 μ).isLt
        · intro i hi
          refine Prod.ext (funext fun μ ↦ Fin.ext rfl) rfl
        · intro p _
          refine Prod.ext (funext fun μ ↦ Fin.ext rfl) rfl
      rw [hcard, card_patchLinkIdx k]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have h4 := sum_succ_pow_mul_geom_le 4 K_s hρ0 hρ1
    have hfact4 : ((2 : ℝ) ^ 4 * (Nat.factorial 4 : ℝ)) = 384 := by norm_num [Nat.factorial]
    calc 8 * A * ∑ k ∈ Finset.Icc 1 K_s, ((k + 1 : ℕ) : ℝ) ^ 4 * ρ ^ k
        ≤ 8 * A * ((2 : ℝ) ^ 4 * (Nat.factorial 4 : ℝ) * ρ / (1 - ρ) ^ (4 + 1)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 3072 * A * ρ / (1 - ρ) ^ 5 := by
          rw [show (2 : ℝ) ^ 4 * (Nat.factorial 4 : ℝ) * ρ =
              ((2 : ℝ) ^ 4 * (Nat.factorial 4 : ℝ)) * ρ by ring, hfact4]
          ring
  have hsup : ∀ P, |gradedKPPatchPotential K_s w P| ≤ A * ρ / (1 - ρ) := by
    intro P
    unfold gradedKPPatchPotential
    calc |∑ k ∈ Finset.Icc 1 K_s, if hk : k ≤ K_s then w k (fun p ↦ P (embedPatchIdx hk p)) else 0|
        ≤ ∑ k ∈ Finset.Icc 1 K_s,
            |if hk : k ≤ K_s then w k (fun p ↦ P (embedPatchIdx hk p)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K_s, A * ρ ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
          simp only [hkle, ↓reduceDIte]
          exact hw_bd k hk _
      _ = A * ∑ k ∈ Finset.Icc 1 K_s, ρ ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (ρ / (1 - ρ)) := mul_le_mul_of_nonneg_left (geom_Icc_sum_le_gkpd hρ0 hρ1 K_s) hA
      _ = A * ρ / (1 - ρ) := (mul_div_assoc _ _ _).symm
  exact ⟨d_Φ, hd_nn, hosc, hsum, hsup⟩

end GKPD1GradedHierarchy

/-! ## Section 2 (`GKPD2`). `K_*`-Independent Graded Dobrushin, Unconditional Poincaré, & `DDB5a` -/

section GKPD2DobrushinAndPoincare

/-- Scale-graded patch pair-interdependence kernel summing `patchPairOsc` across scales
    `1 ≤ k ≤ K_*` with scale-`k` oscillation `2 * A * ρ ^ k`. -/
def gradedPatchPairOsc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (K_s : ℕ) (A ρ : ℝ)
    (e e' : Link4D N) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K_s, patchPairOsc (fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) e e'

/-- Exact `K_*`-independent and `M₀`-independent Dobrushin contraction constant for a
    graded Kotecký–Preiss hierarchy `|w_k| ≤ A * ρ ^ k` (`82575360 = 8 * 2^8 * 8!`). -/
def gradedKPDobrushinAlpha (b β c_rect A ρ : ℝ) : ℝ :=
  18 * b * |β| + 90 * b * |c_rect| + 82575360 * A * ρ / (1 - ρ) ^ 9

private lemma gradedPatchPairOsc_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (K_s : ℕ)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (e e' : Link4D N) :
    0 ≤ gradedPatchPairOsc K_s A ρ e e' :=
  Finset.sum_nonneg fun _ _ ↦ patchPairOsc_nonneg (fun _ ↦ by positivity) e e'

private lemma sum_gradedPatchPairOsc_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (K_s : ℕ)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (e : Link4D N) :
    ∑ e' : Link4D N, (if e = e' then 0 else gradedPatchPairOsc K_s A ρ e e') ≤
      82575360 * A * ρ / (1 - ρ) ^ 9 := by
  have hle : ∀ e' : Link4D N,
      (if e = e' then 0 else gradedPatchPairOsc K_s A ρ e e') ≤
        gradedPatchPairOsc K_s A ρ e e' := by
    intro e'
    split_ifs
    · exact gradedPatchPairOsc_nonneg K_s hA hρ0 e e'
    · exact le_rfl
  refine (Finset.sum_le_sum fun e' _ ↦ hle e').trans ?_
  unfold gradedPatchPairOsc
  rw [Finset.sum_comm]
  have hscale : ∀ k ∈ Finset.Icc 1 K_s,
      (∑ e' : Link4D N, patchPairOsc (fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) e e') ≤
        8 * A * (((k + 1 : ℕ) : ℝ) ^ 8 * ρ ^ k) := by
    intro k _
    have h1 := sum_patchPairOsc_le (N := N) (r₀ := k)
      (d_Φ := fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) (fun _ ↦ by positivity) e
    have hsum_j : (∑ _j : PatchLinkIdx k, 2 * A * ρ ^ k) =
        4 * ((k + 1 : ℕ) : ℝ) ^ 4 * (2 * A * ρ ^ k) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_patchLinkIdx k]
    rw [hsum_j] at h1
    linarith
  have h8 := sum_succ_pow_mul_geom_le 8 K_s hρ0 hρ1
  have hfact8 : ((2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ)) = 10321920 := by
    norm_num [Nat.factorial]
  calc ∑ k ∈ Finset.Icc 1 K_s,
        ∑ e' : Link4D N, patchPairOsc (fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) e e'
      ≤ ∑ k ∈ Finset.Icc 1 K_s, 8 * A * (((k + 1 : ℕ) : ℝ) ^ 8 * ρ ^ k) :=
        Finset.sum_le_sum hscale
    _ = 8 * A * ∑ k ∈ Finset.Icc 1 K_s, ((k + 1 : ℕ) : ℝ) ^ 8 * ρ ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * A * ((2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ) * ρ / (1 - ρ) ^ (8 + 1)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = 82575360 * A * ρ / (1 - ρ) ^ 9 := by
        rw [show (2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ) * ρ =
            ((2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ)) * ρ by ring, hfact8]
        ring

private lemma abs_weighted_patchAction_update_sub_le {G : Type*} {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {r₀ : ℕ} (hrN : ∀ μ : Fin 4, r₀ < N μ)
    (c : Site4D N → ℝ) (hc : ∀ x, |c x| ≤ 1)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} {d_Φ : PatchLinkIdx r₀ → ℝ}
    (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    {e e' : Link4D N} (hne : e ≠ e') (ω : Link4D N → G) (h : G) :
    ∃ T_Φ : ℝ, ∀ g' : G,
      |(∑ x : Site4D N, c x * Φ (patchAt4D r₀ (Function.update (Function.update ω e' h) e g') x)) -
       (∑ x : Site4D N, c x * Φ (patchAt4D r₀ (Function.update ω e g') x)) - T_Φ| ≤
        patchPairOsc d_Φ e e' := by
  refine ⟨∑ x : Site4D N,
    if ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e then
      c x * (Φ (patchAt4D r₀ (Function.update ω e' h) x) - Φ (patchAt4D r₀ ω x))
    else 0, fun g' ↦ ?_⟩
  unfold patchPairOsc
  simp only [hne, ↓reduceIte]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  by_cases hi_ex : ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e
  · obtain ⟨i₀, hi₀⟩ := hi_ex
    split_ifs with hcond
    · exact absurd hi₀ (hcond i₀)
    · rw [sub_zero, ← mul_sub, abs_mul]
      by_cases hj_ex : ∃ j : PatchLinkIdx r₀, (offsetSite4D x j.1, j.2) = e'
      · obtain ⟨j₀, hj₀⟩ := hj_ex
        have hij : i₀ ≠ j₀ := fun hij_eq ↦ hne (hi₀ ▸ hj₀ ▸ hij_eq ▸ rfl)
        have hp1 : patchAt4D r₀ (Function.update (Function.update ω e' h) e g') x =
            Function.update (Function.update (patchAt4D r₀ ω x) i₀ g') j₀ h := by
          rw [Function.update_comm hne.symm, ← hi₀, ← hj₀,
            patchAt4D_update_eq hrN _ x j₀ h, patchAt4D_update_eq hrN _ x i₀ g']
        have hp2 : patchAt4D r₀ (Function.update ω e g') x =
            Function.update (Function.update (patchAt4D r₀ ω x) i₀ g') j₀ (ω e') := by
          rw [← hi₀, patchAt4D_update_eq hrN _ x i₀ g']
          funext q
          by_cases hqj : q = j₀
          · subst hqj
            rw [Function.update_self, Function.update_of_ne hij.symm, ← hj₀]
            rfl
          · rw [Function.update_of_ne hqj]
        have hbd : |Φ (patchAt4D r₀ (Function.update (Function.update ω e' h) e g') x) -
            Φ (patchAt4D r₀ (Function.update ω e g') x)| ≤ d_Φ j₀ := by
          rw [hp1, hp2]
          exact hosc j₀ (Function.update (patchAt4D r₀ ω x) i₀ g') h (ω e')
        have hcx : |c x| * |Φ (patchAt4D r₀ (Function.update (Function.update ω e' h) e g') x) -
            Φ (patchAt4D r₀ (Function.update ω e g') x)| ≤ d_Φ j₀ := by
          have hmul := mul_le_mul (hc x) hbd (abs_nonneg _) zero_le_one
          linarith
        have hterm_ge : d_Φ j₀ ≤ ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
            if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e'
            then d_Φ j else 0 := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun i : PatchLinkIdx r₀ ↦ ∑ j : PatchLinkIdx r₀,
              if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e'
              then d_Φ j else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hd j, le_rfl])
            (Finset.mem_univ i₀))
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun j : PatchLinkIdx r₀ ↦
              if (offsetSite4D x i₀.1, i₀.2) = e ∧ (offsetSite4D x j.1, j.2) = e'
              then d_Φ j else 0)
            (fun j _ ↦ by split_ifs; exacts [hd j, le_rfl])
            (Finset.mem_univ j₀))
          simp only [hi₀, hj₀, and_self, ↓reduceIte, le_refl]
        exact hcx.trans hterm_ge
      · have hj_all : ∀ j : PatchLinkIdx r₀, (offsetSite4D x j.1, j.2) ≠ e' :=
          fun j hj ↦ hj_ex ⟨j, hj⟩
        rw [Function.update_comm hne.symm, patchAt4D_update_of_forall_ne _ x hj_all h,
          sub_self, abs_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs; exacts [hd j, le_rfl]
  · have hi_all : ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e :=
      fun i hi ↦ hi_ex ⟨i, hi⟩
    split_ifs
    rw [patchAt4D_update_of_forall_ne _ x hi_all g',
      patchAt4D_update_of_forall_ne _ x hi_all g', mul_sub, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [hd j, le_rfl]

private lemma dressedSiteWeighted_weight_and_interdep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {K_s : ℕ}
    (hrN : ∀ μ : Fin 4, K_s < N μ)
    (c : Site4D N → ℝ) (hc : ∀ x, |c x| ≤ 1)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) :
    let Φ := gradedKPPatchPotential K_s w
    let W : (Link4D N → G) → ℝ := fun U ↦
      Real.exp (∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x U)
    (∃ m M : ℝ, Measure.Weight W m M) ∧
    Measure.Interdep (probHaar G) W
      (dressedLinkC (b * |β|) (b * |c_rect|) (gradedPatchPairOsc K_s A ρ)) := by
  intro Φ W
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hΦ_cont : Continuous Φ := continuous_gradedKPPatchPotential K_s w hw_cont
  have ⟨_, _, _, _, hΦ_sup⟩ := gradedKPPatchPotential_oscBound K_s hA hρ0 hρ1 w hw_bd
  let Bsite : ℝ := |β| * (6 * b) + |c_rect| * (12 * b) + A * ρ / (1 - ρ)
  have hsite_bd : ∀ (x : Site4D N) (U : Link4D N → G),
      |dressedSiteTerm s β c_rect Φ x U| ≤ Bsite := by
    intro x U
    unfold dressedSiteTerm
    have hp : |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun _ _ ↦ hb _).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_orientedPlanes4D]
      push_cast; exact le_rfl
    have hr : |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hμ : ∀ μ : Fin 4, |∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D U x μ ν)| ≤ 3 * b := by
        intro μ
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun _ _ ↦ hb _).trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      refine (Finset.sum_le_sum fun μ _ ↦ hμ μ).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h43 : ((4 : ℕ) : ℝ) * (3 * b) = 12 * b := by push_cast; ring
      exact h43.le
    have h1 := abs_add_le
      (β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq)) +
        c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν))
      (Φ (patchAt4D K_s U x))
    have h2 := abs_add_le
      (β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq)))
      (c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν))
    rw [abs_mul] at h2
    rw [abs_mul] at h2
    have hφ := hΦ_sup (patchAt4D K_s U x)
    have hbp : |β| * |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ |β| * (6 * b) :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have hbr : |c_rect| * |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D U x μ ν)| ≤ |c_rect| * (12 * b) :=
      mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    dsimp only [Bsite]
    linarith
  let Btot : ℝ := (Fintype.card (Site4D N) : ℝ) * Bsite
  have hcont_W : Continuous W := Real.continuous_exp.comp
    (continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_dressedSiteTerm hs β c_rect hΦ_cont x))
  have habs_tot : ∀ U : Link4D N → G,
      |∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x U| ≤ Btot := fun U ↦
    calc |∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x U|
        ≤ ∑ x : Site4D N, |c x * dressedSiteTerm s β c_rect Φ x U| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D N, Bsite := Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul]
          calc |c x| * |dressedSiteTerm s β c_rect Φ x U|
              ≤ 1 * Bsite := mul_le_mul (hc x) (hsite_bd x U) (abs_nonneg _) zero_le_one
            _ = Bsite := one_mul _
      _ = Btot := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : Measure.Weight W (Real.exp (-Btot)) (Real.exp Btot) := {
    meas := hcont_W.measurable
    mpos := Real.exp_pos _
    lo := fun U ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (habs_tot U))
    hi := fun U ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (habs_tot U))
  }
  refine ⟨⟨Real.exp (-Btot), Real.exp Btot, hW⟩, ?_⟩
  intro e e' hne ω h
  -- Rewrite exponent into plaquette + rectangle + per-scale graded patch sums
  have hexp_split : ∀ U : Link4D N → G,
      (∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x U) =
        (∑ p : Plaquette4D N, (c p.1 * β) * s (plaquetteHolonomy4D U p)) +
        (∑ r : Rect1x2_4D N, (c r.1 * c_rect) * s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)) +
        (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, c x * w k (patchAt4D k U x)) := by
    intro U
    have h1 : (∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x U) =
        (∑ x : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (c x * β) * s (plaquetteHolonomy4D U (x, pq))) +
        (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (c x * c_rect) * s (rect1x2Holonomy4D U x μ ν)) +
        (∑ x : Site4D N, c x * Φ (patchAt4D K_s U x)) := by
      have ht : ∀ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x U =
          (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (c x * β) * s (plaquetteHolonomy4D U (x, pq))) +
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (c x * c_rect) * s (rect1x2Holonomy4D U x μ ν)) +
          c x * Φ (patchAt4D K_s U x) := by
        intro x
        unfold dressedSiteTerm
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.mul_sum _ _ _
      simp_rw [ht, Finset.sum_add_distrib]
    rw [h1]
    have hp : (∑ x : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (c x * β) * s (plaquetteHolonomy4D U (x, pq))) =
        ∑ p : Plaquette4D N, (c p.1 * β) * s (plaquetteHolonomy4D U p) :=
      (Fintype.sum_prod_type (fun p : Plaquette4D N ↦
        (c p.1 * β) * s (plaquetteHolonomy4D U p))).symm
    have hr : (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        (c x * c_rect) * s (rect1x2Holonomy4D U x μ ν)) =
        ∑ r : Rect1x2_4D N, (c r.1 * c_rect) * s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2) := by
      have hr1 := (Fintype.sum_prod_type (fun r : Rect1x2_4D N ↦
        (c r.1 * c_rect) * s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2))).symm
      rw [← hr1]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hbi : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (c x * c_rect) * s (rect1x2Holonomy4D U x μ ν)) =
          ∑ mn : { mn : Fin 4 × Fin 4 // mn.1 ≠ mn.2 },
            (c x * c_rect) * s (rect1x2Holonomy4D U x mn.1.1 mn.1.2) := by
        have hL : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (c x * c_rect) * s (rect1x2Holonomy4D U x μ ν)) =
            (c x * c_rect) * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
              s (rect1x2Holonomy4D U x μ ν) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hL, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun q hq ↦
            ⟨(q.1, q.2), (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1.symm⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro q₁ _ q₂ _ heq
          have h1' := congrArg (fun z : { mn : Fin 4 × Fin 4 // mn.1 ≠ mn.2 } ↦ z.1.1) heq
          have h2' := congrArg (fun z : { mn : Fin 4 × Fin 4 // mn.1 ≠ mn.2 } ↦ z.1.2) heq
          cases q₁; cases q₂; dsimp only at h1' h2'; subst h1'; subst h2'; rfl
        · intro mn _
          exact ⟨⟨mn.1.1, mn.1.2⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_erase.mpr ⟨mn.2.symm, Finset.mem_univ _⟩⟩,
            Subtype.ext (Prod.ext rfl rfl)⟩
      exact hbi
    have hφ : (∑ x : Site4D N, c x * Φ (patchAt4D K_s U x)) =
        ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, c x * w k (patchAt4D k U x) := by
      have hsite : ∀ x : Site4D N, c x * Φ (patchAt4D K_s U x) =
          ∑ k ∈ Finset.Icc 1 K_s, c x * w k (patchAt4D k U x) := by
        intro x
        dsimp only [Φ]
        rw [gradedKPPatchPotential_patchAt4D, Finset.mul_sum]
      simp_rw [hsite]
      exact Finset.sum_comm
    rw [hp, hr, hφ]
  let T_p : ℝ := ∑ p : Plaquette4D N,
    if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
      (c p.1 * β) * (s (plaquetteHolonomy4D (Function.update ω e' h) p) -
        s (plaquetteHolonomy4D ω p))
    else 0
  let T_r : ℝ := ∑ r : Rect1x2_4D N,
    if e' ∈ rectBoundary r ∧ e ∉ rectBoundary r then
      (c r.1 * c_rect) * (s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
        s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2))
    else 0
  have hT_scale : ∀ k ∈ Finset.Icc 1 K_s,
      ∃ T_k : ℝ, ∀ g : G,
        |(∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update (Function.update ω e' h) e g) x)) -
         (∑ x : Site4D N, c x * w k (patchAt4D k (Function.update ω e g) x)) - T_k| ≤
          patchPairOsc (fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) e e' := by
    intro k hk
    have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
    have hkN : ∀ μ : Fin 4, k < N μ := fun μ ↦ lt_of_le_of_lt hkle (hrN μ)
    have hosc_k : Measure.OscBound (w k) (fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) := by
      intro i P g₁ g₂
      have h1 := hw_bd k hk (Function.update P i g₁)
      have h2 := hw_bd k hk (Function.update P i g₂)
      have h3 := abs_sub (w k (Function.update P i g₁)) (w k (Function.update P i g₂))
      linarith
    exact abs_weighted_patchAction_update_sub_le hkN c hc (fun _ ↦ by positivity) hosc_k hne ω h
  classical
  have hT_all : ∀ k : ℕ, ∃ T_k : ℝ, k ∈ Finset.Icc 1 K_s → ∀ g : G,
      |(∑ x : Site4D N,
          c x * w k (patchAt4D k (Function.update (Function.update ω e' h) e g) x)) -
       (∑ x : Site4D N, c x * w k (patchAt4D k (Function.update ω e g) x)) - T_k| ≤
        patchPairOsc (fun _ : PatchLinkIdx k ↦ 2 * A * ρ ^ k) e e' := fun k ↦ by
    by_cases hk : k ∈ Finset.Icc 1 K_s
    · obtain ⟨T, hT⟩ := hT_scale k hk
      exact ⟨T, fun _ ↦ hT⟩
    · exact ⟨0, fun hk' ↦ absurd hk' hk⟩
  choose T_k hT_k using hT_all
  let T_Φ : ℝ := ∑ k ∈ Finset.Icc 1 K_s, T_k k
  let T_tot : ℝ := T_p + T_r + T_Φ
  let δ : ℝ := 2 * (b * |β| * (commonPlaq e e' : ℝ) +
    b * |c_rect| * (commonRect e e' : ℝ) + gradedPatchPairOsc K_s A ρ e e')
  have hδ_nn : 0 ≤ δ := by
    have := gradedPatchPairOsc_nonneg K_s hA hρ0 e e'
    dsimp only [δ]; positivity
  have hdiff : ∀ g : G,
      |(∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x
          (Function.update (Function.update ω e' h) e g)) -
       (∑ x : Site4D N, c x * dressedSiteTerm s β c_rect Φ x
          (Function.update ω e g)) - T_tot| ≤ δ := by
    intro g
    rw [hexp_split, hexp_split]
    have hp_bd :
        |(∑ p : Plaquette4D N, (c p.1 * β) *
            s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)) -
         (∑ p : Plaquette4D N, (c p.1 * β) *
            s (plaquetteHolonomy4D (Function.update ω e g) p)) - T_p| ≤
          2 * b * |β| * (commonPlaq e e' : ℝ) := by
      dsimp only [T_p]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ p : Plaquette4D N,
          |(c p.1 * β) * s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p) -
           (c p.1 * β) * s (plaquetteHolonomy4D (Function.update ω e g) p) -
           (if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
             (c p.1 * β) * (s (plaquetteHolonomy4D (Function.update ω e' h) p) -
               s (plaquetteHolonomy4D ω p)) else 0)| ≤
            if e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p then 2 * b * |β| else 0 := by
        intro p
        by_cases he' : e' ∈ plaqBoundary p
        · by_cases he : e ∈ plaqBoundary p
          · simp only [he, he', not_true_eq_false, and_false, and_self, ↓reduceIte, sub_zero]
            rw [← mul_sub, abs_mul, abs_mul]
            have h1 := hb (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)
            have h2 := hb (plaquetteHolonomy4D (Function.update ω e g) p)
            have h3 : |s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p) -
                s (plaquetteHolonomy4D (Function.update ω e g) p)| ≤ 2 * b := by
              have hsub := abs_sub
                (s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p))
                (s (plaquetteHolonomy4D (Function.update ω e g) p))
              linarith
            have hcβ : |c p.1| * |β| ≤ |β| := by
              have hmul := mul_le_mul_of_nonneg_right (hc p.1) (abs_nonneg β)
              linarith
            have hprod := mul_le_mul hcβ h3 (abs_nonneg _) (abs_nonneg _)
            linarith
          · rw [plaquetteHolonomy4D_update_of_not_mem _ he,
              plaquetteHolonomy4D_update_of_not_mem _ he]
            simp only [he, he', not_false_eq_true, and_self, false_and, ↓reduceIte]
            have h0 : (c p.1 * β) * s (plaquetteHolonomy4D (Function.update ω e' h) p) -
                (c p.1 * β) * s (plaquetteHolonomy4D ω p) -
                (c p.1 * β) * (s (plaquetteHolonomy4D (Function.update ω e' h) p) -
                  s (plaquetteHolonomy4D ω p)) = 0 := by ring
            rw [h0, abs_zero]
        · rw [Function.update_comm hne.symm, plaquetteHolonomy4D_update_of_not_mem _ he']
          simp only [he', false_and, and_false, ↓reduceIte, sub_self, abs_zero, le_refl]
      refine (Finset.sum_le_sum fun p _ ↦ hpt p).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold commonPlaq
      exact le_of_eq (mul_comm _ _)
    have hr_bd :
        |(∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
            s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
              r.1 r.2.1.1 r.2.1.2)) -
         (∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
            s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)) - T_r| ≤
          2 * b * |c_rect| * (commonRect e e' : ℝ) := by
      dsimp only [T_r]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hrt : ∀ r : Rect1x2_4D N,
          |(c r.1 * c_rect) * s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
              r.1 r.2.1.1 r.2.1.2) -
           (c r.1 * c_rect) * s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2) -
           (if e' ∈ rectBoundary r ∧ e ∉ rectBoundary r then
             (c r.1 * c_rect) *
               (s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
                s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2)) else 0)| ≤
            if e ∈ rectBoundary r ∧ e' ∈ rectBoundary r then 2 * b * |c_rect| else 0 := by
        intro r
        by_cases he' : e' ∈ rectBoundary r
        · by_cases he : e ∈ rectBoundary r
          · simp only [he, he', not_true_eq_false, and_false, and_self, ↓reduceIte, sub_zero]
            rw [← mul_sub, abs_mul, abs_mul]
            have h1 := hb (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
              r.1 r.2.1.1 r.2.1.2)
            have h2 := hb (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)
            have h3 : |s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
                r.1 r.2.1.1 r.2.1.2) -
                s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)| ≤ 2 * b := by
              have hsub := abs_sub
                (s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
                  r.1 r.2.1.1 r.2.1.2))
                (s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2))
              linarith
            have hcc : |c r.1| * |c_rect| ≤ |c_rect| := by
              have hmul := mul_le_mul_of_nonneg_right (hc r.1) (abs_nonneg c_rect)
              linarith
            have hprod := mul_le_mul hcc h3 (abs_nonneg _) (abs_nonneg _)
            linarith
          · rw [rect1x2Holonomy4D_update_of_not_mem _ he, rect1x2Holonomy4D_update_of_not_mem _ he]
            simp only [he, he', not_false_eq_true, and_self, false_and, ↓reduceIte]
            have h0 : (c r.1 * c_rect) *
                s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
                (c r.1 * c_rect) * s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2) -
                (c r.1 * c_rect) *
                  (s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
                    s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2)) = 0 := by ring
            rw [h0, abs_zero]
        · rw [Function.update_comm hne.symm, rect1x2Holonomy4D_update_of_not_mem _ he']
          simp only [he', false_and, and_false, ↓reduceIte, sub_self, abs_zero, le_refl]
      refine (Finset.sum_le_sum fun r _ ↦ hrt r).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold commonRect
      exact le_of_eq (mul_comm _ _)
    have hφ_bd :
        |(∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update (Function.update ω e' h) e g) x)) -
         (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update ω e g) x)) - T_Φ| ≤
          gradedPatchPairOsc K_s A ρ e e' := by
      dsimp only [T_Φ, gradedPatchPairOsc]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      exact hT_k k hk g
    have hnn_g := gradedPatchPairOsc_nonneg K_s hA hρ0 e e'
    have h1 := abs_add_le
      (((∑ p : Plaquette4D N, (c p.1 * β) *
          s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)) -
        (∑ p : Plaquette4D N, (c p.1 * β) *
          s (plaquetteHolonomy4D (Function.update ω e g) p)) - T_p) +
       ((∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
          s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
            r.1 r.2.1.1 r.2.1.2)) -
        (∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
          s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)) - T_r))
      ((∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
          c x * w k (patchAt4D k (Function.update (Function.update ω e' h) e g) x)) -
       (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
          c x * w k (patchAt4D k (Function.update ω e g) x)) - T_Φ)
    have h2 := abs_add_le
      ((∑ p : Plaquette4D N, (c p.1 * β) *
          s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)) -
        (∑ p : Plaquette4D N, (c p.1 * β) *
          s (plaquetteHolonomy4D (Function.update ω e g) p)) - T_p)
      ((∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
          s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
            r.1 r.2.1.1 r.2.1.2)) -
        (∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
          s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)) - T_r)
    have halg :
        ((∑ p : Plaquette4D N, (c p.1 * β) *
            s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)) +
          (∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
            s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
              r.1 r.2.1.1 r.2.1.2)) +
          (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update (Function.update ω e' h) e g) x))) -
        ((∑ p : Plaquette4D N, (c p.1 * β) *
            s (plaquetteHolonomy4D (Function.update ω e g) p)) +
          (∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
            s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)) +
          (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update ω e g) x))) - T_tot =
        ((∑ p : Plaquette4D N, (c p.1 * β) *
            s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)) -
          (∑ p : Plaquette4D N, (c p.1 * β) *
            s (plaquetteHolonomy4D (Function.update ω e g) p)) - T_p) +
        ((∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
            s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g)
              r.1 r.2.1.1 r.2.1.2)) -
          (∑ r : Rect1x2_4D N, (c r.1 * c_rect) *
            s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)) - T_r) +
        ((∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update (Function.update ω e' h) e g) x)) -
          (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N,
            c x * w k (patchAt4D k (Function.update ω e g) x)) - T_Φ) := by
      dsimp only [T_tot]; ring
    rw [halg]
    dsimp only [δ]
    linarith
  have hlo : ∀ g : G, Real.exp T_tot * Real.exp (-δ) * W (Function.update ω e g) ≤
      W (Function.update (Function.update ω e' h) e g) := by
    intro g
    have hk := (abs_le.mp (hdiff g)).1
    dsimp only [W]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhi : ∀ g : G, W (Function.update (Function.update ω e' h) e g) ≤
      Real.exp T_tot * Real.exp δ * W (Function.update ω e g) := by
    intro g
    have hk := (abs_le.mp (hdiff g)).2
    dsimp only [W]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htv := tv_cond_le_of_ratio (μ := probHaar G) hW e ω (Function.update ω e' h)
    (Real.exp_pos T_tot) hδ_nn hlo hhi
  unfold dressedLinkC
  simp only [hne, ↓reduceIte]
  dsimp only [δ] at htv
  linarith

private lemma rangeOne_gradedLinkC_torusCircleLev {L K_s : ℕ} [NeZero L]
    (hK2 : 2 ≤ K_s) (hL : 6 * K_s ≤ L) (c_p c_r A ρ : ℝ) :
    RangeOne (dressedLinkC (N := boxFull4D L) c_p c_r (gradedPatchPairOsc K_s A ρ))
      (torusCircleLev L K_s) := by
  intro e e' hlev
  unfold dressedLinkC
  split_ifs with heq
  · rfl
  · suffices hdist :
        commonPlaq e e' ≠ 0 ∨ commonRect e e' ≠ 0 ∨ gradedPatchPairOsc K_s A ρ e e' ≠ 0 → False by
      have hd1 : commonPlaq e e' = 0 := not_not.mp fun h ↦ hdist (Or.inl h)
      have hd2 : commonRect e e' = 0 := not_not.mp fun h ↦ hdist (Or.inr (Or.inl h))
      have hd3 : gradedPatchPairOsc K_s A ρ e e' = 0 := not_not.mp fun h ↦ hdist (Or.inr (Or.inr h))
      rw [hd1, hd2, hd3]
      simp only [Nat.cast_zero, mul_zero, add_zero]
    intro hne_any
    have h_pair : torusTimeDist (2 * L) (linkTime e) (linkTime e') ≤ K_s := by
      have hr2L : 2 * K_s < boxFull4D L 0 := by change 2 * K_s < 2 * L; omega
      rcases hne_any with hp | hr | hφ
      · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
        obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hp_mem).2
        obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hp1
        obtain ⟨v, hv, he'_v⟩ := offset_of_mem_plaqBoundary hp2
        unfold linkTime
        rw [he_u, he'_v]
        exact torusTimeDist_of_common_base hr2L (p.1 0) (by omega) (by omega)
      · obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hr)
        obtain ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hr_mem).2
        obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hr1
        obtain ⟨v, hv, he'_v⟩ := offset_of_mem_rectBoundary hr2
        unfold linkTime
        rw [he_u, he'_v]
        exact torusTimeDist_of_common_base hr2L (r.1 0) (by omega) (by omega)
      · unfold gradedPatchPairOsc at hφ
        obtain ⟨k, hk, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφ
        have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
        unfold patchPairOsc at hk_ne
        simp only [heq, ↓reduceIte] at hk_ne
        obtain ⟨x, _, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk_ne
        obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_ne
        obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
        have hij : (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hj_ne
        obtain ⟨he_i, he'_j⟩ := hij
        have he_t : e.1 0 = x 0 + ((i.1 0).val : ZMod (boxFull4D L 0)) := by rw [← he_i]; rfl
        have he'_t : e'.1 0 = x 0 + ((j.1 0).val : ZMod (boxFull4D L 0)) := by rw [← he'_j]; rfl
        unfold linkTime
        rw [he_t, he'_t]
        exact (torusTimeDist_of_common_base hr2L (x 0)
          (le_trans (Nat.lt_succ_iff.mp (i.1 0).isLt) hkle)
          (le_trans (Nat.lt_succ_iff.mp (j.1 0).isLt) hkle))
    have h_e : linkTime e < 2 * L := ZMod.val_lt (e.1 0)
    have h_e' : linkTime e' < 2 * L := ZMod.val_lt (e'.1 0)
    have h_mid : L / 2 < 2 * L := by omega
    have htri1 := torusTimeDist_triangle h_e h_e' h_mid
    have htri2 := torusTimeDist_triangle h_e' h_e h_mid
    have hsym : torusTimeDist (2 * L) (linkTime e') (linkTime e) =
        torusTimeDist (2 * L) (linkTime e) (linkTime e') := by
      unfold torusTimeDist; rw [Nat.dist_comm]
    rw [hsym] at htri2
    have hndist : Nat.dist (torusTimeDist (2 * L) (linkTime e) (L / 2))
        (torusTimeDist (2 * L) (linkTime e') (L / 2)) ≤ K_s := by
      unfold Nat.dist; omega
    have hdiv := div_dist_le_one_of_dist_le (by omega : 0 < K_s) hndist
    unfold torusCircleLev at hlev
    unfold Nat.dist at hdiv
    omega

/-- **GKPD2a (`gradedKP_dressedBoltzmann_interdep_and_rangeOne`):**
    Proves `Measure.Interdep` on `dressedBoltzmann4D ... (localPatchAction4D (gradedKPPatchPotential
    K_* w))` with `K_*`-independent row sum `≤ gradedKPDobrushinAlpha b β c_rect A ρ`, plus
    `RangeOne ... (torusCircleLev L K_*)` on `boxFull4D L`. -/
theorem gradedKP_dressedBoltzmann_interdep_and_rangeOne
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L K_s : ℕ} [NeZero L] (hK2 : 2 ≤ K_s) (hL : 6 * K_s ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) :
    let C := dressedLinkC (N := boxFull4D L) (b * |β|) (b * |c_rect|) (gradedPatchPairOsc K_s A ρ)
    (∀ e e', 0 ≤ C e e') ∧
    Measure.Interdep (probHaar G)
      (dressedBoltzmann4D (N := boxFull4D L) s β c_rect
        (localPatchAction4D (gradedKPPatchPotential K_s w))) C ∧
    (∀ e, ∑ e', C e e' ≤ gradedKPDobrushinAlpha b β c_rect A ρ) ∧
    RangeOne C (torusCircleLev L K_s) := by
  intro C
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hN3 : ∀ μ : Fin 4, 3 ≤ boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change 3 ≤ 2 * L <;> omega
  have hrN : ∀ μ : Fin 4, K_s < boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change K_s < 2 * L <;> omega
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' ↦
    dressedLinkC_nonneg (by positivity) (by positivity)
      (gradedPatchPairOsc_nonneg K_s hA hρ0) e e'
  have hrow : ∀ e, ∑ e', C e e' ≤ gradedKPDobrushinAlpha b β c_rect A ρ := by
    intro e
    have h1 := rowsum_dressedLinkC_le hN3 (by positivity : 0 ≤ b * |β|)
      (by positivity : 0 ≤ b * |c_rect|)
      (fun e₀ ↦ sum_gradedPatchPairOsc_le K_s hA hρ0 hρ1 e₀) e
    unfold gradedKPDobrushinAlpha
    linarith
  have hinter_w := (dressedSiteWeighted_weight_and_interdep hrN (fun _ ↦ (1 : ℝ))
    (fun _ ↦ by norm_num) hs hb β c_rect hA hρ0 hρ1 w hw_cont hw_bd).2
  have hWeq : (fun U : Link4D (boxFull4D L) → G ↦
      Real.exp (∑ x : Site4D (boxFull4D L),
        (1 : ℝ) * dressedSiteTerm s β c_rect (gradedKPPatchPotential K_s w) x U)) =
      dressedBoltzmann4D (N := boxFull4D L) s β c_rect
        (localPatchAction4D (gradedKPPatchPotential K_s w)) := by
    funext U
    simp only [one_mul, sum_dressedSiteTerm_eq]
    unfold dressedBoltzmann4D symanzikPolymerTilt
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add]
    congr 1; ring
  rw [hWeq] at hinter_w
  exact ⟨hC_nn, hinter_w, hrow, rangeOne_gradedLinkC_torusCircleLev hK2 hL _ _ _ _⟩

/-- **GKPD2b (`gradedKP_dressedCutMid_heatBath_poincare_unconditional` — Direct Resolution of
    `Reading Log §62.60(6)` on `dressedCutMidBoltzmann4D`):**
    Proves an **UNCONDITIONAL** heat-bath Poincaré inequality `γ₀ * gibbsVar ≤ heatBathDirichlet`
    on `dressedCutMidBoltzmann4D` for ALL `τ, u ∈ [0, 1]`, ALL `K_*` (including `K_* = O(ln M₀)`!),
    ALL `N` (`3 ≤ N μ`, `K_* < N μ`), and ALL bounded observables `h` whenever
    `gradedKPDobrushinAlpha b β c_rect A ρ ≤ 1 - γ₀` (`0 ≤ γ₀ ≤ 1`). -/
theorem gradedKP_dressedCutMid_heatBath_poincare_unconditional
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {K_s : ℕ}
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (hrN : ∀ μ : Fin 4, K_s < N μ)
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {A ρ γ₀ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (halpha : gradedKPDobrushinAlpha b β c_rect A ρ ≤ 1 - γ₀)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    {τ u : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {h : (Link4D N → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ₀ * gibbsVar (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect (gradedKPPatchPotential K_s w) τ u) h ≤
      heatBathDirichlet (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect (gradedKPPatchPotential K_s w) τ u) h := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  let c : Site4D N → ℝ := fun x ↦
    if isDressedCutSite4D L K_s x then τ else if isDressedMidSite4D L K_s x then u else 1
  have hc : ∀ x : Site4D N, |c x| ≤ 1 := by
    intro x
    dsimp only [c]
    split_ifs
    · rw [abs_of_nonneg hτ.1]; exact hτ.2
    · rw [abs_of_nonneg hu.1]; exact hu.2
    · norm_num
  have ⟨⟨mW, MW, hW⟩, hinter⟩ :=
    dressedSiteWeighted_weight_and_interdep hrN c hc hs hb β c_rect hA hρ0 hρ1 w hw_cont hw_bd
  have hC_nn : ∀ e e',
      0 ≤ dressedLinkC (N := N) (b * |β|) (b * |c_rect|) (gradedPatchPairOsc K_s A ρ) e e' :=
    fun e e' ↦ dressedLinkC_nonneg (by positivity) (by positivity)
      (gradedPatchPairOsc_nonneg K_s hA hρ0) e e'
  have hrow : ∀ e : Link4D N,
      ∑ e' : Link4D N,
        dressedLinkC (N := N) (b * |β|) (b * |c_rect|) (gradedPatchPairOsc K_s A ρ) e e' ≤
        1 - γ₀ := by
    intro e
    have h1 := rowsum_dressedLinkC_le hN3 (by positivity : 0 ≤ b * |β|)
      (by positivity : 0 ≤ b * |c_rect|)
      (fun e₀ ↦ sum_gradedPatchPairOsc_le K_s hA hρ0 hρ1 e₀) e
    unfold gradedKPDobrushinAlpha at halpha
    linarith
  have hpoinc := heatBathDirichlet_ge_of_interdep (probHaar G) hW
    (dressedLinkC (N := N) (b * |β|) (b * |c_rect|) (gradedPatchPairOsc K_s A ρ))
    hC_nn hinter (by linarith : 0 ≤ 1 - γ₀) (by linarith : 1 - γ₀ ≤ 1) hrow hh
  have h1m : 1 - (1 - γ₀) = γ₀ := by ring
  rw [h1m] at hpoinc
  exact hpoinc

private lemma cube_le_six_mul_two_pow (m : ℕ) : m ^ 3 ≤ 6 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 10
    · interval_cases k <;> norm_num
    · have hk10 : 10 ≤ k := by omega
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
        nlinarith
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
        _ ≤ 2 * (6 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 6 * 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma gkpd_cutoff_pow_bound (M₀ : ℕ) {A ρ ε : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {K : ℕ} (hK : max 2 (Nat.ceil
      (Real.log (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) / (-Real.log ρ))) ≤ K) :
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
  have hexp_le : (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ)) + 1) * ρ ^ K ≤ 1 := by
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
    rw [pow_succ]; have hnn : 0 ≤ ρ ^ K := pow_nonneg hρ0.le K; nlinarith
  have hterm_le : (16 * (M₀ : ℝ) ^ 4 * A / (ε * (1 - ρ))) * ρ ^ K ≤ 1 := by
    have hnn : 0 ≤ ρ ^ K := pow_nonneg hρ0.le K
    rw [add_mul, one_mul] at hexp_le; linarith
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
      have h := (div_le_iff₀ hden).mp hdiv1; linarith
    have hdiv2 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) ≤ ε := (div_le_iff₀ h1m).mpr hmul1
    have heq2 : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) =
        16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) := by ring
    linarith
  exact hstep1.trans hstep2

/-- **GKPD2c (`gradedKP_dressedSwapDefect_cold_at_logCutoff` — Zero-`hpoinc_win` Cold Base at
    `K_* = O(ln M₀)`):**
    For ANY `(b, β, c_rect, A, ρ)` in the Graded Kotecký–Preiss Dobrushin Cold Base
    (`gradedKPDobrushinAlpha b β c_rect A ρ ≤ 1 / 2`, `0 < ρ < 1`), constructively produces
    `M₀ = 2 ^ m ≥ 1` such that at the `O(ln M₀)` tail cutoff `K_*`:
    1. `2 ≤ K_*` and `6 * K_* ≤ M₀`;
    2. `16 * M₀^4 * (A * ρ^(K_* + 1) / (1 - ρ)) ≤ 1 / 10240`;
    3. For EVERY graded hierarchy `|w_k| ≤ A * ρ ^ k`, `|dressedSwapDefect4D ...
       (gradedKPPatchPotential K_* w)| ≤ 1 / 160` UNCONDITIONALLY via `DDB5a` (`0` `hpoinc_win`). -/
theorem gradedKP_dressedSwapDefect_cold_at_logCutoff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β_hi C_rect A ρ : ℝ} (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect)
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (halpha : gradedKPDobrushinAlpha b β_hi C_rect A ρ ≤ 1 / 2) :
    ∃ (M₀ : ℕ) (_ : NeZero M₀),
      let K_s : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1) / (-Real.log ρ)))
      2 ≤ K_s ∧
      6 * K_s ≤ M₀ ∧
      16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) ≤ 1 / 10240 ∧
      (∀ (β c_rect : ℝ), |β| ≤ β_hi → |c_rect| ≤ C_rect →
        ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          (∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) →
          (∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) →
          |dressedSwapDefect4D G s β c_rect M₀
            (localPatchAction4D (N := boxHalf4D M₀) (gradedKPPatchPotential K_s w))
            (localPatchAction4D (N := boxFull4D M₀) (gradedKPPatchPotential K_s w))| ≤
            1 / 160) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  let C_A : ℝ := 16 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1
  have hCA_ge1 : 1 ≤ C_A := by
    dsimp only [C_A]
    have hnn : 0 ≤ 16 * A / ((1 / 10240 : ℝ) * (1 - ρ)) := by positivity
    linarith
  have hlogCA_nn : 0 ≤ Real.log C_A := Real.log_nonneg hCA_ge1
  let B₁ : ℕ := Nat.ceil ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ)) + 2
  have hB1_ge2 : 2 ≤ B₁ := by omega
  let D_max : ℝ := 48 * b * β_hi + 144 * b * C_rect + 3072 * A * ρ / (1 - ρ) ^ 5 + 1
  have hDmax_pos : 1 ≤ D_max := by
    dsimp only [D_max]
    have hnn : 0 ≤ 48 * b * β_hi + 144 * b * C_rect + 3072 * A * ρ / (1 - ρ) ^ 5 := by positivity
    linarith
  let B₂ : ℕ := Nat.ceil (160 * 8192 * D_max) + 4
  obtain ⟨m, hm_def⟩ : ∃ n : ℕ, n = max 10 (6 * (2 * B₁ * (9 + B₂) + 6 * B₁ + 1)) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 10) (hm_def ▸ le_max_left _ _)
  have hm_pow : (2 * B₁ * (9 + B₂) + 6 * B₁ + 1) * m ^ 2 ≤ 2 ^ m := by
    have hcube := cube_le_six_mul_two_pow m
    have hge : 6 * (2 * B₁ * (9 + B₂) + 6 * B₁ + 1) ≤ m := hm_def ▸ le_max_right _ _
    have hmul : 6 * ((2 * B₁ * (9 + B₂) + 6 * B₁ + 1) * m ^ 2) ≤ 6 * 2 ^ m := by
      calc 6 * ((2 * B₁ * (9 + B₂) + 6 * B₁ + 1) * m ^ 2)
          = (6 * (2 * B₁ * (9 + B₂) + 6 * B₁ + 1)) * m ^ 2 := by ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hge
        _ = m ^ 3 := by ring
        _ ≤ 6 * 2 ^ m := hcube
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  obtain ⟨M₀, hM₀_def⟩ : ∃ n : ℕ, n = 2 ^ m := ⟨2 ^ m, rfl⟩
  have hM₀_pos : 0 < M₀ := hM₀_def ▸ pow_pos two_pos m
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  refine ⟨M₀, inferInstance, ?_⟩
  intro K_s
  have hK2 : 2 ≤ K_s := le_max_left _ _
  have hK_ub : K_s ≤ m * B₁ := by
    have hlog_bd : Real.log (16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1) ≤
        (m : ℝ) * (Real.log C_A + 4 * Real.log 2) := by
      have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_pos
        exact one_le_pow₀ h1
      have hMcast : ((2 : ℝ) ^ m) ^ 4 = (M₀ : ℝ) ^ 4 := by
        rw [hM₀_def, Nat.cast_pow, Nat.cast_ofNat]
      have harg_le : 16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1 ≤
          C_A * ((2 : ℝ) ^ m) ^ 4 := by
        have heq : 16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) =
            (16 * A / ((1 / 10240 : ℝ) * (1 - ρ))) * ((2 : ℝ) ^ m) ^ 4 := by
          rw [← hMcast]; ring
        rw [heq]; dsimp only [C_A]; rw [add_mul, one_mul]; linarith
      have harg_pos : 0 < 16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1 := by positivity
      have h1 := Real.log_le_log harg_pos harg_le
      have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 4 := by positivity
      rw [Real.log_mul (by linarith) hpow_pos.ne', Real.log_pow, Real.log_pow] at h1
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hCA_mul : Real.log C_A ≤ (m : ℝ) * Real.log C_A := by
        have := mul_le_mul_of_nonneg_right hm_real hlogCA_nn
        rwa [one_mul] at this
      linarith
    have hdiv_bd : Real.log (16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1) /
        (-Real.log ρ) ≤ ((m * B₁ : ℕ) : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hlog_bd hneglog.le
      have h2 : (Real.log C_A + 4 * Real.log 2) / (-Real.log ρ) ≤ (B₁ : ℝ) := by
        have hceil := Nat.le_ceil ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ))
        dsimp only [B₁]; push_cast; linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have heq : (m : ℝ) * (Real.log C_A + 4 * Real.log 2) / (-Real.log ρ) =
          (m : ℝ) * ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ)) := by ring
      rw [heq] at h1
      push_cast
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hm_nn)
    have hceil_le : Nat.ceil (Real.log
        (16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1) / (-Real.log ρ)) ≤ m * B₁ :=
      Nat.ceil_le.mpr hdiv_bd
    have h2_le : 2 ≤ m * B₁ := by
      have hmul := Nat.mul_le_mul hm1 hB1_ge2
      omega
    exact max_le h2_le hceil_le
  have h6K : 6 * K_s ≤ M₀ := by
    have h1 : 6 * K_s ≤ 6 * (m * B₁) := Nat.mul_le_mul_left 6 hK_ub
    have hm_sq : m ≤ m ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right m (by omega)
    have h2 : 6 * (m * B₁) ≤ (2 * B₁ * (9 + B₂) + 6 * B₁ + 1) * m ^ 2 := by
      calc 6 * (m * B₁) = (6 * B₁) * m := by ring
        _ ≤ (6 * B₁) * m ^ 2 := Nat.mul_le_mul_left _ hm_sq
        _ ≤ (2 * B₁ * (9 + B₂) + 6 * B₁ + 1) * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
    exact h1.trans (h2.trans (hm_pow.trans_eq hM₀_def.symm))
  have htail : 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) ≤ 1 / 10240 :=
    gkpd_cutoff_pow_bound M₀ hA hρ0 hρ1 (by norm_num) le_rfl
  refine ⟨hK2, h6K, htail, ?_⟩
  intro β c_rect hβ_le hcr_le w hw_cont hw_bd
  have hΦ_cont : Continuous (gradedKPPatchPotential K_s w) :=
    continuous_gradedKPPatchPotential K_s w hw_cont
  obtain ⟨d_Φ, hd_nn, hosc, hd_sum, hΦ_sup⟩ :=
    gradedKPPatchPotential_oscBound K_s hA hρ0.le hρ1 w hw_bd
  have hrow_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ C_t : Link4D (boxFull4D M₀) → Link4D (boxFull4D M₀) → ℝ,
        (∀ e e', 0 ≤ C_t e e') ∧
        Measure.Interdep (probHaar G)
          (dressedBoltzmann4D (N := boxFull4D M₀) s (t * β) (t * c_rect)
            (localPatchAction4D (fun p ↦ t * gradedKPPatchPotential K_s w p))) C_t ∧
        (∀ e, ∑ e', C_t e e' ≤ 1 / 2) ∧
        RangeOne C_t (torusCircleLev M₀ K_s) := by
    intro t ht
    let wt : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ := fun k P ↦ t * w k P
    have hwt_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (wt k) := fun k hk ↦
      continuous_const.mul (hw_cont k hk)
    have hwt_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |wt k P| ≤ (t * A) * ρ ^ k := by
      intro k hk P
      dsimp only [wt]
      rw [abs_mul, abs_of_nonneg ht.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw_bd k hk P) ht.1
    have hPhi_eq : (fun p ↦ t * gradedKPPatchPotential K_s w p) =
        gradedKPPatchPotential K_s wt := by
      funext p
      unfold gradedKPPatchPotential
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
      simp only [hkle, ↓reduceDIte, wt]
    have ⟨hCnn, hinter, hrow, hr1⟩ := gradedKP_dressedBoltzmann_interdep_and_rangeOne
      (G := G) (L := M₀) (K_s := K_s) hK2 h6K hs hb (t * β) (t * c_rect)
      (mul_nonneg ht.1 hA) hρ0.le hρ1 wt hwt_cont hwt_bd
    have halpha_t : gradedKPDobrushinAlpha b (t * β) (t * c_rect) (t * A) ρ ≤ 1 / 2 := by
      unfold gradedKPDobrushinAlpha at halpha ⊢
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
      have h1 : 18 * b * (t * |β|) ≤ 18 * b * β_hi := by
        have : t * |β| ≤ 1 * β_hi := mul_le_mul ht.2 hβ_le (abs_nonneg _) zero_le_one
        nlinarith
      have h2 : 90 * b * (t * |c_rect|) ≤ 90 * b * C_rect := by
        have : t * |c_rect| ≤ 1 * C_rect := mul_le_mul ht.2 hcr_le (abs_nonneg _) zero_le_one
        nlinarith
      have h3 : 82575360 * (t * A) * ρ / (1 - ρ) ^ 9 ≤ 82575360 * A * ρ / (1 - ρ) ^ 9 := by
        have hnn : 0 ≤ 82575360 * A * ρ / (1 - ρ) ^ 9 := by positivity
        have heq : 82575360 * (t * A) * ρ / (1 - ρ) ^ 9 =
            t * (82575360 * A * ρ / (1 - ρ) ^ 9) := by ring
        rw [heq]; nlinarith [ht.2]
      have habs_hi : |β_hi| = β_hi := abs_of_nonneg hβ_hi
      have habs_cr : |C_rect| = C_rect := abs_of_nonneg hCr
      rw [habs_hi, habs_cr] at halpha
      linarith
    rw [← hPhi_eq] at hinter
    exact ⟨_, hCnn, hinter, fun e ↦ (hrow e).trans halpha_t, hr1⟩
  have hddb := abs_dressedSwapDefect4D_local_le_of_alpha_half (L := M₀) (r₀ := K_s)
    hK2 h6K hs hb β c_rect hΦ_cont hΦ_sup hd_nn hosc hrow_seg
  dsimp only at hddb
  have hDosc_le : 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx K_s, d_Φ i ≤ D_max := by
    have h1 : 48 * b * |β| ≤ 48 * b * β_hi :=
      mul_le_mul_of_nonneg_left hβ_le (by positivity)
    have h2 : 144 * b * |c_rect| ≤ 144 * b * C_rect :=
      mul_le_mul_of_nonneg_left hcr_le (by positivity)
    dsimp only [D_max]; linarith
  have hdiv_ge : 9 * m + B₂ ≤ M₀ / (2 * K_s) := by
    have hKpos : 0 < 2 * K_s := by omega
    rw [Nat.le_div_iff_mul_le hKpos]
    have h1 : (9 * m + B₂) * (2 * K_s) ≤ (9 * m + B₂ * m) * (2 * (m * B₁)) := by
      have hB2m : B₂ ≤ B₂ * m := Nat.le_mul_of_pos_right B₂ (by omega)
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 hK_ub)
    have h2 : (9 * m + B₂ * m) * (2 * (m * B₁)) = (2 * B₁ * (9 + B₂)) * m ^ 2 := by ring
    have h3 : (2 * B₁ * (9 + B₂)) * m ^ 2 ≤ (2 * B₁ * (9 + B₂) + 6 * B₁ + 1) * m ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    exact h1.trans (h2.le.trans (h3.trans (hm_pow.trans_eq hM₀_def.symm)))
  have hexp_ge : 8 * m + (B₂ - 2) ≤ M₀ / (2 * K_s) - 2 := by omega
  have hhalf_le : (1 / 2 : ℝ) ^ (M₀ / (2 * K_s) - 2) ≤ (1 / 2 : ℝ) ^ (8 * m + (B₂ - 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
  have hpow_cancel : (M₀ : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (8 * m + (B₂ - 2)) = (1 / 2 : ℝ) ^ (B₂ - 2) := by
    rw [hM₀_def, pow_add, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 8]
    have hcancel : ((2 : ℝ) ^ (8 * m)) * (1 / 2 : ℝ) ^ (8 * m) = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, hcancel, one_mul]
  have hB2_pow : (1 / 2 : ℝ) ^ (B₂ - 2) ≤ 1 / (160 * 2048 * D_max) := by
    have hB2_ge : (160 * 8192 * D_max) ≤ ((B₂ - 2 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (160 * 8192 * D_max)
      have hsub : B₂ - 2 = Nat.ceil (160 * 8192 * D_max) + 2 := by dsimp only [B₂]; omega
      rw [hsub]; push_cast; linarith
    have h2pow : ((B₂ - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B₂ - 2) := by
      have hnat : ∀ n : ℕ, n ≤ 2 ^ n := fun n ↦ Nat.lt_two_pow_self.le
      exact_mod_cast hnat (B₂ - 2)
    have hpos_den : 0 < 160 * 2048 * D_max := by positivity
    have hrew : (1 / 2 : ℝ) ^ (B₂ - 2) = 1 / (2 : ℝ) ^ (B₂ - 2) := by
      rw [one_div, inv_pow, one_div]
    rw [hrew]
    refine div_le_div_of_nonneg_left zero_le_one hpos_den ?_
    linarith
  have hDosc_nn : 0 ≤ 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx K_s, d_Φ i := by
    have hsum_nn : 0 ≤ ∑ i : PatchLinkIdx K_s, d_Φ i := Finset.sum_nonneg fun i _ ↦ hd_nn i
    have h48 : 0 ≤ 48 * b * |β| := mul_nonneg (mul_nonneg (by norm_num) hb0) (abs_nonneg β)
    have h144 : 0 ≤ 144 * b * |c_rect| :=
      mul_nonneg (mul_nonneg (by norm_num) hb0) (abs_nonneg c_rect)
    linarith
  calc |dressedSwapDefect4D G s β c_rect M₀
        (localPatchAction4D (N := boxHalf4D M₀) (gradedKPPatchPotential K_s w))
        (localPatchAction4D (N := boxFull4D M₀) (gradedKPPatchPotential K_s w))|
      ≤ 2048 * (M₀ : ℝ) ^ 8 * (48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx K_s, d_Φ i) *
          (1 / 2 : ℝ) ^ (M₀ / (2 * K_s) - 2) := hddb
    _ ≤ 2048 * (M₀ : ℝ) ^ 8 * D_max * (1 / 2 : ℝ) ^ (8 * m + (B₂ - 2)) := by
        have h1 : 2048 * (M₀ : ℝ) ^ 8 *
            (48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx K_s, d_Φ i) ≤
            2048 * (M₀ : ℝ) ^ 8 * D_max := mul_le_mul_of_nonneg_left hDosc_le (by positivity)
        exact mul_le_mul h1 hhalf_le (by positivity) (by positivity)
    _ = 2048 * D_max * ((M₀ : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (8 * m + (B₂ - 2))) := by ring
    _ = 2048 * D_max * (1 / 2 : ℝ) ^ (B₂ - 2) := by rw [hpow_cancel]
    _ ≤ 2048 * D_max * (1 / (160 * 2048 * D_max)) :=
        mul_le_mul_of_nonneg_left hB2_pow (by positivity)
    _ = 1 / 160 := by
        have hne : (2048 * D_max : ℝ) ≠ 0 := by positivity
        rw [mul_one_div, show 160 * 2048 * D_max = (2048 * D_max) * 160 by ring,
          div_mul_eq_div_div, div_self hne]

end GKPD2DobrushinAndPoincare

/-! ## Section 3 (`GKPD3`). Elimination of Whole-Ball `∀ Φ` `hpoinc_win` & Zero-Poincaré Bridge -/

section GKPD3ScopedAndZeroPoincare

/-- **GKPD3a (`RealizedExitColdAt` — `Reading Log §§62.41(2), 62.60(6)` Scoped Predicate):**
    DAG-pure single-realized-exit coldness predicate on ONE concrete `CoupledL1SchurTheory`
    witness `T` (`|dressedSwapDefect4D ... T.Φ_loc| ≤ 1 / 160`), completely retiring the false
    whole-ball `∀ Φ` quantifier (`hpoinc_win`). -/
def RealizedExitColdAt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (r₀ M₀ : ℕ) [NeZero M₀] (T : CoupledL1SchurTheory G r₀ M₀) : Prop :=
  |dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
    (localPatchAction4D (N := boxHalf4D M₀) T.Φ_loc)
    (localPatchAction4D (N := boxFull4D M₀) T.Φ_loc)| ≤ 1 / 160

/-- **GKPD3b (`realizedExit_unboundedCold_noWholeBallPoincare`):**
    Upgrades `UMST4c` by replacing the false whole-ball `∀ Φ ∈ Ball(B_Φ)` `hpoinc_win`
    hypothesis (`Reading Log §§62.41(2), 62.60(6)`) with `RealizedExitColdAt` on the single
    realized exit theory `T_exit` of each bare-Wilson RG trajectory, yielding both
    `UnboundedCold (swapDefect4D G F.wilsonPlaq)` and `UnboundedCold (cubicDefect G F.rep)`. -/
theorem realizedExit_unboundedCold_noWholeBallPoincare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect c₁ β_floor β_target B_start : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁ : 0 < c₁)
    (hwin_width : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_fl_nn : 0 ≤ β_floor)
    (htraj : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ (S_seq : ℕ → GradedBridgeReduction4D.SideTheory G) (β_seq a_seq : ℕ → ℝ),
        S_seq 0 = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare ∧
        β_seq 0 = β_bare ∧
        (∀ k : ℕ, β_target < β_seq k →
          0 < a_seq k ∧
          S_seq (k + 1) =
            GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq (a_seq k) (S_seq k) ∧
          (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
          β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2) ∧
        (∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
          WeakenedStepRecordAt G F r₀ B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k) (β_seq k)))
    (hrealized_cold : ∀ (T_exit : CoupledL1SchurTheory G r₀ M₀),
      T_exit.s_plaq = F.wilsonPlaq →
      ExitWindowAt β_floor β_target T_exit.β_eff →
      MandatoryCoverWrappingExitTube G r₀ (max |β_floor| |β_target|) C_rect B_Φ T_exit →
      RealizedExitColdAt G r₀ M₀ T_exit) :
    (∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ k_star : ℕ,
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 ∧
        cubicDefect G F.rep β_bare (8 * (2 ^ k_star * M₀)) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G F.rep) := by
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hcold_at : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ k_star : ℕ,
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 ∧
        cubicDefect G F.rep β_bare (8 * (2 ^ k_star * M₀)) ≤ 1 / 120 := by
    intro β_bare hβ_ge
    have hβ_fl : β_floor ≤ β_bare := (le_max_right _ _).trans hβ_ge
    have hβ_nn : 0 ≤ β_bare := hβ_fl_nn.trans hβ_fl
    obtain ⟨S_seq, β_seq, a_seq, hS0, hβ0, hstep, hrec_at⟩ := htraj β_bare hβ_ge
    obtain ⟨k_star, T_exit, _, hk_win, _, _, hT_sp, hT_β, hT_tube, hsw_eq⟩ :=
      weakenedInterface_firstCrossing_into_exitTube G F hr₀ hBΦ hCr hc₁ hwin_width
        hβ_nn hβ_fl M₀ S_seq β_seq a_seq hS0 hβ0 hstep hrec_at
    have hwin_T : ExitWindowAt β_floor β_target T_exit.β_eff := hT_β.symm ▸ hk_win
    have hclose := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube G F r₀
      (β_lo := 0) (β_hi := max (|β_floor|) (|β_target|)) le_rfl hCr hBΦ M₀).2.1 T_exit hT_tube
    have hreal := hrealized_cold T_exit hT_sp hwin_T hT_tube
    unfold RealizedExitColdAt at hreal
    have hsw_bar : swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 := by
      rw [hsw_eq]
      linarith [(abs_le.mp hclose).2, (abs_le.mp hreal).2]
    have hN_pos : 0 < 2 ^ k_star * M₀ := Nat.mul_pos (pow_pos two_pos k_star) hM₀_pos
    have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G F.rep hβ_nn hN_pos
      (hplaq ▸ hsw_bar)).1
    exact ⟨k_star, hsw_bar, hcub⟩
  have hunb_sw : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
    intro B
    let β_pick := max B (max B_start β_floor)
    obtain ⟨k_star, hsw_bar, _⟩ := hcold_at β_pick (le_max_right _ _)
    exact ⟨β_pick, le_max_left _ _, 2 ^ k_star * M₀,
      Nat.mul_pos (pow_pos two_pos k_star) hM₀_pos, hsw_bar⟩
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hunb_cub : UnboundedCold (cubicDefect G F.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G F.rep).mpr (hplaq ▸ hunb_sw)
  exact ⟨hcold_at, hunb_sw, hunb_cub⟩

private lemma card_site4D_boxHalf_gkpd (M₀ : ℕ) [NeZero M₀] :
    (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) = 8 * (M₀ : ℝ) ^ 4 := by
  have h0 : boxHalf4D M₀ 0 = M₀ := rfl
  have h1 : boxHalf4D M₀ 1 = 2 * M₀ := rfl
  have h2 : boxHalf4D M₀ 2 = 2 * M₀ := rfl
  have h3 : boxHalf4D M₀ 3 = 2 * M₀ := rfl
  rw [card_site4D, Fin.prod_univ_four, h0, h1, h2, h3]
  push_cast; ring

private lemma card_site4D_boxFull_gkpd (M₀ : ℕ) [NeZero M₀] :
    (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) = 16 * (M₀ : ℝ) ^ 4 := by
  have h0 : boxFull4D M₀ 0 = 2 * M₀ := rfl
  have h1 : boxFull4D M₀ 1 = 2 * M₀ := rfl
  have h2 : boxFull4D M₀ 2 = 2 * M₀ := rfl
  have h3 : boxFull4D M₀ 3 = 2 * M₀ := rfl
  rw [card_site4D, Fin.prod_univ_four, h0, h1, h2, h3]
  push_cast; ring

private lemma geom_Ioc_sum_le_gkpd {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K K_max : ℕ) :
    ∑ k ∈ Finset.Ioc K K_max, ρ ^ k ≤ ρ ^ (K + 1) / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.Ioc K n, ρ ^ k ≤ ρ ^ (K + 1) := by
    intro n
    by_cases hKn : n ≤ K
    · rw [Finset.Ioc_eq_empty_of_le hKn, Finset.sum_empty, mul_zero]
      exact pow_nonneg hρ0 _
    · have hexact : ∀ d : ℕ,
          (1 - ρ) * ∑ k ∈ Finset.Ioc K (K + d), ρ ^ k = ρ ^ (K + 1) - ρ ^ (K + d + 1) := by
        intro d
        induction d with
        | zero => simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self]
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

/-- **GKPD3c (`gradedKPDobrushin_unboundedCold_of_rgEntrance_noPoincare` — Zero-Poincaré,
    Zero-`4 × 10⁻³⁴`-Wall `UnboundedCold` Bridge):**
    For ANY compact connected simple Lie group `G`, ANY `FaithfulGaugeCarrier G d`, and ANY
    parameters `(β_hi, C_rect, A, ρ)` inside the Graded Kotecký–Preiss Dobrushin Cold Base
    (`gradedKPDobrushinAlpha d β_hi C_rect A ρ ≤ 1 / 2`, `0 < ρ < 1`), produces an explicit
    box side `M₀ = 2 ^ m ≥ 1` and logarithmic cutoff `K_* = O(ln M₀)` such that if every `B : ℝ`
    has some bare coupling `β_bare ≥ B` whose `blockAlong` pushforward admits a graded
    Kotecký–Preiss expansion (`|w_k| ≤ A * ρ ^ k`, `k > K_*` tail `≤ ∑_{k > K_*} A * ρ ^ k`)
    with `|β_eff| ≤ β_hi` and `|c_rect| ≤ C_rect`, then **BOTH**
    `UnboundedCold (swapDefect4D G F.wilsonPlaq)` AND `UnboundedCold (cubicDefect G F.rep)`
    hold with **ZERO `hpoinc_win` hypothesis at all**. -/
theorem gradedKPDobrushin_unboundedCold_of_rgEntrance_noPoincare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_hi C_rect A ρ : ℝ} (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect)
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (halpha : gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2) :
    ∃ (M₀ : ℕ) (_ : NeZero M₀),
      let K_s : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1) / (-Real.log ρ)))
      2 ≤ K_s ∧
      (∀ B : ℝ, ∃ (β_bare : ℝ) (sharpnesses : List ℝ) (β_eff c_rect z_half : ℝ) (K_max : ℕ)
        (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
        (tail_h : Site4D (boxHalf4D M₀) → (Link4D (boxHalf4D M₀) → G) → ℝ)
        (tail_f : Site4D (boxFull4D M₀) → (Link4D (boxFull4D M₀) → G) → ℝ),
        B ≤ β_bare ∧ 0 ≤ β_bare ∧ (∀ a ∈ sharpnesses, 0 < a) ∧ 0 < z_half ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        (∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) ∧
        (∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k)) ∧
        (∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) ∧
        (∀ x, Continuous (tail_h x)) ∧ (∀ x, Continuous (tail_f x)) ∧
        (∀ x U, |tail_h x U| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k) ∧
        (∀ x V, |tail_f x V| ≤ ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k) ∧
        (let S := GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
            (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare);
          (∀ (M : ℕ) [NeZero M], (∀ U, 0 < (S M).half U) ∧ (∀ V, 0 < (S M).full V)) ∧
          (∀ U, (S M₀).half U = z_half * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
            (fun U' ↦ localPatchAction4D (gradedKPPatchPotential K_s w) U' +
              ∑ x : Site4D (boxHalf4D M₀), tail_h x U') U) ∧
          (∀ V, (S M₀).full V = z_half ^ 2 * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
            (fun V' ↦ localPatchAction4D (gradedKPPatchPotential K_s w) V' +
              ∑ x : Site4D (boxFull4D M₀), tail_f x V') V))) →
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep) := by
  have hb : ∀ g : G, |F.wilsonPlaq g| ≤ (d : ℝ) := fun g ↦ abs_charPlaq_le_dim G F.rep g
  obtain ⟨M₀, hM₀_nz, _, _, htail_vol, hcold_dr⟩ :=
    gradedKP_dressedSwapDefect_cold_at_logCutoff F.continuous_wilsonPlaq hb
      hβ_hi hCr hA hρ0 hρ1 halpha
  refine ⟨M₀, hM₀_nz, ?_⟩
  intro K_s hEnt'
  obtain ⟨_, hEnt⟩ := hEnt'
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hunb_sw : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
    intro B
    obtain ⟨β_bare, sharpnesses, β_eff, c_rect, z_half, K_max, w, tail_h, tail_f,
      hB, hβ_nn, hsharp, hz_pos, hβe_le, hcr_le, hw_cont, hw_gi, hw_bd,
      hth_cont, htf_cont, hth_bd, htf_bd, hside_pos, hdens_h, hdens_f⟩ := hEnt B
    let S := GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)
    have htail_site : ∑ k ∈ Finset.Ioc K_s K_max, A * ρ ^ k ≤ A * ρ ^ (K_s + 1) / (1 - ρ) := by
      rw [← Finset.mul_sum]
      calc A * ∑ k ∈ Finset.Ioc K_s K_max, ρ ^ k
          ≤ A * (ρ ^ (K_s + 1) / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left (geom_Ioc_sum_le_gkpd hρ0.le hρ1 K_s K_max) hA
        _ = A * ρ ^ (K_s + 1) / (1 - ρ) := (mul_div_assoc _ _ _).symm
    have htail_nn : 0 ≤ A * ρ ^ (K_s + 1) / (1 - ρ) := by positivity
    have hRh_bd : ∀ U : Link4D (boxHalf4D M₀) → G,
        |∑ x : Site4D (boxHalf4D M₀), tail_h x U| ≤ 1 / 2560 := by
      intro U
      calc |∑ x : Site4D (boxHalf4D M₀), tail_h x U|
          ≤ ∑ x : Site4D (boxHalf4D M₀), |tail_h x U| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Site4D (boxHalf4D M₀), (A * ρ ^ (K_s + 1) / (1 - ρ)) :=
            Finset.sum_le_sum fun x _ ↦ (hth_bd x U).trans htail_site
        _ = 8 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site4D_boxHalf_gkpd M₀]
        _ ≤ 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg M₀) 4))
              htail_nn
        _ ≤ 1 / 10240 := htail_vol
        _ ≤ 1 / 2560 := by norm_num
    have hRf_bd : ∀ V : Link4D (boxFull4D M₀) → G,
        |∑ x : Site4D (boxFull4D M₀), tail_f x V| ≤ 1 / 1280 := by
      intro V
      calc |∑ x : Site4D (boxFull4D M₀), tail_f x V|
          ≤ ∑ x : Site4D (boxFull4D M₀), |tail_f x V| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Site4D (boxFull4D M₀), (A * ρ ^ (K_s + 1) / (1 - ρ)) :=
            Finset.sum_le_sum fun x _ ↦ (htf_bd x V).trans htail_site
        _ = 16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site4D_boxFull_gkpd M₀]
        _ ≤ 1 / 10240 := htail_vol
        _ ≤ 1 / 1280 := by norm_num
    have ⟨_, _, _, _, hΦ_sup⟩ := gradedKPPatchPotential_oscBound K_s hA hρ0.le hρ1 w hw_bd
    let T : CoupledL1SchurTheory G K_s M₀ := {
      sideTheory := S
      β_eff := β_eff
      c_rect := c_rect
      Φ_loc := gradedKPPatchPotential K_s w
      hΦ_cont := continuous_gradedKPPatchPotential K_s w hw_cont
      hΦ_gi := isPatchGaugeInvariant_gradedKPPatchPotential K_s w hw_gi
      s_plaq := F.wilsonPlaq
      hs_cont := F.continuous_wilsonPlaq
      β_bare := β_bare
      hβ_bare := hβ_nn
      sharpnesses := sharpnesses
      hsharp_pos := hsharp
      hpush := rfl
      hside_pos := hside_pos
      z_half := z_half
      hz_half_pos := hz_pos
      R_wrap_h := fun U ↦ ∑ x : Site4D (boxHalf4D M₀), tail_h x U
      R_wrap_f := fun V ↦ ∑ x : Site4D (boxFull4D M₀), tail_f x V
      E_lf_h := fun _ ↦ 0
      E_lf_f := fun _ ↦ 0
      hR_h_cont := continuous_finsetSum _ fun x _ ↦ hth_cont x
      hR_f_cont := continuous_finsetSum _ fun x _ ↦ htf_cont x
      hE_h_cont := continuous_const
      hE_f_cont := continuous_const
      hdensity_half := fun U ↦ by simp only [add_zero]; exact hdens_h U
      hdensity_full := fun V ↦ by simp only [add_zero]; exact hdens_f V }
    have hZh_nn : 0 ≤ dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hZf_nn : 0 ≤ dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have htube : MandatoryCoverWrappingExitTube G K_s β_hi C_rect (A * ρ / (1 - ρ)) T := {
      hβ_bd := hβe_le
      hrect_bd := hcr_le
      hΦ_bd := hΦ_sup
      hRw_h_bd := hRh_bd
      hRw_f_bd := hRf_bd
      hElf_h_l1 := by
        dsimp only [T]
        simp only [abs_zero, integral_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg hz_pos.le hZh_nn)
      hElf_f_l1 := by
        dsimp only [T]
        simp only [abs_zero, integral_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hZf_nn) }
    have hclose := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube G F K_s
      (β_lo := 0) (β_hi := β_hi) le_rfl hCr (by positivity : 0 ≤ A * ρ / (1 - ρ)) M₀).2.1 T htube
    have hdr_cold := hcold_dr β_eff c_rect hβe_le hcr_le w hw_cont hw_bd
    have hdef_S : GradedBridgeReduction4D.theoryDefect G S M₀ ≤ 1 / 80 := by
      dsimp only [T] at hclose
      linarith [(abs_le.mp hclose).2, (abs_le.mp hdr_cold).2]
    have hsw_eq : swapDefect4D G F.wilsonPlaq β_bare (2 ^ sharpnesses.length * M₀) =
        GradedBridgeReduction4D.theoryDefect G S M₀ := by
      have : NeZero (2 ^ sharpnesses.length * M₀) :=
        ⟨(Nat.mul_pos (pow_pos two_pos _) hM₀_pos).ne'⟩
      rw [← GradedBridgeReduction4D.theoryDefect_wilsonTheory G F.continuous_wilsonPlaq hβ_nn,
        ← GradedBridgeReduction4D.theoryDefect_blockAlong G F.continuous_wilsonPlaq sharpnesses]
    exact ⟨β_bare, hB, 2 ^ sharpnesses.length * M₀,
      Nat.mul_pos (pow_pos two_pos _) hM₀_pos, hsw_eq.le.trans hdef_S⟩
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  exact ⟨hunb_sw, (unboundedCold_cubicDefect_iff_swapDefect4D G F.rep).mpr (hplaq ▸ hunb_sw)⟩

end GKPD3ScopedAndZeroPoincare

/-! ## Section 4 (`GKPD4`). Sharp `§62.60(6)` Separation & `#P1 SU(3)` / `SU(2)` Concrete Anchors -/

section GKPD4SeparationAndAnchors

/-- **GKPD4a (`unstructured_vs_graded_dobrushin_separation_4D` — `Reading Log §62.60(6)`):**
    Quantitative separation showing:
    1. Unstructured radius-`K_*` potentials of uniform norm `B_Φ > 0` suffer Dobrushin row-sum
       blowup `((K_* + 1 : ℝ) ^ 8) * B_Φ → ∞` as `K_* → ∞` (`∀ M, ∃ K_*, M < (K_* + 1)^8 B_Φ`);
    2. Graded Kotecký–Preiss potentials (`|w_k| ≤ A * ρ ^ k`) satisfy the **`K_*`-independent**
       Dobrushin bound `8 * A * ∑_{k=1}^{K_*} (k + 1)^8 ρ^k ≤ 82575360 * A * ρ / (1 - ρ)^9`
       for EVERY `K_* : ℕ`. -/
theorem unstructured_vs_graded_dobrushin_separation_4D {B_Φ A ρ : ℝ}
    (hB : 0 < B_Φ) (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ M : ℝ, ∃ K_s : ℕ, M < ((K_s + 1 : ℕ) : ℝ) ^ 8 * B_Φ) ∧
    (∀ K_s : ℕ, 8 * A * ∑ k ∈ Finset.Icc 1 K_s, ((k + 1 : ℕ) : ℝ) ^ 8 * ρ ^ k ≤
      82575360 * A * ρ / (1 - ρ) ^ 9) := by
  constructor
  · intro M
    let K_s : ℕ := Nat.ceil (max 0 M / B_Φ) + 1
    refine ⟨K_s, ?_⟩
    have hK_ge : max 0 M / B_Φ < ((K_s + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (max 0 M / B_Φ)
      dsimp only [K_s]; push_cast; linarith
    have hK1 : (1 : ℝ) ≤ ((K_s + 1 : ℕ) : ℝ) := by dsimp only [K_s]; push_cast; linarith
    have hpow : ((K_s + 1 : ℕ) : ℝ) ≤ ((K_s + 1 : ℕ) : ℝ) ^ 8 :=
      le_self_pow₀ hK1 (by decide)
    have hmul : max 0 M < ((K_s + 1 : ℕ) : ℝ) ^ 8 * B_Φ := by
      have h1 := (div_lt_iff₀ hB).mp hK_ge
      have h2 : ((K_s + 1 : ℕ) : ℝ) * B_Φ ≤ ((K_s + 1 : ℕ) : ℝ) ^ 8 * B_Φ :=
        mul_le_mul_of_nonneg_right hpow hB.le
      linarith
    exact lt_of_le_of_lt (le_max_right 0 M) hmul
  · intro K_s
    have h8 := sum_succ_pow_mul_geom_le 8 K_s hρ0 hρ1
    have hfact8 : ((2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ)) = 10321920 := by
      norm_num [Nat.factorial]
    calc 8 * A * ∑ k ∈ Finset.Icc 1 K_s, ((k + 1 : ℕ) : ℝ) ^ 8 * ρ ^ k
        ≤ 8 * A * ((2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ) * ρ / (1 - ρ) ^ (8 + 1)) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = 82575360 * A * ρ / (1 - ρ) ^ 9 := by
          rw [show (2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ) * ρ =
              ((2 : ℝ) ^ 8 * (Nat.factorial 8 : ℝ)) * ρ by ring, hfact8]
          ring

/-- **GKPD4b (`gkpd_su3_su2_anchor_and_candor`):**
    Simultaneous zero-open-hypothesis anchor on `#P1 4D SU(3)` (`SUNGroup 3`) and `SU(2)`
    (`SUNGroup 2`), certifying `GKPD2c`'s unconditional cold swap defect `≤ 1 / 160` at
    `K_* = O(ln M₀)` inside `gradedKPDobrushinAlpha ≤ 1 / 2` (with `0` `hpoinc_win`) together
    with `¬ SimplyConnectedSpace (SONGroup 3)`. -/
theorem gkpd_su3_su2_anchor_and_candor :
    (∃ (M₃ : ℕ) (_ : NeZero M₃),
      let K₃ : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₃ : ℝ) ^ 4 * (1 / 10 ^ 12 : ℝ) / ((1 / 10240 : ℝ) * (1 - (1 / 2 : ℝ))) + 1) /
        (-Real.log (1 / 2 : ℝ))))
      2 ≤ K₃ ∧ 6 * K₃ ≤ M₃ ∧
      ∀ (β c_rect : ℝ), |β| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
        ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
          (∀ k ∈ Finset.Icc 1 K₃, Continuous (w k)) →
          (∀ k ∈ Finset.Icc 1 K₃, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
          |dressedSwapDefect4D (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β c_rect M₃
            (localPatchAction4D (N := boxHalf4D M₃) (gradedKPPatchPotential K₃ w))
            (localPatchAction4D (N := boxFull4D M₃) (gradedKPPatchPotential K₃ w))| ≤ 1 / 160) ∧
    (∃ (M₂ : ℕ) (_ : NeZero M₂),
      let K₂ : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₂ : ℝ) ^ 4 * (1 / 10 ^ 12 : ℝ) / ((1 / 10240 : ℝ) * (1 - (1 / 2 : ℝ))) + 1) /
        (-Real.log (1 / 2 : ℝ))))
      2 ≤ K₂ ∧ 6 * K₂ ≤ M₂ ∧
      ∀ (β c_rect : ℝ), |β| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
        ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ),
          (∀ k ∈ Finset.Icc 1 K₂, Continuous (w k)) →
          (∀ k ∈ Finset.Icc 1 K₂, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
          |dressedSwapDefect4D (SUNGroup 2)
            (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β c_rect M₂
            (localPatchAction4D (N := boxHalf4D M₂) (gradedKPPatchPotential K₂ w))
            (localPatchAction4D (N := boxFull4D M₂) (gradedKPPatchPotential K₂ w))| ≤ 1 / 160) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hsu3 : ∃ (M₃ : ℕ) (_ : NeZero M₃),
      let K₃ : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₃ : ℝ) ^ 4 * (1 / 10 ^ 12 : ℝ) / ((1 / 10240 : ℝ) * (1 - (1 / 2 : ℝ))) + 1) /
        (-Real.log (1 / 2 : ℝ))))
      2 ≤ K₃ ∧ 6 * K₃ ≤ M₃ ∧
      ∀ (β c_rect : ℝ), |β| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
        ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
          (∀ k ∈ Finset.Icc 1 K₃, Continuous (w k)) →
          (∀ k ∈ Finset.Icc 1 K₃, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
          |dressedSwapDefect4D (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β c_rect M₃
            (localPatchAction4D (N := boxHalf4D M₃) (gradedKPPatchPotential K₃ w))
            (localPatchAction4D (N := boxFull4D M₃) (gradedKPPatchPotential K₃ w))| ≤ 1 / 160 := by
    have hb3 : ∀ g : SUNGroup 3,
        |(sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq g| ≤ (3 : ℝ) := fun g ↦
      abs_charPlaq_le_dim (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep g
    have hα3 : gradedKPDobrushinAlpha (3 : ℝ) (1 / 200) (1 / 2000) (1 / 10 ^ 12) (1 / 2) ≤
        1 / 2 := by
      unfold gradedKPDobrushinAlpha; norm_num
    obtain ⟨M₃, hM₃, hK2, h6K, _, hcold⟩ :=
      gradedKP_dressedSwapDefect_cold_at_logCutoff
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).continuous_wilsonPlaq hb3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα3
    exact ⟨M₃, hM₃, hK2, h6K, hcold⟩
  have hsu2 : ∃ (M₂ : ℕ) (_ : NeZero M₂),
      let K₂ : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₂ : ℝ) ^ 4 * (1 / 10 ^ 12 : ℝ) / ((1 / 10240 : ℝ) * (1 - (1 / 2 : ℝ))) + 1) /
        (-Real.log (1 / 2 : ℝ))))
      2 ≤ K₂ ∧ 6 * K₂ ≤ M₂ ∧
      ∀ (β c_rect : ℝ), |β| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
        ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ),
          (∀ k ∈ Finset.Icc 1 K₂, Continuous (w k)) →
          (∀ k ∈ Finset.Icc 1 K₂, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
          |dressedSwapDefect4D (SUNGroup 2)
            (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β c_rect M₂
            (localPatchAction4D (N := boxHalf4D M₂) (gradedKPPatchPotential K₂ w))
            (localPatchAction4D (N := boxFull4D M₂) (gradedKPPatchPotential K₂ w))| ≤ 1 / 160 := by
    have hb2 : ∀ g : SUNGroup 2,
        |(sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq g| ≤ (2 : ℝ) := fun g ↦
      abs_charPlaq_le_dim (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep g
    have hα2 : gradedKPDobrushinAlpha (2 : ℝ) (1 / 200) (1 / 2000) (1 / 10 ^ 12) (1 / 2) ≤
        1 / 2 := by
      unfold gradedKPDobrushinAlpha; norm_num
    obtain ⟨M₂, hM₂, hK2, h6K, _, hcold⟩ :=
      gradedKP_dressedSwapDefect_cold_at_logCutoff
        (sunFaithfulGaugeCarrier 2 le_rfl).continuous_wilsonPlaq hb2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα2
    exact ⟨M₂, hM₂, hK2, h6K, hcold⟩
  exact ⟨hsu3, hsu2, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩

end GKPD4SeparationAndAnchors

end

end Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
