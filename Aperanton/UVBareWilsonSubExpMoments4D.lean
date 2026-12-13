/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
import Aperanton.RescaledScheduleGroundedBridge4D

/-!
# Unconditional Bare-Wilson Sub-Exponential Linear-`k!` Moments of Plaquette Deficits, Centered
Cube Cell Fields, and Contractible Axial-Gauge Links (`Aperanton.UVBareWilsonSubExpMoments4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 32,
rows `UBWM1`–`UBWM4` (staked strictly prior to placing this file in `LEAN/`, commit `e93852b1aa`).

`W = 0` on classical shifted exponential-MGF tail bounds, tangent-line convex power-sum Jensen
inequalities, and elementary `(1 + log β) / β` asymptotic calculus. Zero `sorry`, zero custom
`axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.

## What this file holds

* **`UBWM1` (`bareWilson_plaqDeficit_shifted_mgf_and_moments_le`):**
  Unconditionally on bare 4D Haar–Wilson (`ymExpect4D G L.carrier.wilsonPlaq β N`, every compact
  connected simple Lie group `(G, L)`, every even 4-torus `N μ = 2 * n μ`, every `1 ≤ β`, every
  plaquette `p : Plaquette4D N`), shifts `SL2a` (`simple_lie_exp_plaquette_deficit_le_evenBox L`)
  by `δ_cut(β) = (Real.log (max 1 C_rate) + 8 * simpleLieDim L * Real.log β) / β` to annihilate the
  `C_rate * β^(8 * simpleLieDim L)` prefactor down to the universal constant `2`:
  1. `ymExpect4D ... (fun U ↦ Real.exp (β * max 0 (D_p U - δ_cut β))) ≤ 2`;
  2. `ymExpect4D ... D_p ≤ (A_G * (1 + Real.log β) + 2) / β`;
  3. `ymExpect4D ... (fun U ↦ (D_p U) ^ k) ≤ 3 * (2 * A_G * (1 + Real.log β) / β) ^ k * k!`
     for every `k : ℕ` (linear `k!`, independent of `N`).
* **`UBWM2` (`bareWilson_finsetPlaqDeficit_sum_moment_le`):**
  Proves unconditionally for every finite plaquette set `S : Finset (Plaquette4D N)`, even 4-torus
  `N`, `1 ≤ β`, and `1 ≤ k` that
  `ymExpect4D ... (fun U ↦ (∑ p ∈ S, D_p U) ^ k) ≤
    3 * ((S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k * k!`.
* **`UBWM3` (`bareWilson_plaqCubeCell_and_centered_subexp_moments_le`,
  `bareWilson_boxAxialGauge_link_subexp_moments_le`):**
  Unconditionally discharges on bare 4D Wilson (`1 ≤ β`, `1 ≤ k`):
  1. Linear-`k!` moments of both `|1 - plaqCubeCellField|^k` and centered
     `|plaqCubeCellField - fieldMean|^k` (`≤ 6 * (2 * A_G * (1 + Real.log β) / (d * β))^k * k!`);
  2. Via `UCPC1` (`boxAxialGauge4D_plaqLadder_deficit_and_frob_le`), linear-`k!` moments of
     contractible `boxAxialGauge4D` link deficits and squared Frobenius distances on
     `[0, R]^4 ⊂ cube4 (2 * m_half)` (`R + 1 < 2 * m_half`).
* **`UBWM4` (`su2_large_beta_subexp_decay_vs_unrescaled_16m_foils`):**
  Two-sided controls proving that bare-Wilson `(A * (1 + Real.log β) / β)^k * k! → 0` as `β → +∞`
  for every `1 ≤ k`, whereas multiplying by `canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m`
  (`~ 16^m`) along `β_m = β₀ + c₁ * m` still diverges to `+∞` (`Law 51` candor).

## What this file does not prove

* As `UBWM4` shows, bare-Wilson `SL2a` moments scaled by `Z_m ~ 16^m` along `β_m ~ c₁ * m` diverge
  without multiscale UV tadpole subtraction; rescaled `hoffB`, `hrot`, `hv_floor`, `hUrsell4_lb`,
  `(UNB)`, and the four-dimensional continuum Yang–Mills mass gap are not proved here.
-/

set_option autoImplicit false

namespace Aperanton.UVBareWilsonSubExpMoments4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CarrierSmallBallRate4D Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

noncomputable section

/-!
## Section 0: Elementary Convex Power-Tangent & `ymExpect4D` Helpers
-/

section ElementaryPowerHelpers

/-- Elementary convex tangent inequality `A^k + k * A^(k - 1) * (x - A) ≤ x^k` for `0 ≤ x`,
    `0 ≤ A`, and `1 ≤ k` (`W = 0`). -/
private lemma pow_tangent_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) :
    ∀ {k : ℕ}, 1 ≤ k → A ^ k + (k : ℝ) * A ^ (k - 1) * (x - A) ≤ x ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hm_sub, pow_succ, pow_succ]
    have hdiff : (m : ℝ) * A ^ (m - 1) * (x - A) ≤ x ^ m - A ^ m := by linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff hx
    have hpow_m : A ^ (m - 1) * A = A ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hsq : 0 ≤ (m : ℝ) * A ^ (m - 1) * (x - A) ^ 2 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hA_nn : 0 ≤ A ^ (m - 1) := pow_nonneg hA _
      positivity
    have halg : (m : ℝ) * A ^ (m - 1) * (x - A) * x - (m : ℝ) * A ^ m * (x - A) =
        (m : ℝ) * A ^ (m - 1) * (x - A) ^ 2 := by
      rw [← hpow_m]; ring
    push_cast
    linarith

/-- Finite-sum power Jensen inequality `(∑ i ∈ S, f i)^k ≤ |S|^(k - 1) * ∑ i ∈ S, (f i)^k` for
    non-negative terms and `1 ≤ k` (`W = 0`). -/
private lemma finset_sum_pow_le_card_mul_sum_pow {ι : Type*} (S : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ S, f i) ^ k ≤ ((S.card : ℝ)) ^ (k - 1) * ∑ i ∈ S, (f i) ^ k := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [Nat.pos_iff_ne_zero.mp hk]
  · have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    set A : ℝ := (∑ i ∈ S, f i) / (S.card : ℝ)
    have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg hf) hc_pos.le
    have hsum_tan :
        (∑ i ∈ S, (A ^ k + (k : ℝ) * A ^ (k - 1) * (f i - A))) ≤ ∑ i ∈ S, (f i) ^ k :=
      Finset.sum_le_sum fun i hi ↦ pow_tangent_le (hf i hi) hA_nn hk
    have hlin_zero : (∑ i ∈ S, (f i - A)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp [A]
      rw [mul_div_cancel₀ _ hc_pos.ne', sub_self]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hlin_zero,
      mul_zero, add_zero] at hsum_tan
    have hmul := mul_le_mul_of_nonneg_left hsum_tan (pow_nonneg hc_pos.le (k - 1))
    have hlhs_eq : (S.card : ℝ) ^ (k - 1) * ((S.card : ℝ) * A ^ k) = (∑ i ∈ S, f i) ^ k := by
      have hpow_c : (S.card : ℝ) ^ (k - 1) * (S.card : ℝ) = (S.card : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      calc (S.card : ℝ) ^ (k - 1) * ((S.card : ℝ) * A ^ k)
          = ((S.card : ℝ) ^ (k - 1) * (S.card : ℝ)) * A ^ k := by ring
        _ = (S.card : ℝ) ^ k * A ^ k := by rw [hpow_c]
        _ = ((S.card : ℝ) * A) ^ k := (mul_pow _ _ k).symm
        _ = (∑ i ∈ S, f i) ^ k := by
            dsimp [A]; rw [mul_div_cancel₀ _ hc_pos.ne']
    rwa [hlhs_eq] at hmul

/-- Monotonicity of `ymExpect4D` for continuous observables (`W = 0`). -/
private lemma ymExpect4D_mono_cont
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F₁ F₂ : (Link4D N → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hle : ∀ U, F₁ U ≤ F₂ U) :
    ymExpect4D G s β N F₁ ≤ ymExpect4D G s β N F₂ := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs β
  unfold ymExpect4D
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  exact integral_mono
    ((hB_cont.mul hF₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hB_cont.mul hF₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun U ↦ mul_le_mul_of_nonneg_left (hle U) (Real.exp_pos _).le

/-- Constant expectation `ymExpect4D G s β N (fun _ ↦ c) = c` (`W = 0`). -/
private lemma ymExpect4D_const_ubwm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β c : ℝ) :
    ymExpect4D G s β N (fun _ ↦ c) = c := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  unfold ymExpect4D
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ c hZ_pos.ne'

/-- Continuous-observable power Jensen inequality `(ymExpect4D ... F)^k ≤ ymExpect4D ... (F^k)` for
    `0 ≤ F` and `1 ≤ k` (`W = 0`). -/
private lemma ymExpect4D_pow_jensen
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (hF_nn : ∀ U, 0 ≤ F U)
    {k : ℕ} (hk : 1 ≤ k) :
    (ymExpect4D G s β N F) ^ k ≤ ymExpect4D G s β N (fun U ↦ (F U) ^ k) := by
  set A : ℝ := ymExpect4D G s β N F
  have hA_nn : 0 ≤ A := by
    have h0 := ymExpect4D_mono_cont hs β continuous_const hF hF_nn
    rwa [ymExpect4D_const_ubwm hs β 0] at h0
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs β
  have htan := ymExpect4D_mono_cont hs β
    (continuous_const.add (continuous_const.mul (hF.sub continuous_const)))
    (hF.pow k) (fun U ↦ pow_tangent_le (hF_nn U) hA_nn hk)
  have hlhs_eq :
      ymExpect4D G s β N (fun U ↦ A ^ k + (k : ℝ) * A ^ (k - 1) * (F U - A)) = A ^ k := by
    unfold ymExpect4D
    have hpt : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U *
          (A ^ k + (k : ℝ) * A ^ (k - 1) * (F U - A))) =
        fun U ↦ wilsonBoltzmann4D s β U * A ^ k +
          ((k : ℝ) * A ^ (k - 1)) * (wilsonBoltzmann4D s β U * F U -
            wilsonBoltzmann4D s β U * A) := funext fun _ ↦ by ring
    have hI1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * A ^ k)
        (linkHaar4D G N) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U)
        (linkHaar4D G N) :=
      (hB_cont.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI3 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * A)
        (linkHaar4D G N) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIsub : Integrable
        (fun U : Link4D N → G ↦ ((k : ℝ) * A ^ (k - 1)) *
          (wilsonBoltzmann4D s β U * F U - wilsonBoltzmann4D s β U * A)) (linkHaar4D G N) :=
      (hI2.sub hI3).const_mul _
    rw [hpt, integral_add hI1 hIsub, integral_const_mul,
      integral_sub hI2 hI3, integral_mul_const, integral_mul_const]
    have hF_eq : (∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) =
        wilsonPartition4D G s β N * A := by
      dsimp [A, ymExpect4D]
      exact (mul_div_cancel₀ _ hZ_pos.ne').symm
    change (wilsonPartition4D G s β N * A ^ k +
      (k : ℝ) * A ^ (k - 1) *
        ((∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) -
          wilsonPartition4D G s β N * A)) / wilsonPartition4D G s β N = A ^ k
    rw [hF_eq, sub_self, mul_zero, add_zero]
    exact mul_div_cancel_left₀ (A ^ k) hZ_pos.ne'
  exact hlhs_eq.symm.trans_le htan

private lemma plaqDeficit_nonneg_ubwm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (p : Plaquette4D N) (U : Link4D N → G) :
    0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) := by
  have hle : L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) ≤ (L.repDim : ℝ) := by
    change charPlaq G L.carrier.rep (plaquetteHolonomy4D U p) ≤ (L.repDim : ℝ)
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G L.carrier.rep _)
  linarith

end ElementaryPowerHelpers


/-!
## Section 1 (`UBWM1`): Shifted Bare-Wilson Exponential MGF (`≤ 2`) & Linear-`k!` Plaquette Moments
-/

section SinglePlaquetteMoments

/-- **UBWM1 (`bareWilson_plaqDeficit_shifted_mgf_and_moments_le`):**
    Unconditionally on bare 4D Haar–Wilson for every compact connected simple Lie group
    `(G, L : IsCompactConnectedSimpleLieGroup G)`, there exists `A_G ≥ 1` (independent of `N`,
    `n`, `β`, `p`, `k`) such that for every even 4-torus `N` (`∀ μ, N μ = 2 * n μ`), every
    `1 ≤ β`, and every plaquette `p : Plaquette4D N` with
    `D_p U := (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)`:
    1. **Shifted MGF (`≤ 2`):**
       `ymExpect4D G L.carrier.wilsonPlaq β N
         (fun U ↦ Real.exp (β * max 0 (D_p U - A_G * (1 + Real.log β) / β))) ≤ 2`;
    2. **Equipartition mean (`k = 1`):**
       `ymExpect4D G L.carrier.wilsonPlaq β N D_p ≤ (A_G * (1 + Real.log β) + 2) / β`;
    3. **Linear-`k!` sub-exponential `L^k` moments (`∀ k : ℕ`):**
       `ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (D_p U) ^ k) ≤
         3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)`. -/
theorem bareWilson_plaqDeficit_shifted_mgf_and_moments_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ p : Plaquette4D N,
        let D_p : (Link4D N → G) → ℝ := fun U ↦
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)
        ymExpect4D G L.carrier.wilsonPlaq β N
            (fun U ↦ Real.exp (β * max 0 (D_p U - A_G * (1 + Real.log β) / β))) ≤ 2 ∧
        ymExpect4D G L.carrier.wilsonPlaq β N D_p ≤ (A_G * (1 + Real.log β) + 2) / β ∧
        ∀ k : ℕ,
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (D_p U) ^ k) ≤
            3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ) := by
  obtain ⟨C_rate, hC_pos, hexp_sl2⟩ := simple_lie_exp_plaquette_deficit_le_evenBox L
  set A_G : ℝ := max 1 (Real.log (max 1 C_rate) + 8 * (simpleLieDim L : ℝ))
  have hAG_ge1 : 1 ≤ A_G := le_max_left 1 _
  have hAG_pos : 0 < A_G := lt_of_lt_of_le zero_lt_one hAG_ge1
  refine ⟨A_G, hAG_ge1, fun {N} _ n hN {β} hβ p ↦ ?_⟩
  intro D_p
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hD_cont : Continuous D_p :=
    continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p))
  have hD_nn : ∀ U, 0 ≤ D_p U := fun U ↦ plaqDeficit_nonneg_ubwm L p U
  set δ_c : ℝ := A_G * (1 + Real.log β) / β
  have hδc_nn : 0 ≤ δ_c := by dsimp [δ_c]; positivity
  set Q_p : (Link4D N → G) → ℝ := fun U ↦ max 0 (D_p U - δ_c)
  have hQ_cont : Continuous Q_p := continuous_const.max (hD_cont.sub continuous_const)
  have hQ_nn : ∀ U, 0 ≤ Q_p U := fun _ ↦ le_max_left 0 _
  -- Step 1: `exp(β * δ_c) ≥ C_rate * β^(8 * simpleLieDim L)`, so shifted MGF `≤ 2`:
  have hshift_ge : Real.log (max 1 C_rate) + 8 * (simpleLieDim L : ℝ) * Real.log β ≤ β * δ_c := by
    have hmul : β * δ_c = A_G * (1 + Real.log β) := by
      dsimp [δ_c]; exact mul_div_cancel₀ _ hβ_pos.ne'
    rw [hmul]
    have hlogC_nn : 0 ≤ Real.log (max 1 C_rate) := Real.log_nonneg (le_max_left 1 C_rate)
    have hdim_nn : (0 : ℝ) ≤ 8 * (simpleLieDim L : ℝ) := by positivity
    have h1 : Real.log (max 1 C_rate) ≤ A_G :=
      (le_add_of_nonneg_right hdim_nn).trans (le_max_right 1 _)
    have h2 : 8 * (simpleLieDim L : ℝ) ≤ A_G :=
      (le_add_of_nonneg_left hlogC_nn).trans (le_max_right 1 _)
    nlinarith
  have hexp_cancel : Real.exp (-(β * δ_c)) * (C_rate * β ^ (8 * simpleLieDim L)) ≤ 1 := by
    have hC_le : C_rate ≤ Real.exp (Real.log (max 1 C_rate)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_rate))]
      exact le_max_right 1 C_rate
    have hβ_pow : β ^ (8 * simpleLieDim L) =
        Real.exp (8 * (simpleLieDim L : ℝ) * Real.log β) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos]
      congr 1; push_cast; ring
    have hprod_le : C_rate * β ^ (8 * simpleLieDim L) ≤ Real.exp (β * δ_c) := by
      calc C_rate * β ^ (8 * simpleLieDim L)
          ≤ Real.exp (Real.log (max 1 C_rate)) *
              Real.exp (8 * (simpleLieDim L : ℝ) * Real.log β) := by
            rw [hβ_pow]
            exact mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
        _ = Real.exp (Real.log (max 1 C_rate) + 8 * (simpleLieDim L : ℝ) * Real.log β) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (β * δ_c) := Real.exp_le_exp.mpr hshift_ge
    calc Real.exp (-(β * δ_c)) * (C_rate * β ^ (8 * simpleLieDim L))
        ≤ Real.exp (-(β * δ_c)) * Real.exp (β * δ_c) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpt_exp : ∀ U : Link4D N → G,
      Real.exp (β * Q_p U) ≤ 1 + Real.exp (-(β * δ_c)) * Real.exp (β * D_p U) := fun U ↦ by
    dsimp only [Q_p]
    by_cases hle : D_p U - δ_c ≤ 0
    · rw [max_eq_left hle, mul_zero, Real.exp_zero]
      linarith [mul_pos (Real.exp_pos (-(β * δ_c))) (Real.exp_pos (β * D_p U))]
    · push Not at hle
      rw [max_eq_right hle.le, ← Real.exp_add]
      have heq : -(β * δ_c) + β * D_p U = β * (D_p U - δ_c) := by ring
      rw [heq]
      linarith
  have hmgf_Q : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ Real.exp (β * Q_p U)) ≤ 2 := by
    have hmono := ymExpect4D_mono_cont hs_cont β
      (Real.continuous_exp.comp (continuous_const.mul hQ_cont))
      (continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul hD_cont)))) hpt_exp
    have hZ_pos := wilsonPartition4D_pos G hs_cont β N
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hlin_rhs :
        ymExpect4D G L.carrier.wilsonPlaq β N
          (fun U ↦ 1 + Real.exp (-(β * δ_c)) * Real.exp (β * D_p U)) =
        1 + Real.exp (-(β * δ_c)) *
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ Real.exp (β * D_p U)) := by
      unfold ymExpect4D
      have hpt : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (1 + Real.exp (-(β * δ_c)) * Real.exp (β * D_p U))) =
          fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U +
            Real.exp (-(β * δ_c)) *
              (wilsonBoltzmann4D L.carrier.wilsonPlaq β U * Real.exp (β * D_p U)) :=
        funext fun _ ↦ by ring
      have hI1 : Integrable (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (linkHaar4D G N) :=
        hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            Real.exp (β * D_p U)) (linkHaar4D G N) :=
        (hB_cont.mul (Real.continuous_exp.comp
          (continuous_const.mul hD_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hI2c : Integrable (fun U ↦ Real.exp (-(β * δ_c)) *
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β U * Real.exp (β * D_p U)))
          (linkHaar4D G N) := hI2.const_mul _
      rw [hpt, integral_add hI1 hI2c, integral_const_mul, add_div, mul_div_assoc]
      change wilsonPartition4D G L.carrier.wilsonPlaq β N /
          wilsonPartition4D G L.carrier.wilsonPlaq β N + _ = _
      rw [div_self hZ_pos.ne']
    have hmono' : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ Real.exp (β * Q_p U)) ≤
        1 + Real.exp (-(β * δ_c)) *
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ Real.exp (β * D_p U)) :=
      hmono.trans_eq hlin_rhs
    have hsl := hexp_sl2 n hN hβ hβ_pos.le le_rfl p
    have hm := mul_le_mul_of_nonneg_left hsl (Real.exp_pos (-(β * δ_c))).le
    linarith [hmono', hm.trans hexp_cancel]
  -- Step 2: Raw `k`-th moment of `Q_p`: `E[Q_p^k] ≤ 2 * β⁻¹ ^ k * k!`:
  have hQ_mom : ∀ k : ℕ,
      ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (Q_p U) ^ k) ≤
        2 * β⁻¹ ^ k * (k.factorial : ℝ) := fun k ↦ by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpt : ∀ U, (Q_p U) ^ k ≤ ((k.factorial : ℝ) * β⁻¹ ^ k) * Real.exp (β * Q_p U) := fun U ↦ by
      have hex := Real.pow_div_factorial_le_exp (β * Q_p U) (mul_nonneg hβ_pos.le (hQ_nn U)) k
      rw [div_le_iff₀ hfac_pos, mul_pow] at hex
      have hβk_pos : 0 < β ^ k := pow_pos hβ_pos k
      have hm := mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hβk_pos.le)
      have hcan : (β ^ k)⁻¹ * (β ^ k * (Q_p U) ^ k) = (Q_p U) ^ k := by
        rw [← mul_assoc, inv_mul_cancel₀ hβk_pos.ne', one_mul]
      rw [hcan, ← inv_pow] at hm
      linarith [show β⁻¹ ^ k * (Real.exp (β * Q_p U) * (k.factorial : ℝ)) =
        ((k.factorial : ℝ) * β⁻¹ ^ k) * Real.exp (β * Q_p U) by ring]
    have hmono := ymExpect4D_mono_cont hs_cont β (hQ_cont.pow k)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hQ_cont))) hpt
    have hsmul : ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ ((k.factorial : ℝ) * β⁻¹ ^ k) * Real.exp (β * Q_p U)) =
        ((k.factorial : ℝ) * β⁻¹ ^ k) *
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ Real.exp (β * Q_p U)) := by
      unfold ymExpect4D
      have hpt2 : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (((k.factorial : ℝ) * β⁻¹ ^ k) * Real.exp (β * Q_p U))) =
          fun U ↦ ((k.factorial : ℝ) * β⁻¹ ^ k) *
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β U * Real.exp (β * Q_p U)) :=
        funext fun _ ↦ by ring
      rw [hpt2, integral_const_mul, mul_div_assoc]
    have hmono' : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (Q_p U) ^ k) ≤
        ((k.factorial : ℝ) * β⁻¹ ^ k) *
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ Real.exp (β * Q_p U)) :=
      hmono.trans_eq hsmul
    have hm := mul_le_mul_of_nonneg_left hmgf_Q
      (mul_nonneg hfac_pos.le (pow_nonneg (inv_nonneg.mpr hβ_pos.le) k))
    linarith [hmono', hm]
  -- Step 3: Equipartition mean bound (`k = 1`):
  have hD_le_sum : ∀ U, D_p U ≤ δ_c + Q_p U := fun U ↦ by
    dsimp only [Q_p]
    linarith [le_max_right (0 : ℝ) (D_p U - δ_c)]
  have hmean_D : ymExpect4D G L.carrier.wilsonPlaq β N D_p ≤ (A_G * (1 + Real.log β) + 2) / β := by
    have hmono := ymExpect4D_mono_cont hs_cont β hD_cont (continuous_const.add hQ_cont) hD_le_sum
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hZ_pos := wilsonPartition4D_pos G hs_cont β N
    have hadd : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ δ_c + Q_p U) =
        δ_c + ymExpect4D G L.carrier.wilsonPlaq β N Q_p := by
      unfold ymExpect4D
      have hpt : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (δ_c + Q_p U)) =
          fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * δ_c +
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U * Q_p U := funext fun _ ↦ by ring
      have hI1 : Integrable (fun U : Link4D N → G ↦
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U * δ_c) (linkHaar4D G N) :=
        (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun U : Link4D N → G ↦
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U * Q_p U) (linkHaar4D G N) :=
        (hB_cont.mul hQ_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hpt, integral_add hI1 hI2, integral_mul_const, add_div]
      change wilsonPartition4D G L.carrier.wilsonPlaq β N * δ_c /
          wilsonPartition4D G L.carrier.wilsonPlaq β N + _ = _
      rw [mul_div_cancel_left₀ δ_c hZ_pos.ne']
    have hmono' : ymExpect4D G L.carrier.wilsonPlaq β N D_p ≤
        δ_c + ymExpect4D G L.carrier.wilsonPlaq β N Q_p := hmono.trans_eq hadd
    have hQ1 := hQ_mom 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hQ1
    have hrhs : δ_c + 2 * β⁻¹ = (A_G * (1 + Real.log β) + 2) / β := by
      dsimp [δ_c]; field_simp [hβ_pos.ne']
    linarith [hmono', hQ1, hrhs]
  -- Step 4: General `k`-th moment bound for `D_p`:
  refine ⟨hmgf_Q, hmean_D, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [ymExpect4D_const_ubwm hs_cont β 1]
    norm_num
  · have hpt_k : ∀ U : Link4D N → G,
        (D_p U) ^ k ≤ (2 : ℝ) ^ k * δ_c ^ k + (2 : ℝ) ^ k * (Q_p U) ^ k := fun U ↦ by
      have h1 : (D_p U) ^ k ≤ (δ_c + Q_p U) ^ k := pow_le_pow_left₀ (hD_nn U) (hD_le_sum U) k
      have h2 : (δ_c + Q_p U) ^ k ≤ (2 : ℝ) ^ (k - 1) * (δ_c ^ k + (Q_p U) ^ k) := by
        have hfin := finset_sum_pow_le_card_mul_sum_pow (Finset.univ : Finset (Fin 2))
          (f := ![δ_c, Q_p U]) (fun i _ ↦ by fin_cases i <;> simp [hδc_nn, hQ_nn U]) hk_pos
        simpa [Fin.sum_univ_two] using hfin
      have h2_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)
      have hsum_nn : 0 ≤ δ_c ^ k + (Q_p U) ^ k :=
        add_nonneg (pow_nonneg hδc_nn k) (pow_nonneg (hQ_nn U) k)
      have h3 := mul_le_mul_of_nonneg_right h2_le hsum_nn
      linarith
    have hmono := ymExpect4D_mono_cont hs_cont β (hD_cont.pow k)
      (continuous_const.add (continuous_const.mul (hQ_cont.pow k))) hpt_k
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hZ_pos := wilsonPartition4D_pos G hs_cont β N
    have hrhs_lin : ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ (2 : ℝ) ^ k * δ_c ^ k + (2 : ℝ) ^ k * (Q_p U) ^ k) =
        (2 : ℝ) ^ k * δ_c ^ k +
          (2 : ℝ) ^ k * ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (Q_p U) ^ k) := by
      unfold ymExpect4D
      have hpt : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            ((2 : ℝ) ^ k * δ_c ^ k + (2 : ℝ) ^ k * (Q_p U) ^ k)) =
          fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * ((2 : ℝ) ^ k * δ_c ^ k) +
            (2 : ℝ) ^ k * (wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (Q_p U) ^ k) :=
        funext fun _ ↦ by ring
      have hI1 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            ((2 : ℝ) ^ k * δ_c ^ k)) (linkHaar4D G N) :=
        (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (Q_p U) ^ k) (linkHaar4D G N) :=
        (hB_cont.mul (hQ_cont.pow k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hI2c : Integrable (fun U ↦ (2 : ℝ) ^ k *
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (Q_p U) ^ k)) (linkHaar4D G N) :=
        hI2.const_mul _
      rw [hpt, integral_add hI1 hI2c, integral_mul_const, integral_const_mul, add_div]
      change wilsonPartition4D G L.carrier.wilsonPlaq β N * ((2 : ℝ) ^ k * δ_c ^ k) /
          wilsonPartition4D G L.carrier.wilsonPlaq β N +
          ((2 : ℝ) ^ k * _) / wilsonPartition4D G L.carrier.wilsonPlaq β N = _
      rw [mul_div_cancel_left₀ _ hZ_pos.ne', mul_div_assoc]
    have hmono' : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (D_p U) ^ k) ≤
        (2 : ℝ) ^ k * δ_c ^ k +
          (2 : ℝ) ^ k * ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (Q_p U) ^ k) :=
      hmono.trans_eq hrhs_lin
    have hinv_le_δ : β⁻¹ ≤ δ_c := by
      dsimp [δ_c]
      rw [inv_eq_one_div, div_le_div_iff_of_pos_right hβ_pos]
      nlinarith
    have hinv_pow : β⁻¹ ^ k ≤ δ_c ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hβ_pos.le) hinv_le_δ k
    have h1_le_fac : (1 : ℝ) ≤ (k.factorial : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos k)
    have h2δ_eq : (2 * A_G * (1 + Real.log β) / β) ^ k = (2 : ℝ) ^ k * δ_c ^ k := by
      dsimp [δ_c]
      rw [← mul_pow]
      congr 1; ring
    have hQ_step : (2 : ℝ) ^ k * ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (Q_p U) ^ k) ≤
        2 * ((2 : ℝ) ^ k * δ_c ^ k) * (k.factorial : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left (hQ_mom k) (pow_nonneg zero_le_two k)
      have hm2 : (2 : ℝ) ^ k * (2 * β⁻¹ ^ k * (k.factorial : ℝ)) ≤
          (2 : ℝ) ^ k * (2 * δ_c ^ k * (k.factorial : ℝ)) := by
        have hfac_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
        have hinner : 2 * β⁻¹ ^ k * (k.factorial : ℝ) ≤ 2 * δ_c ^ k * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_pow zero_le_two) hfac_nn
        exact mul_le_mul_of_nonneg_left hinner (pow_nonneg zero_le_two k)
      linarith
    have hterm1 : (2 : ℝ) ^ k * δ_c ^ k ≤ ((2 : ℝ) ^ k * δ_c ^ k) * (k.factorial : ℝ) := by
      have hnn : 0 ≤ (2 : ℝ) ^ k * δ_c ^ k := by positivity
      nlinarith
    rw [h2δ_eq]
    linarith [hmono', hQ_step, hterm1]

end SinglePlaquetteMoments


/-!
## Section 2 (`UBWM2`): Unconditional Bare-Wilson Finite-Set Plaquette-Sum `L^k` Moments
-/

section FinsetPlaquetteMoments

/-- **UBWM2 (`bareWilson_finsetPlaqDeficit_sum_moment_le`):**
    Unconditionally for every `(G, L : IsCompactConnectedSimpleLieGroup G)`, there exists `A_G ≥ 1`
    such that for every even 4-torus `N` (`∀ μ, N μ = 2 * n μ`), every `1 ≤ β`, every finite
    plaquette set `S : Finset (Plaquette4D N)`, and every `1 ≤ k`:
    `ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ (∑ p ∈ S, ((L.repDim : ℝ) -
          L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k) ≤
      3 * ((S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ)`. -/
theorem bareWilson_finsetPlaqDeficit_sum_moment_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (S : Finset (Plaquette4D N)) {k : ℕ}, 1 ≤ k →
        ymExpect4D G L.carrier.wilsonPlaq β N
            (fun U ↦ (∑ p ∈ S, ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k) ≤
          3 * ((S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ) := by
  obtain ⟨A_G, hAG_ge1, hsingle⟩ := bareWilson_plaqDeficit_shifted_mgf_and_moments_le L
  refine ⟨A_G, hAG_ge1, fun {N} _ n hN {β} hβ S {k} hk ↦ ?_⟩
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hD_cont : ∀ p : Plaquette4D N, Continuous (fun U : Link4D N → G ↦
      (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) := fun p ↦
    continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p))
  have hpt : ∀ U : Link4D N → G,
      (∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k ≤
        ((S.card : ℝ)) ^ (k - 1) *
          ∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k :=
    fun U ↦ finset_sum_pow_le_card_mul_sum_pow S (fun p _ ↦ plaqDeficit_nonneg_ubwm L p U) hk
  have hmono := ymExpect4D_mono_cont hs_cont β
    ((continuous_finsetSum S fun p _ ↦ hD_cont p).pow k)
    (continuous_const.mul (continuous_finsetSum S fun p _ ↦ (hD_cont p).pow k)) hpt
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
  have hsum_lin : ymExpect4D G L.carrier.wilsonPlaq β N
      (fun U ↦ ((S.card : ℝ)) ^ (k - 1) *
        ∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k) =
      ((S.card : ℝ)) ^ (k - 1) *
        ∑ p ∈ S, ymExpect4D G L.carrier.wilsonPlaq β N
          (fun U ↦ ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k) := by
    unfold ymExpect4D
    have hpt2 : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (((S.card : ℝ)) ^ (k - 1) *
            ∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k)) =
        fun U ↦ ((S.card : ℝ)) ^ (k - 1) *
          ∑ p ∈ S, wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k :=
      funext fun U ↦ by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hterm_int : ∀ p ∈ S, Integrable
        (fun U : Link4D N → G ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k)
        (linkHaar4D G N) := fun p _ ↦
      (hB_cont.mul ((hD_cont p).pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt2, integral_const_mul, integral_finsetSum S hterm_int, mul_div_assoc, Finset.sum_div]
  have hsum_le : (∑ p ∈ S, ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ k)) ≤
      (S.card : ℝ) * (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) := by
    calc _ ≤ ∑ _p ∈ S, (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ (hsingle n hN hβ p).2.2 k
      _ = (S.card : ℝ) * (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (Nat.cast_nonneg S.card) (k - 1))
  have hcard_pow : ((S.card : ℝ)) ^ (k - 1) * (S.card : ℝ) = ((S.card : ℝ)) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hrew : ((S.card : ℝ)) ^ (k - 1) *
      ((S.card : ℝ) * (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ))) =
      3 * ((S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ) := by
    rw [mul_pow, ← hcard_pow]; ring
  exact (hmono.trans_eq hsum_lin).trans (hmul.trans_eq hrew)

end FinsetPlaquetteMoments


/-!
## Section 3 (`UBWM3`): Unconditional Bare-Wilson `L^k` Moments of `plaqCubeCellField` &
Contractible `boxAxialGauge4D` Links
-/

section CubeCellAndAxialGaugeMoments

/-- **UBWM3a (`bareWilson_plaqCubeCell_and_centered_subexp_moments_le`):**
    Unconditionally on bare 4D Haar–Wilson for every compact connected simple Lie group `(G, L)`,
    every even 4-torus `N` (`∀ μ, N μ = 2 * n μ`), every `1 ≤ β`, every site `x : Site4D N`, and
    every `1 ≤ k`:
    1. Raw cube-cell deficit:
       `ymExpect4D G L.carrier.wilsonPlaq β N
         (fun U ↦ |1 - plaqCubeCellField L.carrier.wilsonPlaq x U| ^ k) ≤
           3 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * k!`;
    2. Centered cube-cell fluctuation (`plaqCubeCellField - fieldMean`):
       `ymExpect4D G L.carrier.wilsonPlaq β N
         (fun U ↦ |plaqCubeCellField L.carrier.wilsonPlaq x U -
           fieldMean L.carrier.wilsonPlaq β N (plaqCubeCellField L.carrier.wilsonPlaq)| ^ k) ≤
           6 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * k!`. -/
theorem bareWilson_plaqCubeCell_and_centered_subexp_moments_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (x : Site4D N) {k : ℕ}, 1 ≤ k →
        ymExpect4D G L.carrier.wilsonPlaq β N
            (fun U ↦ |1 - plaqCubeCellField L.carrier.wilsonPlaq x U| ^ k) ≤
          3 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * (k.factorial : ℝ) ∧
        ymExpect4D G L.carrier.wilsonPlaq β N
            (fun U ↦ |plaqCubeCellField L.carrier.wilsonPlaq x U -
              fieldMean L.carrier.wilsonPlaq β N (plaqCubeCellField L.carrier.wilsonPlaq)| ^ k) ≤
          6 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
  obtain ⟨A_G, hAG_ge1, hsingle⟩ := bareWilson_plaqDeficit_shifted_mgf_and_moments_le L
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.carrier.two_le_dim)
  have hs1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) := by
    change charPlaq G L.carrier.rep 1 = (L.repDim : ℝ)
    exact charPlaq_one_dim L.carrier.rep
  refine ⟨A_G, hAG_ge1, fun {N} _ n hN {β} hβ x {k} hk ↦ ?_⟩
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  set F_def : (Link4D N → G) → ℝ := fun U ↦ 1 - plaqCubeCellField L.carrier.wilsonPlaq x U
  have hF_cont : Continuous F_def := continuous_const.sub (continuous_plaqCubeCellField hs_cont x)
  have hF_eq : ∀ U : Link4D N → G,
      F_def U = (∑ f : CubeFace4D, ((L.repDim : ℝ) -
        L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) /
        (24 * (L.repDim : ℝ)) := fun U ↦ by
    dsimp only [F_def]
    unfold plaqCubeCellField
    rw [hs1]
    have h24d : (24 * (L.repDim : ℝ)) ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    field_simp [h24d]
    ring
  have hF_nn : ∀ U : Link4D N → G, 0 ≤ F_def U := fun U ↦ by
    rw [hF_eq U]
    exact div_nonneg (Finset.sum_nonneg fun f _ ↦
      plaqDeficit_nonneg_ubwm L (cubeShiftSite x f.1.1, f.1.2) U) (by positivity)
  have hraw : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ |F_def U| ^ k) ≤
      3 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
    have habs_eq : (fun U ↦ |F_def U| ^ k) = fun U ↦ (F_def U) ^ k :=
      funext fun U ↦ by rw [abs_of_nonneg (hF_nn U)]
    rw [habs_eq]
    have hpt : ∀ U : Link4D N → G,
        (F_def U) ^ k ≤ ((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) *
          ∑ f : CubeFace4D, ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k :=
      fun U ↦ by
        rw [hF_eq U, div_pow, mul_pow]
        have hsum_j := finset_sum_pow_le_card_mul_sum_pow (Finset.univ : Finset CubeFace4D)
          (f := fun f ↦ (L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))
          (fun f _ ↦ plaqDeficit_nonneg_ubwm L (cubeShiftSite x f.1.1, f.1.2) U) hk
        rw [Finset.card_univ, card_cubeFace4D] at hsum_j
        have hden_pos : 0 < (24 : ℝ) ^ k * (L.repDim : ℝ) ^ k := by positivity
        have hdiv := div_le_div_of_nonneg_right hsum_j hden_pos.le
        have h24_pow : (24 : ℝ) ^ k = (24 : ℝ) ^ (k - 1) * 24 := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        have hsimp : ((24 : ℝ) ^ (k - 1) * ∑ f : CubeFace4D, ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k) /
              ((24 : ℝ) ^ k * (L.repDim : ℝ) ^ k) =
            ((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) * ∑ f : CubeFace4D, ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k := by
          rw [h24_pow]
          have h24k : (24 : ℝ) ^ (k - 1) ≠ 0 := by positivity
          have hdk : (L.repDim : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h24k, hdk]
        exact hdiv.trans_eq hsimp
    have hD_f : ∀ f : CubeFace4D, Continuous (fun U : Link4D N → G ↦
        (L.repDim : ℝ) -
          L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) :=
      fun f ↦ continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G _))
    have hmono := ymExpect4D_mono_cont hs_cont β (hF_cont.pow k)
      (continuous_const.mul (continuous_finsetSum Finset.univ fun f _ ↦ (hD_f f).pow k)) hpt
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hlin : ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ ((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) * ∑ f : CubeFace4D, ((L.repDim : ℝ) -
          L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k) =
        ((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) * ∑ f : CubeFace4D,
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k) := by
      unfold ymExpect4D
      have hpt2 : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) * ∑ f : CubeFace4D, ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k)) =
          fun U ↦ ((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) * ∑ f : CubeFace4D,
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U * ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k :=
        funext fun U ↦ by
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by ring
      have hterm_int : ∀ f ∈ (Finset.univ : Finset CubeFace4D), Integrable
          (fun U : Link4D N → G ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k)
          (linkHaar4D G N) := fun f _ ↦
        (hB_cont.mul ((hD_f f).pow k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hpt2, integral_const_mul, integral_finsetSum Finset.univ hterm_int, mul_div_assoc,
        Finset.sum_div]
    have hsum_le : (∑ f : CubeFace4D, ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦
          ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k)) ≤
        24 * (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) := by
      calc _ ≤ ∑ _f : CubeFace4D,
            (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) :=
            Finset.sum_le_sum fun f _ ↦ (hsingle n hN hβ (cubeShiftSite x f.1.1, f.1.2)).2.2 k
        _ = 24 * (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
            norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (by positivity : 0 ≤ (1 : ℝ) / (24 * (L.repDim : ℝ) ^ k))
    have hrew : ((1 : ℝ) / (24 * (L.repDim : ℝ) ^ k)) *
        (24 * (3 * (2 * A_G * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ))) =
        3 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
      rw [div_pow, div_pow, mul_pow]
      have hdk : (L.repDim : ℝ) ^ k ≠ 0 := by positivity
      have hβk : β ^ k ≠ 0 := by positivity
      field_simp [hdk, hβk]
      rw [mul_pow]; ring
    exact (hmono.trans_eq hlin).trans (hmul.trans_eq hrew)
  refine ⟨hraw, ?_⟩
  -- Centered fluctuation `plaqCubeCellField - fieldMean = E[F_def] - F_def`:
  set m_F : ℝ := ymExpect4D G L.carrier.wilsonPlaq β N F_def
  have hmF_nn : 0 ≤ m_F := by
    have h0 := ymExpect4D_mono_cont hs_cont β continuous_const hF_cont hF_nn
    rwa [ymExpect4D_const_ubwm hs_cont β 0] at h0
  have hmF_eq : 1 - fieldMean L.carrier.wilsonPlaq β N (plaqCubeCellField L.carrier.wilsonPlaq) =
      m_F := by
    rw [← mean_site (G := G) β (fun z v W ↦ plaqCubeCellField_shift L.carrier.wilsonPlaq z v W) x]
    dsimp [m_F, F_def]
    unfold ymExpect4D
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hZ_pos := wilsonPartition4D_pos G hs_cont β N
    have hpt : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (1 - plaqCubeCellField L.carrier.wilsonPlaq x U)) =
        fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U -
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            plaqCubeCellField L.carrier.wilsonPlaq x U := funext fun _ ↦ by ring
    have hI1 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U)
        (linkHaar4D G N) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          plaqCubeCellField L.carrier.wilsonPlaq x U) (linkHaar4D G N) :=
      (hB_cont.mul (continuous_plaqCubeCellField hs_cont x)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_sub hI1 hI2, sub_div]
    change 1 - _ = wilsonPartition4D G L.carrier.wilsonPlaq β N /
        wilsonPartition4D G L.carrier.wilsonPlaq β N - _
    rw [div_self hZ_pos.ne']
  have hcent_eq : (fun U ↦ |plaqCubeCellField L.carrier.wilsonPlaq x U -
        fieldMean L.carrier.wilsonPlaq β N (plaqCubeCellField L.carrier.wilsonPlaq)| ^ k) =
      fun U ↦ |m_F - F_def U| ^ k := funext fun U ↦ by
    dsimp [F_def]
    rw [← hmF_eq]
    congr 2; ring
  rw [hcent_eq]
  have hpt_sub : ∀ U : Link4D N → G, |m_F - F_def U| ^ k ≤ (F_def U) ^ k + m_F ^ k := fun U ↦ by
    by_cases hge : F_def U ≤ m_F
    · have habs : |m_F - F_def U| ≤ m_F := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        linarith [hF_nn U]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
        (le_add_of_nonneg_left (pow_nonneg (hF_nn U) k))
    · push Not at hge
      have habs : |m_F - F_def U| ≤ F_def U := by
        rw [abs_of_neg (sub_neg.mpr hge)]
        linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
        (le_add_of_nonneg_right (pow_nonneg hmF_nn k))
  have hmono := ymExpect4D_mono_cont hs_cont β
    ((continuous_const.sub hF_cont).abs.pow k)
    ((hF_cont.pow k).add continuous_const) hpt_sub
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β N
  have hadd : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (F_def U) ^ k + m_F ^ k) =
      ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (F_def U) ^ k) + m_F ^ k := by
    unfold ymExpect4D
    have hpt : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * ((F_def U) ^ k + m_F ^ k)) =
        fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F_def U) ^ k +
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (m_F ^ k) := funext fun _ ↦ by ring
    have hI1 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (F_def U) ^ k) (linkHaar4D G N) :=
      (hB_cont.mul (hF_cont.pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          m_F ^ k) (linkHaar4D G N) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_add hI1 hI2, integral_mul_const, add_div]
    change _ + wilsonPartition4D G L.carrier.wilsonPlaq β N * m_F ^ k /
        wilsonPartition4D G L.carrier.wilsonPlaq β N = _
    rw [mul_div_cancel_left₀ _ hZ_pos.ne']
  have hmono' : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ |m_F - F_def U| ^ k) ≤
      ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (F_def U) ^ k) + m_F ^ k :=
    hmono.trans_eq hadd
  have hjens := ymExpect4D_pow_jensen hs_cont β hF_cont hF_nn hk
  have habs_raw : ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ (F_def U) ^ k) ≤
      3 * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
    have h1 : (fun U ↦ |F_def U| ^ k) = fun U ↦ (F_def U) ^ k :=
      funext fun U ↦ by rw [abs_of_nonneg (hF_nn U)]
    rwa [h1] at hraw
  linarith [hmono', hjens, habs_raw]

/-- **UBWM3b (`bareWilson_boxAxialGauge_link_subexp_moments_le`):**
    Unconditionally on bare 4D Haar–Wilson for every compact connected simple Lie group `(G, L)`,
    there exists `A_G ≥ 1` such that on every even cube `cube4 (2 * m_half)` (`[NeZero m_half]`),
    for every `R : ℕ` with `R + 1 < 2 * m_half`, every anchor `z₀`, every site `x` with
    `∀ α, relBoxCoord4D z₀ x α ≤ R`, every direction `μ : Fin 4`, every `1 ≤ β`, and every
    `1 ≤ k`:
    1. Axial-gauge link deficit `L^k` moment:
       `ymExpect4D G L.carrier.wilsonPlaq β (cube4 (2 * m_half))
         (fun U ↦ ((L.repDim : ℝ) -
           L.carrier.wilsonPlaq (boxAxialGauge4D U z₀ (x, μ))) ^ k) ≤
           3 * (3 * (R : ℝ) * ((boxPlaqs4D (2 * m_half) R z₀).card : ℝ) *
             (2 * A_G * (1 + Real.log β) / β)) ^ k * k!`;
    2. Axial-gauge squared Frobenius distance `L^k` moment (`L^{2k}` sub-Gaussian norm moment!):
       `ymExpect4D G L.carrier.wilsonPlaq β (cube4 (2 * m_half))
         (fun U ↦ (∑ i : Fin L.repDim, ∑ j : Fin L.repDim,
           Complex.normSq (L.carrier.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j -
             (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j)) ^ k) ≤
           3 * (6 * (R : ℝ) * ((boxPlaqs4D (2 * m_half) R z₀).card : ℝ) *
             (2 * A_G * (1 + Real.log β) / β)) ^ k * k!`. -/
theorem bareWilson_boxAxialGauge_link_subexp_moments_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {m_half R : ℕ} [NeZero m_half], R + 1 < 2 * m_half →
      ∀ (z₀ x : Site4D (cube4 (2 * m_half))),
        (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R) →
      ∀ (μ : Fin 4) {β : ℝ}, 1 ≤ β → ∀ {k : ℕ}, 1 ≤ k →
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 (2 * m_half))
            (fun U ↦ ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (boxAxialGauge4D U z₀ (x, μ))) ^ k) ≤
          3 * (3 * (R : ℝ) * ((boxPlaqs4D (2 * m_half) R z₀).card : ℝ) *
            (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ) ∧
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 (2 * m_half))
            (fun U ↦ (∑ i : Fin L.repDim, ∑ j : Fin L.repDim,
              Complex.normSq (L.carrier.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j -
                (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j)) ^ k) ≤
          3 * (6 * (R : ℝ) * ((boxPlaqs4D (2 * m_half) R z₀).card : ℝ) *
            (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ) := by
  obtain ⟨A_G, hAG_ge1, hfin⟩ := bareWilson_finsetPlaqDeficit_sum_moment_le L
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  refine ⟨A_G, hAG_ge1, fun {m_half R} _ hRM z₀ x hx μ {β} hβ {k} hk ↦ ?_⟩
  have hm_pos : 0 < m_half := Nat.pos_of_ne_zero (NeZero.ne m_half)
  have _ : NeZero (2 * m_half) := ⟨by omega⟩
  have _ : ∀ α : Fin 4, NeZero (cube4 (2 * m_half) α) := fun _ ↦ inferInstance
  set S := boxPlaqs4D (2 * m_half) R z₀
  have hsum_bd := hfin (N := cube4 (2 * m_half)) (fun _ ↦ m_half) (fun _ ↦ rfl) hβ S hk
  -- Continuity of `U ↦ boxAxialGauge4D U z₀ e`:
  have hpoly_cont : ∀ (y : Site4D (cube4 (2 * m_half))) (ν : Fin 4) (n : ℕ),
      Continuous (fun U : Link4D (cube4 (2 * m_half)) → G ↦ polyakovChain4D U y ν n) := by
    intro y ν n
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.mul (continuous_apply (shiftSiteIter4D y ν n, ν))
  have htree_cont : ∀ y : Site4D (cube4 (2 * m_half)),
      Continuous (fun U : Link4D (cube4 (2 * m_half)) → G ↦ boxAxialTreeHolonomy4D U z₀ y) :=
    fun y ↦ by
      unfold boxAxialTreeHolonomy4D
      exact (((hpoly_cont _ _ _).mul (hpoly_cont _ _ _)).mul (hpoly_cont _ _ _)).mul
        (hpoly_cont _ _ _)
  have hlink_cont : Continuous (fun U : Link4D (cube4 (2 * m_half)) → G ↦
      boxAxialGauge4D U z₀ (x, μ)) := by
    unfold boxAxialGauge4D gaugeTransform4D
    exact ((htree_cont x).mul (continuous_apply (x, μ))).mul
      (htree_cont (shiftSite4D x μ)).inv
  have hD_sum_cont : Continuous (fun U : Link4D (cube4 (2 * m_half)) → G ↦
      ∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) :=
    continuous_finsetSum S fun p _ ↦
      continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p))
  have hsmul_ym : ∀ c : ℝ,
      ymExpect4D G L.carrier.wilsonPlaq β (cube4 (2 * m_half))
          (fun U ↦ c ^ k *
            (∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k) =
        c ^ k * ymExpect4D G L.carrier.wilsonPlaq β (cube4 (2 * m_half))
          (fun U ↦ (∑ p ∈ S, ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k) := fun c ↦ by
    unfold ymExpect4D
    have hpt : (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (c ^ k * (∑ p ∈ S, ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k)) =
        fun U ↦ c ^ k * (wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (∑ p ∈ S, ((L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k) := funext fun _ ↦ by ring
    rw [hpt, integral_const_mul, mul_div_assoc]
  refine ⟨?_, ?_⟩
  · have hpt1 : ∀ U : Link4D (cube4 (2 * m_half)) → G,
        ((L.repDim : ℝ) - L.carrier.wilsonPlaq (boxAxialGauge4D U z₀ (x, μ))) ^ k ≤
          (3 * (R : ℝ)) ^ k *
            (∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k :=
      fun U ↦ by
        have hnn : 0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (boxAxialGauge4D U z₀ (x, μ)) := by
          have hle : L.carrier.wilsonPlaq (boxAxialGauge4D U z₀ (x, μ)) ≤ (L.repDim : ℝ) := by
            change charPlaq G L.carrier.rep _ ≤ (L.repDim : ℝ)
            exact (le_abs_self _).trans (abs_charPlaq_le_dim G L.carrier.rep _)
          linarith
        have hlad := (boxAxialGauge4D_plaqLadder_deficit_and_frob_le hRM L.carrier.rep U z₀ x hx
          μ).2.1
        rw [← mul_pow]
        exact pow_le_pow_left₀ hnn hlad k
    have hmono := ymExpect4D_mono_cont hs_cont β
      ((continuous_const.sub (hs_cont.comp hlink_cont)).pow k)
      (continuous_const.mul (hD_sum_cont.pow k)) hpt1
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (pow_nonneg (by positivity : 0 ≤ 3 * (R : ℝ)) k)
    have hrew : (3 * (R : ℝ)) ^ k *
        (3 * ((S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ)) =
        3 * (3 * (R : ℝ) * (S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k *
          (k.factorial : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow]; ring
    exact (hmono.trans_eq (hsmul_ym (3 * (R : ℝ)))).trans (hmul.trans_eq hrew)
  · have hpt2 : ∀ U : Link4D (cube4 (2 * m_half)) → G,
        (∑ i : Fin L.repDim, ∑ j : Fin L.repDim,
          Complex.normSq (L.carrier.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j -
            (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j)) ^ k ≤
          (6 * (R : ℝ)) ^ k *
            (∑ p ∈ S, ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ^ k :=
      fun U ↦ by
        have hnn : 0 ≤ ∑ i : Fin L.repDim, ∑ j : Fin L.repDim,
            Complex.normSq (L.carrier.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j -
              (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
        have hlad := (boxAxialGauge4D_plaqLadder_deficit_and_frob_le hRM L.carrier.rep U z₀ x hx
          μ).2.2
        rw [← mul_pow]
        exact pow_le_pow_left₀ hnn hlad k
    have hfrob_cont : Continuous (fun U : Link4D (cube4 (2 * m_half)) → G ↦
        ∑ i : Fin L.repDim, ∑ j : Fin L.repDim,
          Complex.normSq (L.carrier.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j -
            (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j)) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          Complex.continuous_normSq.comp
            (((L.carrier.rep.ρ_cont i j).comp hlink_cont).sub continuous_const)
    have hmono := ymExpect4D_mono_cont hs_cont β
      (hfrob_cont.pow k) (continuous_const.mul (hD_sum_cont.pow k)) hpt2
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (pow_nonneg (by positivity : 0 ≤ 6 * (R : ℝ)) k)
    have hrew : (6 * (R : ℝ)) ^ k *
        (3 * ((S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k * (k.factorial : ℝ)) =
        3 * (6 * (R : ℝ) * (S.card : ℝ) * (2 * A_G * (1 + Real.log β) / β)) ^ k *
          (k.factorial : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow]; ring
    exact (hmono.trans_eq (hsmul_ym (6 * (R : ℝ)))).trans (hmul.trans_eq hrew)

end CubeCellAndAxialGaugeMoments


/-!
## Section 4 (`UBWM4`): Large-`β` Bare-Wilson Decay vs `16^m`-Rescaled Divergence Foils (`Law 51`)
-/

section BareWilsonVsRescaledFoils

/-- **UBWM4 (`su2_large_beta_subexp_decay_vs_unrescaled_16m_foils`):**
    Two-sided asymptotic controls:
    1. **Large-`β` bare-Wilson moment decay:** For every `A > 0` and `1 ≤ k`,
       `Tendsto (fun β : ℝ ↦ (A * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) atTop (𝓝 0)`;
    2. **Law 51 candor foil (`16^m`-rescaled divergence without UV tadpole subtraction):**
       For every `0 < c_R`, `0 < ℓ_conf`, `0 < M₁`, `0 < c₁`, and `0 ≤ β₀`,
       `Tendsto (fun m : ℕ ↦ canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m *
         ((1 + Real.log (max 1 (β₀ + c₁ * (m : ℝ)))) / max 1 (β₀ + c₁ * (m : ℝ)))) atTop atTop`. -/
theorem su2_large_beta_subexp_decay_vs_unrescaled_16m_foils :
    (∀ {A : ℝ}, 0 < A → ∀ {k : ℕ}, 1 ≤ k →
      Tendsto (fun β : ℝ ↦ (A * (1 + Real.log β) / β) ^ k * (k.factorial : ℝ)) atTop (𝓝 0)) ∧
    (∀ {c_R ℓ_conf c₁ β₀ : ℝ} {M₁ : ℕ},
      0 < c_R → 0 < ℓ_conf → 0 < M₁ → 0 < c₁ → 0 ≤ β₀ →
      Tendsto (fun m : ℕ ↦ canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m *
        ((1 + Real.log (max 1 (β₀ + c₁ * (m : ℝ)))) / max 1 (β₀ + c₁ * (m : ℝ))))
        atTop atTop) := by
  refine ⟨fun {A} hA {k} hk ↦ ?_, fun {c_R ℓ_conf c₁ β₀ M₁} hcR hℓ hM₁ hc₁ hβ₀ ↦ ?_⟩
  · have hbase : Tendsto (fun β : ℝ ↦ A * (1 + Real.log β) / β) atTop (𝓝 0) := by
      have hsqrt_inv : Tendsto (fun β : ℝ ↦ 3 * A * (Real.sqrt β)⁻¹) atTop (𝓝 0) := by
        have hsq_top : Tendsto Real.sqrt atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦
            (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
              (Real.sqrt_le_sqrt hx))⟩
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_inv_atTop_zero.comp hsq_top).const_mul (3 * A)
      refine squeeze_zero' ?_ ?_ hsqrt_inv
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
        have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
        have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
        have h1_le_sq : 1 ≤ Real.sqrt β := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
        have hlog_le : Real.log β ≤ 2 * Real.sqrt β := by
          have hsq2 : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ_pos.le
          have hl := Real.log_le_sub_one_of_pos hsq_pos
          have hlog_sq : Real.log β = 2 * Real.log (Real.sqrt β) := by
            conv_lhs => rw [← hsq2]
            rw [Real.log_pow]; norm_num
          linarith
        have hnum : 1 + Real.log β ≤ 3 * Real.sqrt β := by linarith
        have hdiv : (1 + Real.log β) / β ≤ 3 * (Real.sqrt β)⁻¹ := by
          rw [div_le_iff₀ hβ_pos]
          calc 1 + Real.log β ≤ 3 * Real.sqrt β := hnum
            _ = 3 * (Real.sqrt β)⁻¹ * (Real.sqrt β * Real.sqrt β) := by
                field_simp [hsq_pos.ne']
            _ = 3 * (Real.sqrt β)⁻¹ * β := by rw [Real.mul_self_sqrt hβ_pos.le]
        calc A * (1 + Real.log β) / β
            = A * ((1 + Real.log β) / β) := by ring
          _ ≤ A * (3 * (Real.sqrt β)⁻¹) := mul_le_mul_of_nonneg_left hdiv hA.le
          _ = 3 * A * (Real.sqrt β)⁻¹ := by ring
    have hpow : Tendsto (fun β : ℝ ↦ (A * (1 + Real.log β) / β) ^ k) atTop (𝓝 0) := by
      have hp := hbase.pow k
      rwa [zero_pow (Nat.pos_iff_ne_zero.mp hk)] at hp
    simpa only [zero_mul] using hpow.mul_const (k.factorial : ℝ)
  · have hM₁_r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    set C_z : ℝ := c_R⁻¹ * ((M₁ : ℝ) / ℓ_conf) ^ 4
    have hCz_pos : 0 < C_z := by dsimp [C_z]; positivity
    set B_sl : ℝ := β₀ + c₁ + 1
    have hBsl_pos : 0 < B_sl := by dsimp [B_sl]; linarith
    have h2_top : Tendsto (fun m : ℕ ↦ (C_z / B_sl) * (2 : ℝ) ^ m) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hCz_pos hBsl_pos)
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine tendsto_atTop_mono (fun m ↦ ?_) h2_top
    have hZm_eq : canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m = C_z * (16 : ℝ) ^ m := by
      unfold canonicalCubeScale twoLoopSpacing dyadicConfBase
      dsimp [C_z]
      push_cast
      have h16 : ((2 : ℝ) ^ m) ^ 4 = (16 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [inv_div, div_pow, mul_pow, h16]
      field_simp [hcR.ne', hℓ.ne', hM₁_r.ne']
    set β_m : ℝ := max 1 (β₀ + c₁ * (m : ℝ))
    have hβm_ge1 : 1 ≤ β_m := le_max_left 1 _
    have hβm_pos : 0 < β_m := lt_of_lt_of_le zero_lt_one hβm_ge1
    have hβm_le : β_m ≤ B_sl * ((m + 1 : ℕ) : ℝ) := by
      dsimp [β_m, B_sl]
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1]
      refine max_le ?_ ?_
      · nlinarith [Nat.cast_nonneg (α := ℝ) m]
      · nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hlog_ge1 : 1 ≤ 1 + Real.log β_m := by linarith [Real.log_nonneg hβm_ge1]
    have h8_all : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ (8 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ j ih =>
        push_cast at ih ⊢
        have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
    have h8m : ((m + 1 : ℕ) : ℝ) ≤ (8 : ℝ) ^ m := h8_all m
    have h16_split : (16 : ℝ) ^ m = (2 : ℝ) ^ m * (8 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [hZm_eq]
    have hdiv_ge : (B_sl * ((m + 1 : ℕ) : ℝ))⁻¹ ≤ (1 + Real.log β_m) / β_m := by
      calc (B_sl * ((m + 1 : ℕ) : ℝ))⁻¹
          ≤ β_m⁻¹ := inv_anti₀ hβm_pos hβm_le
        _ = 1 / β_m := (one_div _).symm
        _ ≤ (1 + Real.log β_m) / β_m := div_le_div_of_nonneg_right hlog_ge1 hβm_pos.le
    calc (C_z / B_sl) * (2 : ℝ) ^ m
        = C_z * ((2 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ)) * (B_sl * ((m + 1 : ℕ) : ℝ))⁻¹ := by
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hBsl_pos.ne', hm1_ne]
      _ ≤ C_z * ((2 : ℝ) ^ m * (8 : ℝ) ^ m) * (B_sl * ((m + 1 : ℕ) : ℝ))⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left h8m (pow_nonneg zero_le_two m)
          have h2 := mul_le_mul_of_nonneg_left h1 hCz_pos.le
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C_z * (16 : ℝ) ^ m * (B_sl * ((m + 1 : ℕ) : ℝ))⁻¹ := by rw [← h16_split]
      _ ≤ C_z * (16 : ℝ) ^ m * ((1 + Real.log β_m) / β_m) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by positivity)

end BareWilsonVsRescaledFoils

end

end Aperanton.UVBareWilsonSubExpMoments4D
