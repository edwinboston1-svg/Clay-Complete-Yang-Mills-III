/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D

/-!
# The shell row of the sparse event from the loss of the full Wilson law

`endpoint_transfer` telescopes the running energy in the unrestricted law and converts to
the restricted law at the two ends of the chain. The excision error enters at the two ends,
and no energy is divided.

`su2_run_full` and `su2_marked_estimate_full` bound the restricted row and the marked second
moment of the annulus by the cumulative loss of the unrestricted Wilson law, with the mass
`exp (-(4 β + R⁴))` removed by the sparse event.

Field supplied: the cumulative loss of the restricted row asked by `su2_marked_estimate` is
replaced by the cumulative loss of the unrestricted Wilson law.
-/

namespace Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D

set_option autoImplicit false
noncomputable section

/-! ## The full law in the shell balance -/

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

variable {S : Set (Link4D (cube4 M) → G)} {f : (Link4D (cube4 M) → G) → ℝ}

/-- Telescope in the full law and convert at the two ends. No energy is divided. -/
theorem endpoint_transfer (hs : Continuous s) {b : ℕ → ℝ} (hl : ∀ i, 0 < b i) (j : ℕ)
    (hS : IsOpen S) (hp : 0 < prob s (b j) S) (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1)
    (n : ℕ) :
    prob s (b j) S * running s b j S f n ≤
      Real.exp (∑ k ∈ Finset.range n, loss (running s b j Set.univ f) k) *
        (prob s (b j) S * running s b j S f 0 + b j ^ 2 * (4 * prob s (b j) Sᶜ)) +
      b (j - n) ^ 2 * (((2 : ℝ) ^ n) ^ 8 * (4 * prob s (b j) Sᶜ)) := by
  have hv := paid hs hl j (S := (Set.univ : Set (Link4D (cube4 M) → G)))
    MeasurableSet.univ hf.measurable hb n
  have hn := (abs_le.mp (signal_excision hs (b j) (2 ^ n) hS hp hf hb)).1
  have h0 := (abs_le.mp (signal_excision hs (b j) (2 ^ 0) hS hp hf hb)).2
  dsimp only at hv
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Real.exp (∑ k ∈ Finset.range n, loss (running s b j Set.univ f) k) := ⟨_, rfl⟩
  rw [← hE] at hv ⊢
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  unfold running at hv ⊢
  simp only [Nat.sub_zero, pow_zero, Nat.cast_one, one_pow, one_mul] at h0 hv ⊢
  push_cast at hn
  have h2 := mul_le_mul_of_nonneg_left hn (sq_nonneg (b (j - n)))
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h0 (sq_nonneg (b j))) hE0
  linarith only [h2, h4, hv]

end Generic

/-- The running energy of the cube source under the unrestricted Wilson law. -/
abbrev fullRow (M : ℕ) [NeZero M] (b : ℕ → ℝ) (j : ℕ) :=
  running F₂.wilsonPlaq b j (Set.univ : Set (Link4D (box M j) → SU2Group)) (cubeSource M j)

/-- The restricted row is bounded by the cumulative loss of the full Wilson law. The two
corrections come from the two ends of the chain. -/
theorem su2_run_full (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℝ} (hl : ∀ i, 0 < b i) :
    ∀ᶠ j : ℕ in atTop, slope F₂ * j ≤ b j → ∀ R : ℕ,
      2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 → ∀ n : ℕ, 2 ^ n ≤ R →
        row M ε b j R n ≤
          2 * Real.exp (∑ k ∈ Finset.range n, loss (fullRow M b j) k) *
            (32 / Real.exp 1 ^ 2 + (2 * (M : ℝ)) ^ 4) +
          32 * (2 * (M : ℝ)) ^ 4 * (b (j - n) ^ 2 * Real.exp (-(4 * b j))) := by
  filter_upwards [uniform_start M hε, target_mass M hε, weighted_escape F₂ M hε 0]
    with j hst hmass hesc
  intro hj R hR n hn
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hS : IsOpen (targetSet M ε j R) := target_open M ε j R
  have hf := cube_continuous M j
  have hb := cube_bounded M j
  have hp2 : 1 / 2 ≤ prob F₂.wilsonPlaq (b j) (targetSet M ε j R) := hmass (b j) hj R hR
  have hp : 0 < prob F₂.wilsonPlaq (b j) (targetSet M ε j R) :=
    lt_of_lt_of_le (by norm_num) hp2
  have hq : 0 ≤ prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ :=
    escape_nonneg F₂ ε (b j) (2 * R) _
  have hpc := prob_compl hs (b j) hS.measurableSet
  have he' := hesc (b j) hj (2 * R) (2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at he'
  have hh : Real.exp (4 * b j + (R : ℝ) ^ 4) *
      prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ ≤ (2 * (M : ℝ)) ^ 4 :=
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 4 * b j + (R : ℝ) ^ 4 ≤
        2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4 by linarith only [hR])) hq).trans he'
  have h₀ : row M ε b j R 0 ≤ 32 / Real.exp 1 ^ 2 := by
    simpa only [row, running, Nat.sub_zero, pow_zero] using hst (b j) hj R hR
  have hr0 : 0 ≤ row M ε b j R 0 := running_nonneg hs b j hS.measurableSet _ 0
  have hrn : 0 ≤ row M ε b j R n := running_nonneg hs b j hS.measurableSet _ n
  have ht : prob F₂.wilsonPlaq (b j) (targetSet M ε j R) * row M ε b j R n ≤
      Real.exp (∑ k ∈ Finset.range n, loss (fullRow M b j) k) *
        (prob F₂.wilsonPlaq (b j) (targetSet M ε j R) * row M ε b j R 0 +
          b j ^ 2 * (4 * prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ)) +
      b (j - n) ^ 2 * (((2 : ℝ) ^ n) ^ 8 *
        (4 * prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ)) :=
    endpoint_transfer hs hl j hS hp hf hb n
  have hbj : 0 < b j := hl j
  have h4 : 4 * b j ^ 2 ≤ Real.exp (4 * b j + (R : ℝ) ^ 4) := by
    have h1 := Real.add_one_le_exp (2 * b j)
    have h2 : (2 * b j + 1) ^ 2 ≤ Real.exp (2 * b j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.exp (2 * b j) ^ 2 = Real.exp (4 * b j) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h5 : Real.exp (4 * b j) ≤ Real.exp (4 * b j + (R : ℝ) ^ 4) :=
      Real.exp_le_exp.mpr (by linarith only [show (0 : ℝ) ≤ (R : ℝ) ^ 4 by positivity])
    linarith only [h2, h3, h5, hbj]
  have hd : b j ^ 2 * (4 * prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ) ≤
      (2 * (M : ℝ)) ^ 4 := by
    have := mul_le_mul_of_nonneg_right h4 hq
    linarith only [this, hh]
  have hcost := radius_cost hq hh
  have hpow : ((2 : ℝ) ^ n) ^ 8 ≤ (R : ℝ) ^ 8 := by
    have h2 : ((2 : ℝ) ^ n) ≤ R := by exact_mod_cast hn
    exact pow_le_pow_left₀ (by positivity) h2 8
  have he8 : ((2 : ℝ) ^ n) ^ 8 * (4 * prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ) ≤
      16 * (2 * (M : ℝ)) ^ 4 * Real.exp (-(4 * b j)) := by
    have := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hq)
    linarith only [this, hcost]
  have hE0 : 0 ≤ Real.exp (∑ k ∈ Finset.range n, loss (fullRow M b j) k) :=
    (Real.exp_pos _).le
  have hp1 : prob F₂.wilsonPlaq (b j) (targetSet M ε j R) ≤ 1 := by linarith only [hpc, hq]
  have hA : prob F₂.wilsonPlaq (b j) (targetSet M ε j R) * row M ε b j R 0 +
      b j ^ 2 * (4 * prob F₂.wilsonPlaq (b j) (targetSet M ε j R)ᶜ) ≤
      32 / Real.exp 1 ^ 2 + (2 * (M : ℝ)) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hp1 hr0
    linarith only [this, h₀, hd]
  have hB := mul_le_mul_of_nonneg_left hA hE0
  have hC := mul_le_mul_of_nonneg_left he8 (sq_nonneg (b (j - n)))
  have hD := mul_le_mul_of_nonneg_right hp2 hrn
  linarith only [ht, hB, hC, hD]

/-- The marked second moment of the annulus against the cumulative loss of the full Wilson
law. The sparse event stays fixed at `R`, and only the full law is telescoped. -/
theorem su2_marked_estimate_full (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, 2 ^ n ≤ R → R ≤ 2 * 2 ^ n →
      ∀ D : Set (Link4D (box M j) → SU2Group), MeasurableSet D →
        let S := targetSet M ε j R
        b (j - n) ^ 2 * restrictMean (ymExpect4D SU2Group F₂.wilsonPlaq (b j) (box M j))
          S (D.indicator fun U ↦ ((R : ℝ) ^ 4 * |NormalizedSparseWilsonAnnulus4D.retained
            F₂.wilsonPlaq (b j) R S (cubeSource M j) U|) ^ 2) ≤
        256 * (2 * Real.exp (∑ k ∈ Finset.range n, loss (fullRow M b j) k) *
            (32 / Real.exp 1 ^ 2 + (2 * (M : ℝ)) ^ 4) +
          32 * (2 * (M : ℝ)) ^ 4 * (b (j - n) ^ 2 * Real.exp (-(4 * b j)))) := by
  intro b
  have hl (i) : 0 < b i :=
    (mul_pos (slope_pos F₂) (by positivity : 0 < (i : ℝ) + 1)).trans_le (schedule_lower hb hδ i)
  filter_upwards [su2_run_full M hε hl] with j hj
  intro R hR hR' n hn hn' D hD S
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hS := target_open M ε j R
  have hf := cube_continuous M j
  have h := cube_bounded M j
  have hx := (marked_second hs (b j) hR hS hD hf h).trans
    (radial_interpolation hs (b j) hS.measurableSet hf.measurable h hn hn')
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hj (schedule_floor F₂ hb hδ j) R hR' n hn) (by norm_num)

end
end Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D
