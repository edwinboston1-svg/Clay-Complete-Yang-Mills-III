/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.OneRungNestedSetsClassTower4D

/-!
# The ratio of a mean over a set of links from its ratio under a cutoff and the cost of the cutoff

Namespace
`Aperanton.RatioOfAMeanOverASetOfLinksFromItsRatioUnderACutoffAndTheCostOfTheCutoff4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The mean over a set of links at a general fine weight `stepSetCondExpectW` (root 2591), a
quotient of two one-rung integrals `stepSetIntegral` at the coupling zero (root 902), with the
sum, the constant factor and the order of those integrals on bounded measurable functions
(root 914).

## What it proves

1. `stepSetCondExpectW_of_cutoff_ratio_and_cost`: THE MEAN WITH NO CUTOFF FROM THE RATIO UNDER
   A CUTOFF AND THE COST OF THE CUTOFF. For a bounded measurable fine weight `Wf ≥ 0` with a
   positive one-rung integral at the configuration, a measurable pickup `F` with
   `0 < lo ≤ F ≤ hi`, a measurable cutoff `0 ≤ χ ≤ 1`, a constant `C > 0` and a number
   `μ₀ ≥ lo`: if `E [F χ] ≤ C μ₀ E [χ]`, `μ₀ E [χ] ≤ C E [F χ]` and `1 - p ≤ E [χ]` at the
   configuration, then `μ₀ (1 - p) ≤ C E [F]` and `E [F] ≤ (C + (hi / lo) p) μ₀`.
2. `stepSetCondExpectW_two_sided_of_cutoff_ratio_and_cost`: THE TWO-SIDED FORM. With the
   hypotheses of 1 and a number `ε` with `exp (-ε) C ≤ 1 - p` and `C + (hi / lo) p ≤ exp ε`:
   `exp (-ε) μ₀ ≤ E [F]` and `E [F] ≤ exp ε μ₀`.

## From which hypotheses

Every compact group with its Haar measure, every continuous `s`, every sharpness, every set of
links, coarse field and configuration. The ratio under the cutoff and the cost of the cutoff
are hypotheses, at the one configuration of the statement.

## The row in the library

Root 2599 holds the ratio under the cutoff of a clean annulus at a general fine weight
(`annulus_stepSetCondExpectW_two_sided`), with the constant `exp (4 blockRatioOsc + 4 ε)` and
`μ₀` the quotient of two one-rung integrals at a reference configuration. For Wilson's weight
root 1696 holds the cost of the cutoff of a selected annulus (`annular_cost`).

## The constants at the values the hypotheses force

With `C = exp δ`, a pickup with `hi / lo = exp (2 K)` and a cost `p ≤ 1 / 2`: the two
conditions on `ε` hold for `ε = δ + 2 p + exp (2 K) p`, since `1 - p ≥ exp (-2 p)` and
`exp δ + exp (2 K) p ≤ exp (δ + exp (2 K) p)`.

## The controls

At `p = 0` and `C = 1` the statement reads `μ₀ ≤ E [F]` and `E [F] ≤ μ₀`. For a constant
pickup `F = lo = hi = μ₀` and `C = 1` it reads `μ₀ (1 - p) ≤ μ₀` and `μ₀ ≤ (1 + p) μ₀`.

## The field it works towards

The four-point ratio of the weight of a level across the inner block of an annulus from the
two-sided ratio of the mean of a quotient of two kernels at the weight of the level above,
with no cutoff and at every configuration; and through it the hypothesis of root 2599 on the
responses of the chart potential to a change of the hole, for the covariances `levelCov` of
the levels below the top (root 2589) and the first clause of `CoverAnnulusOrdersLayer2AHyp`
(root 2371).

## Domain of the theorems

Every compact group, every pair of lattices of a block step, every bounded measurable weight
that is nonnegative, every measurable pickup between two positive bounds, every measurable
cutoff with values between zero and one.
-/

set_option autoImplicit false

namespace Aperanton.RatioOfAMeanOverASetOfLinksFromItsRatioUnderACutoffAndTheCostOfTheCutoff4D

noncomputable section

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D

open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D (stepSetIntegral_add stepSetIntegral_const_mul
  stepSetIntegral_mono)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div)

/-- **(1) `stepSetCondExpectW_of_cutoff_ratio_and_cost`.** THE MEAN WITH NO CUTOFF FROM THE
    RATIO UNDER A CUTOFF AND THE COST OF THE CUTOFF: if `E [F χ] ≤ C μ₀ E [χ]`,
    `μ₀ E [χ] ≤ C E [F χ]` and `1 - p ≤ E [χ]`, for a pickup `lo ≤ F ≤ hi` with `0 < lo ≤ μ₀`,
    then `μ₀ (1 - p) ≤ C E [F]` and `E [F] ≤ (C + (hi / lo) p) μ₀`. -/
theorem stepSetCondExpectW_of_cutoff_ratio_and_cost
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {Wf F χ : (Link4D Nf → G) → ℝ}
    (hW_m : Measurable Wf) (hF_m : Measurable F) (hχ_m : Measurable χ)
    {BW : ℝ} (hW_b : ∀ U, |Wf U| ≤ BW) (hW0 : ∀ U : Link4D Nf → G, 0 ≤ Wf U)
    {lo hi : ℝ} (hlo : 0 < lo) (hFlo : ∀ U : Link4D Nf → G, lo ≤ F U)
    (hFhi : ∀ U : Link4D Nf → G, F U ≤ hi)
    (hχ : ∀ U : Link4D Nf → G, 0 ≤ χ U ∧ χ U ≤ 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hD : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S Wf Vc U)
    {C μ₀ p : ℝ} (hC : 0 < C) (hμ : lo ≤ μ₀)
    (h1 : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U ≤
      C * μ₀ * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U)
    (h2 : μ₀ * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U ≤
      C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U)
    (hcost : 1 - p ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U) :
    μ₀ * (1 - p) ≤ C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U ≤
        (C + hi / lo * p) * μ₀ := by
  have hhi0 : 0 < hi := lt_of_lt_of_le hlo ((hFlo U).trans (hFhi U))
  have hμ0 : 0 < μ₀ := lt_of_lt_of_le hlo hμ
  -- the measurability and the bounds of the six integrands
  have h1χ0 : ∀ U' : Link4D Nf → G, 0 ≤ 1 - χ U' := fun U' ↦ by linarith [(hχ U').2]
  have hF0 : ∀ U' : Link4D Nf → G, 0 ≤ F U' := fun U' ↦ hlo.le.trans (hFlo U')
  have hFb : ∀ U' : Link4D Nf → G, |F U'| ≤ hi := fun U' ↦
    abs_le.mpr ⟨by linarith [hF0 U'], hFhi U'⟩
  have hχb : ∀ U' : Link4D Nf → G, |χ U'| ≤ 1 := fun U' ↦
    abs_le.mpr ⟨by linarith [(hχ U').1], (hχ U').2⟩
  have h1χb : ∀ U' : Link4D Nf → G, |1 - χ U'| ≤ 1 := fun U' ↦
    abs_le.mpr ⟨by linarith [h1χ0 U'], by linarith [(hχ U').1]⟩
  have h1χ_m : Measurable (fun U' : Link4D Nf → G ↦ 1 - χ U') := measurable_const.sub hχ_m
  have hWg_b : ∀ (g : (Link4D Nf → G) → ℝ) (B : ℝ), (∀ U', |g U'| ≤ B) →
      ∀ U' : Link4D Nf → G, |Wf U' * g U'| ≤ |BW| * |B| := fun g B hg U' ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hW_b U').trans (le_abs_self BW)) ((hg U').trans (le_abs_self B))
      (abs_nonneg _) (abs_nonneg _)
  have hWχ_m : Measurable (fun U' : Link4D Nf → G ↦ Wf U' * χ U') := hW_m.mul hχ_m
  have hW1χ_m : Measurable (fun U' : Link4D Nf → G ↦ Wf U' * (1 - χ U')) := hW_m.mul h1χ_m
  have hFχ_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * χ U') := hF_m.mul hχ_m
  have hF1χ_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * (1 - χ U')) := hF_m.mul h1χ_m
  have hFχ_b : ∀ U' : Link4D Nf → G, |F U' * χ U'| ≤ hi * 1 := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hFb U') (hχb U') (abs_nonneg _) hhi0.le
  have hF1χ_b : ∀ U' : Link4D Nf → G, |F U' * (1 - χ U')| ≤ hi * 1 := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hFb U') (h1χb U') (abs_nonneg _) hhi0.le
  have hWFχ_m : Measurable (fun U' : Link4D Nf → G ↦ Wf U' * (F U' * χ U')) :=
    hW_m.mul hFχ_m
  have hWF1χ_m : Measurable (fun U' : Link4D Nf → G ↦ Wf U' * (F U' * (1 - χ U'))) :=
    hW_m.mul hF1χ_m
  have hhiW_m : Measurable (fun U' : Link4D Nf → G ↦ hi * (Wf U' * (1 - χ U'))) :=
    measurable_const.mul hW1χ_m
  have hhiW_b : ∀ U' : Link4D Nf → G, |hi * (Wf U' * (1 - χ U'))| ≤ hi * (|BW| * |1|) :=
    fun U' ↦ by
      rw [abs_mul, abs_of_pos hhi0]
      exact mul_le_mul_of_nonneg_left (hWg_b _ 1 h1χb U') hhi0.le
  -- a one-rung integral of a nonnegative function is nonnegative
  have hint0 : ∀ g : (Link4D Nf → G) → ℝ, (∀ U', 0 ≤ g U') →
      0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S g Vc U := fun g hg ↦ by
    unfold stepSetIntegral
    exact integral_nonneg fun u ↦ mul_nonneg
      (mul_nonneg (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos s 0 _).le)
      (hg _)
  -- the six one-rung integrals
  obtain ⟨D, hDdef⟩ : ∃ x : ℝ,
      x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S Wf Vc U := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
      (fun U' ↦ Wf U' * χ U') Vc U := ⟨_, rfl⟩
  obtain ⟨X', hX'def⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
      (fun U' ↦ Wf U' * (1 - χ U')) Vc U := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
      (fun U' ↦ Wf U' * F U') Vc U := ⟨_, rfl⟩
  obtain ⟨Nχ, hNχdef⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
      (fun U' ↦ Wf U' * (F U' * χ U')) Vc U := ⟨_, rfl⟩
  obtain ⟨Nr, hNrdef⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
      (fun U' ↦ Wf U' * (F U' * (1 - χ U'))) Vc U := ⟨_, rfl⟩
  have hD' : 0 < D := by rw [hDdef]; exact hD
  have hsplitD : D = X + X' := by
    rw [hDdef, hXdef, hX'def]
    have hadd := stepSetIntegral_add G (Nf := Nf) (Nc := Nc) hs a 0 S hWχ_m hW1χ_m
      (hWg_b _ 1 hχb) (hWg_b _ 1 h1χb) Vc U
    have hfun : Wf = fun U' : Link4D Nf → G ↦ Wf U' * χ U' + Wf U' * (1 - χ U') :=
      funext fun U' ↦ by ring
    exact (congrArg (fun f : (Link4D Nf → G) → ℝ ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S f Vc U) hfun).trans hadd
  have hsplitN : N = Nχ + Nr := by
    rw [hNdef, hNχdef, hNrdef]
    have hadd := stepSetIntegral_add G (Nf := Nf) (Nc := Nc) hs a 0 S hWFχ_m hWF1χ_m
      (hWg_b _ (hi * 1) hFχ_b) (hWg_b _ (hi * 1) hF1χ_b) Vc U
    have hfun : (fun U' : Link4D Nf → G ↦ Wf U' * F U') =
        fun U' ↦ Wf U' * (F U' * χ U') + Wf U' * (F U' * (1 - χ U')) :=
      funext fun U' ↦ by ring
    exact (congrArg (fun f : (Link4D Nf → G) → ℝ ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S f Vc U) hfun).trans hadd
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact hint0 _ fun U' ↦ mul_nonneg (hW0 U') (hχ U').1
  have hX'0 : 0 ≤ X' := by
    rw [hX'def]
    exact hint0 _ fun U' ↦ mul_nonneg (hW0 U') (h1χ0 U')
  have hNr0 : 0 ≤ Nr := by
    rw [hNrdef]
    exact hint0 _ fun U' ↦ mul_nonneg (hW0 U') (mul_nonneg (hF0 U') (h1χ0 U'))
  have hNrhi : Nr ≤ hi * X' := by
    rw [hNrdef, hX'def]
    have hle : ∀ U' : Link4D Nf → G,
        Wf U' * (F U' * (1 - χ U')) ≤ hi * (Wf U' * (1 - χ U')) := fun U' ↦ by
      have h3 := mul_le_mul_of_nonneg_left (hFhi U') (mul_nonneg (hW0 U') (h1χ0 U'))
      calc Wf U' * (F U' * (1 - χ U')) = Wf U' * (1 - χ U') * F U' := by ring
        _ ≤ Wf U' * (1 - χ U') * hi := h3
        _ = hi * (Wf U' * (1 - χ U')) := by ring
    have hm := stepSetIntegral_mono G (Nf := Nf) (Nc := Nc) hs a 0 S hWF1χ_m hhiW_m
      (hWg_b _ (hi * 1) hF1χ_b) hhiW_b hle Vc U
    have hc := stepSetIntegral_const_mul G (Nf := Nf) (Nc := Nc) s a 0 S hi
      (fun U' ↦ Wf U' * (1 - χ U')) Vc U
    exact hm.trans (le_of_eq hc)
  -- the three means as quotients
  have eF : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U = N / D := by
    rw [hNdef, hDdef]
    exact stepSetCondExpectW_eq_div G hs a Wf S F Vc U
  have eFχ : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U =
      Nχ / D := by
    rw [hNχdef, hDdef]
    exact stepSetCondExpectW_eq_div G hs a Wf S (fun U' ↦ F U' * χ U') Vc U
  have eχ : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U = X / D := by
    rw [hXdef, hDdef]
    exact stepSetCondExpectW_eq_div G hs a Wf S χ Vc U
  rw [eFχ, eχ] at h1 h2
  rw [eχ] at hcost
  rw [eF]
  -- real numbers from here on
  have hDne : D ≠ 0 := hD'.ne'
  have he1 : X / D ≤ 1 := (div_le_one hD').mpr (by linarith)
  have hNsplit : N / D = Nχ / D + Nr / D := by rw [hsplitN, add_div]
  have ht0 : 0 ≤ Nr / D := div_nonneg hNr0 hD'.le
  have hX'e : X' / D = 1 - X / D := by
    have hX' : X' = D - X := by linarith
    rw [hX', sub_div, div_self hDne]
  have hthi : Nr / D ≤ hi * (1 - X / D) := by
    have h3 := div_le_div_of_nonneg_right hNrhi hD'.le
    rw [mul_div_assoc, hX'e] at h3
    exact h3
  have hp0 : 0 ≤ p := by linarith
  constructor
  · rw [hNsplit]
    have a1 : μ₀ * (1 - p) ≤ μ₀ * (X / D) := mul_le_mul_of_nonneg_left hcost hμ0.le
    have a2 : 0 ≤ C * (Nr / D) := mul_nonneg hC.le ht0
    calc μ₀ * (1 - p) ≤ μ₀ * (X / D) := a1
      _ ≤ C * (Nχ / D) := h2
      _ ≤ C * (Nχ / D) + C * (Nr / D) := le_add_of_nonneg_right a2
      _ = C * (Nχ / D + Nr / D) := by ring
  · rw [hNsplit]
    have b1 : Nχ / D ≤ C * μ₀ :=
      h1.trans (mul_le_of_le_one_right (mul_nonneg hC.le hμ0.le) he1)
    have b2 : Nr / D ≤ hi * p :=
      hthi.trans (mul_le_mul_of_nonneg_left (by linarith) hhi0.le)
    have h3 : hi / lo * p * lo = hi * p := by
      have h4 : hi / lo * p * lo = hi * p * (lo / lo) := by ring
      rw [h4, div_self hlo.ne', mul_one]
    have b3 : hi * p ≤ hi / lo * p * μ₀ := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left hμ (mul_nonneg (div_nonneg hhi0.le hlo.le) hp0)
    calc Nχ / D + Nr / D ≤ C * μ₀ + hi / lo * p * μ₀ := add_le_add b1 (b2.trans b3)
      _ = (C + hi / lo * p) * μ₀ := by ring

/-- **(2) `stepSetCondExpectW_two_sided_of_cutoff_ratio_and_cost`.** THE TWO-SIDED FORM: with
    the hypotheses of (1) and `exp (-ε) C ≤ 1 - p`, `C + (hi / lo) p ≤ exp ε`:
    `exp (-ε) μ₀ ≤ E [F]` and `E [F] ≤ exp ε μ₀`. -/
theorem stepSetCondExpectW_two_sided_of_cutoff_ratio_and_cost
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {Wf F χ : (Link4D Nf → G) → ℝ}
    (hW_m : Measurable Wf) (hF_m : Measurable F) (hχ_m : Measurable χ)
    {BW : ℝ} (hW_b : ∀ U, |Wf U| ≤ BW) (hW0 : ∀ U : Link4D Nf → G, 0 ≤ Wf U)
    {lo hi : ℝ} (hlo : 0 < lo) (hFlo : ∀ U : Link4D Nf → G, lo ≤ F U)
    (hFhi : ∀ U : Link4D Nf → G, F U ≤ hi)
    (hχ : ∀ U : Link4D Nf → G, 0 ≤ χ U ∧ χ U ≤ 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hD : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S Wf Vc U)
    {C μ₀ p ε : ℝ} (hC : 0 < C) (hμ : lo ≤ μ₀)
    (h1 : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U ≤
      C * μ₀ * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U)
    (h2 : μ₀ * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U ≤
      C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U)
    (hcost : 1 - p ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U)
    (hεlo : Real.exp (-ε) * C ≤ 1 - p) (hεhi : C + hi / lo * p ≤ Real.exp ε) :
    Real.exp (-ε) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U ≤ Real.exp ε * μ₀ := by
  have hμ0 : 0 < μ₀ := lt_of_lt_of_le hlo hμ
  obtain ⟨hl, hu⟩ := stepSetCondExpectW_of_cutoff_ratio_and_cost G hs a hW_m hF_m hχ_m hW_b
    hW0 hlo hFlo hFhi hχ S Vc U hD hC hμ h1 h2 hcost
  refine ⟨?_, hu.trans (mul_le_mul_of_nonneg_right hεhi hμ0.le)⟩
  have h3 : C * (Real.exp (-ε) * μ₀) ≤
      C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U :=
    calc C * (Real.exp (-ε) * μ₀) = μ₀ * (Real.exp (-ε) * C) := by ring
      _ ≤ μ₀ * (1 - p) := mul_le_mul_of_nonneg_left hεlo hμ0.le
      _ ≤ C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U := hl
  exact le_of_mul_le_mul_left h3 hC

end

end Aperanton.RatioOfAMeanOverASetOfLinksFromItsRatioUnderACutoffAndTheCostOfTheCutoff4D
