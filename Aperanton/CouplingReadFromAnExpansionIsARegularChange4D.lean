/-
  Aperanton.CouplingReadFromAnExpansionIsARegularChange4D
  A coupling read from an observable whose expansion in the inverse coupling starts with c/b is a
  regular change of the coupling, so it runs with the same two coefficients; and a box whose
  minimum is isolated has no growth of its box test with the coupling.
-/
import Aperanton.TwoLoopStepLawUnderARegularChangeOfCoupling4D
import Aperanton.BoxTestGrowthAtFixedSizeFromTheConstantModes4D

set_option linter.style.header false

/-!
# A coupling read from an expansion is a regular change

Let `O` be an observable of one box with `O b = c (1 / b + p / b ^ 2 + s / b ^ 3)` up to
`K / b ^ 4` for large couplings `b`, with `c > 0`. The coupling read from it is `c / O b`.

* `regular_change_of_inverse_expansion`: for all large `b`,
  `|c / O b - b - (-p) - (p ^ 2 - s) / b| ≤ K' / b ^ 2`. The read
  coupling is a regular change of `b` in the sense of root 1088, with `c₀ = -p`, `a₁ = p ^ 2 - s`.
* `exists_unique_lambda_and_hasymp_of_inverse_expansion`: along a schedule that obeys the two-loop
  step law up to a summable error, the read coupling `c / O (β_lat m)` diverges and has a unique
  scale `Λ > 0` for the two-loop asymptotic law with the coefficients `11 / (24 π²)` and `51 / 121`.
* `boxTest_tendsto_of_no_constant_modes`: if the full box has exactly twice the modes of the half
  box that are not constant (`mf = 2 mh`: the minimum of the action is isolated, there is no flat
  direction), the box test has a finite limit at fixed size: no power of the coupling appears.

The expansion of the box test on a box with an isolated minimum is therefore a series in `1 / b`
without a logarithm, and every coupling read from such a series is a regular change of `b`.
-/

namespace Aperanton.CouplingReadFromAnExpansionIsARegularChange4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
open Aperanton.TwoLoopStepLawUnderARegularChangeOfCoupling4D
open Aperanton.BoxTestGrowthAtFixedSizeFromTheConstantModes4D

/-- the observable is at least half its leading term -/
theorem obs_ge {c p s K g u : ℝ} (hc : 0 < c) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hu : |u| ≤ K * g ^ 4) (hS : (c * |p| + c * |s| + K) * g ≤ c / 2) :
    c * g / 2 ≤ c * g + c * p * g ^ 2 + c * s * g ^ 3 + u := by
  have hK : 0 ≤ K * g ^ 4 := le_trans (abs_nonneg u) hu
  have hg3 : g ^ 3 ≤ g ^ 2 := pow_le_pow_of_le_one hg0.le hg1 (by norm_num)
  have hg4 : g ^ 4 ≤ g ^ 2 := pow_le_pow_of_le_one hg0.le hg1 (by norm_num)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := sq_nonneg g
  have t1 : |c * p * g ^ 2| = c * |p| * g ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hg2]
  have t2 : |c * s * g ^ 3| ≤ c * |s| * g ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g ^ 3)]
    exact mul_le_mul_of_nonneg_left hg3 (by positivity)
  have hK0 : 0 ≤ K := by
    have h4 : (0 : ℝ) < g ^ 4 := by positivity
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact hK) h4
  have t3 : |u| ≤ K * g ^ 2 := le_trans hu (mul_le_mul_of_nonneg_left hg4 hK0)
  have h := abs_add_three (c * p * g ^ 2) (c * s * g ^ 3) u
  have hlow := neg_abs_le (c * p * g ^ 2 + c * s * g ^ 3 + u)
  have hSg : (c * |p| + c * |s| + K) * g ^ 2 ≤ c / 2 * g := by
    have := mul_le_mul_of_nonneg_right hS hg0.le
    calc (c * |p| + c * |s| + K) * g ^ 2 = (c * |p| + c * |s| + K) * g * g := by ring
      _ ≤ c / 2 * g := this
  have e : (c * |p| + c * |s| + K) * g ^ 2 =
      c * |p| * g ^ 2 + c * |s| * g ^ 2 + K * g ^ 2 := by ring
  linarith

/-- the numerator of the difference is of the fourth order -/
theorem num_le {c p s K g u : ℝ} (hK : 0 ≤ K) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hu : |u| ≤ K * g ^ 4) :
    |c * (p ^ 3 - 2 * p * s) * g ^ 4 + c * s * (p ^ 2 - s) * g ^ 5 +
        u * (1 - p * g + (p ^ 2 - s) * g ^ 2)| ≤
      (|c * (p ^ 3 - 2 * p * s)| + |c * s * (p ^ 2 - s)| + K * (1 + |p| + |p ^ 2 - s|)) *
        g ^ 4 := by
  have hg4 : (0 : ℝ) ≤ g ^ 4 := by positivity
  have hg5 : g ^ 5 ≤ g ^ 4 := pow_le_pow_of_le_one hg0.le hg1 (by norm_num)
  have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg0.le hg1
  have t1 : |c * (p ^ 3 - 2 * p * s) * g ^ 4| = |c * (p ^ 3 - 2 * p * s)| * g ^ 4 := by
    rw [abs_mul, abs_of_nonneg hg4]
  have t2 : |c * s * (p ^ 2 - s) * g ^ 5| ≤ |c * s * (p ^ 2 - s)| * g ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g ^ 5)]
    exact mul_le_mul_of_nonneg_left hg5 (abs_nonneg _)
  have t3 : |1 - p * g + (p ^ 2 - s) * g ^ 2| ≤ 1 + |p| + |p ^ 2 - s| := by
    have h1 := abs_sub (1 : ℝ) (p * g)
    have h2 := abs_add_le (1 - p * g) ((p ^ 2 - s) * g ^ 2)
    have h3 : |p * g| ≤ |p| := by
      rw [abs_mul, abs_of_pos hg0]
      exact mul_le_of_le_one_right (abs_nonneg _) hg1
    have h4 : |(p ^ 2 - s) * g ^ 2| ≤ |p ^ 2 - s| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
      exact mul_le_of_le_one_right (abs_nonneg _) hg2
    have h5 : |(1 : ℝ)| = 1 := abs_one
    linarith
  have t4 : |u * (1 - p * g + (p ^ 2 - s) * g ^ 2)| ≤ K * g ^ 4 * (1 + |p| + |p ^ 2 - s|) := by
    rw [abs_mul]
    exact mul_le_mul hu t3 (abs_nonneg _) (mul_nonneg hK hg4)
  have h := abs_add_three (c * (p ^ 3 - 2 * p * s) * g ^ 4) (c * s * (p ^ 2 - s) * g ^ 5)
    (u * (1 - p * g + (p ^ 2 - s) * g ^ 2))
  have e : (|c * (p ^ 3 - 2 * p * s)| + |c * s * (p ^ 2 - s)| + K * (1 + |p| + |p ^ 2 - s|)) *
      g ^ 4 =
      |c * (p ^ 3 - 2 * p * s)| * g ^ 4 + |c * s * (p ^ 2 - s)| * g ^ 4 +
        K * g ^ 4 * (1 + |p| + |p ^ 2 - s|) := by ring
  linarith

/-- the exact identity for the difference of the read coupling and its expansion -/
theorem key_identity {Ob b g c p s : ℝ} (hOb : Ob ≠ 0) (hbg : b * g = 1) :
    (c / Ob - b - (-p) - (p ^ 2 - s) / b) * (g * Ob) =
      -(c * (p ^ 3 - 2 * p * s) * g ^ 4 + c * s * (p ^ 2 - s) * g ^ 5 +
        (Ob - c * g - c * p * g ^ 2 - c * s * g ^ 3) * (1 - p * g + (p ^ 2 - s) * g ^ 2)) := by
  have h1 : c / Ob * Ob = c := div_mul_cancel₀ c hOb
  have hb : b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hbg
    exact zero_ne_one hbg
  have h2 : (p ^ 2 - s) / b = (p ^ 2 - s) * g := by
    rw [div_eq_iff hb]
    linear_combination -(p ^ 2 - s) * hbg
  rw [h2]
  linear_combination g * h1 - Ob * hbg

/-- **The read coupling is a regular change.** If `O b = c (1 / b + p / b ^ 2 + s / b ^ 3)` up to
`K / b ^ 4` for `b ≥ b₁` and `c > 0`, then for all large `b` the coupling `c / O b` equals
`b - p + (p ^ 2 - s) / b` up to `K' / b ^ 2`. -/
theorem regular_change_of_inverse_expansion {O : ℝ → ℝ} {c p s K b₁ : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hO : ∀ b : ℝ, b₁ ≤ b → |O b - c * (1 / b + p / b ^ 2 + s / b ^ 3)| ≤ K / b ^ 4) :
    ∃ K' b₀ : ℝ, 0 ≤ K' ∧ ∀ b : ℝ, b₀ ≤ b →
      |c / O b - b - (-p) - (p ^ 2 - s) / b| ≤ K' / b ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = c * |p| + c * |s| + K := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ =
      |c * (p ^ 3 - 2 * p * s)| + |c * s * (p ^ 2 - s)| + K * (1 + |p| + |p ^ 2 - s|) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨2 * C₁ / c, max (max b₁ 1) (2 * S / c), by positivity, fun b hb => ?_⟩
  have hb1 : b₁ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb2 : 1 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hb3 : 2 * S / c ≤ b := le_trans (le_max_right _ _) hb
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb2
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / b := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; positivity
  have hg1 : g ≤ 1 := by rw [hg, div_le_one hbpos]; exact hb2
  have hbg : b * g = 1 := by rw [hg]; exact mul_one_div_cancel hbpos.ne'
  have hSg : (c * |p| + c * |s| + K) * g ≤ c / 2 := by
    rw [← hS, hg, mul_one_div, div_le_iff₀ hbpos]
    rw [div_le_iff₀ hc] at hb3
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = O b - c * g - c * p * g ^ 2 - c * s * g ^ 3 := ⟨_, rfl⟩
  have hu_le : |u| ≤ K * g ^ 4 := by
    have h := hO b hb1
    have e1 : O b - c * (1 / b + p / b ^ 2 + s / b ^ 3) = u := by rw [hu, hg]; ring
    have e2 : K / b ^ 4 = K * g ^ 4 := by rw [hg]; ring
    rw [e1, e2] at h
    exact h
  have hOb : O b = c * g + c * p * g ^ 2 + c * s * g ^ 3 + u := by rw [hu]; ring
  have hOlow : c * g / 2 ≤ O b := by rw [hOb]; exact obs_ge hc hgpos hg1 hu_le hSg
  have hOpos : 0 < O b := lt_of_lt_of_le (by positivity) hOlow
  have key := key_identity (c := c) (p := p) (s := s) hOpos.ne' hbg
  rw [← hu] at key
  have hnum := num_le (c := c) (p := p) (s := s) hK hgpos hg1 hu_le
  rw [← hC₁] at hnum
  have hdenpos : 0 < g * O b := mul_pos hgpos hOpos
  have hden : c * g ^ 2 / 2 ≤ g * O b := by
    calc c * g ^ 2 / 2 = g * (c * g / 2) := by ring
      _ ≤ g * O b := mul_le_mul_of_nonneg_left hOlow hgpos.le
  have habs : |c / O b - b - (-p) - (p ^ 2 - s) / b| * (g * O b) ≤ C₁ * g ^ 4 := by
    rw [← abs_of_pos hdenpos, ← abs_mul, key, abs_neg]
    exact hnum
  have h1 : |c / O b - b - (-p) - (p ^ 2 - s) / b| * (c * g ^ 2 / 2) ≤ C₁ * g ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_left hden (abs_nonneg _)) habs
  have h2 : 0 < c * g ^ 2 / 2 := by positivity
  have e3 : 2 * C₁ / c / b ^ 2 = 2 * C₁ / c * g ^ 2 := by rw [hg]; ring
  have e4 : 2 * C₁ / c * g ^ 2 * (c * g ^ 2 / 2) = C₁ * g ^ 4 := by
    have hcne : c ≠ 0 := hc.ne'
    field_simp
  rw [e3]
  refine le_of_mul_le_mul_right ?_ h2
  rw [e4]
  exact h1

/-- **The read coupling runs with the same two coefficients.** If the coupling `β_lat` obeys the
two-loop step law up to a summable error and `O b = c (1 / b + p / b ^ 2 + s / b ^ 3)` up to
`K / b ^ 4` with `c > 0`, then the coupling `c / O (β_lat m)` has a finite two-loop invariant,
diverges, and has a unique scale `Λ > 0` for the two-loop asymptotic law. -/
theorem exists_unique_lambda_and_hasymp_of_inverse_expansion
    {G : Type*} [Group G] [TopologicalSpace G] {d_F : ℕ}
    (F : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (β_lat err : ℕ → ℝ)
    (hfloor : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F ≤ β_lat m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |β_lat (m + 1) - β_lat m - faithfulOneLoopSlope F * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / β_lat m| ≤ err m)
    (hsum : Summable err)
    {O : ℝ → ℝ} {c p s K b₁ : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hO : ∀ b : ℝ, b₁ ≤ b → |O b - c * (1 / b + p / b ^ 2 + s / b ^ 3)| ≤ K / b ^ 4) :
    (∃ I_lim : ℝ, Tendsto (twoLoopRGInvariant F fun m => c / O (β_lat m)) atTop (𝓝 I_lim)) ∧
    Tendsto (fun m => c / O (β_lat m)) atTop atTop ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          c / O (β_lat m) / F.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  obtain ⟨K', b₀, hK', hφ⟩ := regular_change_of_inverse_expansion hc hK hO
  exact exists_unique_lambda_and_hasymp_of_regular_change F hℓ hM₀ β_lat err hfloor hstep hsum
    (fun b => c / O b) hK' hφ

/-- **No flat direction, no growth.** If the full box has exactly twice the non-constant modes of
the half box (`mf = 2 mh`), the box test has the finite limit `2 ch - cf` at fixed size. -/
theorem boxTest_tendsto_of_no_constant_modes {logZh logZf : ℝ → ℝ} {mh mf ch cf : ℝ}
    (hiso : mf = 2 * mh)
    (hh : Tendsto (fun β => logZh β + mh / 2 * Real.log β) atTop (𝓝 ch))
    (hf : Tendsto (fun β => logZf β + mf / 2 * Real.log β) atTop (𝓝 cf)) :
    Tendsto (fun β => 2 * logZh β - logZf β) atTop (𝓝 (2 * ch - cf)) := by
  refine Tendsto.congr (fun β => ?_) (boxTest_sub_log_tendsto hh hf)
  rw [hiso]
  ring

end Aperanton.CouplingReadFromAnExpansionIsARegularChange4D
