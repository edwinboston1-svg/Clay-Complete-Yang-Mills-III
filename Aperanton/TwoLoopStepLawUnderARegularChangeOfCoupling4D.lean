/-
  Aperanton.TwoLoopStepLawUnderARegularChangeOfCoupling4D
  Two couplings related by a regular change of variable share the two coefficients of their
  running: the two-loop step law, with its one-loop step and its ratio 51/121, passes from a
  coupling to every regular function of it, and only the scale Lambda changes.
-/
import Aperanton.LastColdOneStepSignFromTheWindow4D

set_option linter.style.header false

/-!
# The two-loop step law under a regular change of coupling

A change of coupling `φ` is regular when `φ b = b + c₀ + a₁ / b` up to `K / b ^ 2` for all large
`b`. Along a schedule `β m` whose dyadic increments obey the two-loop step law
`β (m + 1) - β m = γ + ν / β m` up to a summable error, the schedule `φ (β m)` obeys the same law
with the same `γ` and the same `ν`, up to another summable error.

* `abs_regular_sub_le`: `|φ b - b| ≤ |c₀| + |a₁| + K` for `b ≥ 1`.
* `regular_change_twoLoop_steps`: the floor and the step law with a summable error pass from
  `β` to `φ ∘ β`. The new error is the old one plus a multiple of `1 / (m + 1) ^ 2`: the shift of
  `ν / β`, the first-order term `a₁ / b` and the remainder each change one step by the order of
  `1 / β ^ 2`, and `β` grows linearly.
* `exists_unique_lambda_and_hasymp_of_regular_change`: with the library's forward two-loop
  theorem, the coupling `φ (β_lat m)` diverges and has a unique scale `Λ > 0` for the two-loop
  asymptotic law with the coefficients `11 / (24 π²)` and `51 / 121`.

This is the statement that a coupling read from another observable of the same theory runs with
the same two coefficients once the first coupling does: the two are related by a regular change
of variable, and the change moves the scale `Λ` only.
-/

namespace Aperanton.TwoLoopStepLawUnderARegularChangeOfCoupling4D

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

/-- a regular change of coupling moves a coupling `b ≥ 1` by at most `|c₀| + |a₁| + K` -/
theorem abs_regular_sub_le {φ : ℝ → ℝ} {c₀ a₁ K b : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b)
    (h : |φ b - b - c₀ - a₁ / b| ≤ K / b ^ 2) : |φ b - b| ≤ |c₀| + |a₁| + K := by
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  have h1 : K / b ^ 2 ≤ K := div_le_self hK (one_le_pow₀ hb)
  have h2 : |a₁ / b| ≤ |a₁| := by
    rw [abs_div, abs_of_pos hb0]
    exact div_le_self (abs_nonneg _) hb
  have h3 : φ b - b = (φ b - b - c₀ - a₁ / b) + c₀ + a₁ / b := by ring
  rw [h3]
  have h4 := abs_add_three (φ b - b - c₀ - a₁ / b) c₀ (a₁ / b)
  linarith

/-- **The step law under a regular change.** If `β` is eventually at least `c₁ > 0` and obeys
`|β (m + 1) - β m - γ - ν / β m| ≤ err m` eventually with `err` summable, `γ > 0`, `ν ≥ 0`, and
`φ b = b + c₀ + a₁ / b` up to `K / b ^ 2` for `b ≥ β₀`, then `φ ∘ β` is eventually at least `c₁`
and obeys the same step law, with the same `γ` and `ν`, up to a summable error. -/
theorem regular_change_twoLoop_steps {γ ν c₁ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hc₁ : 0 < c₁)
    (β err : ℕ → ℝ)
    (hfloor : ∀ᶠ m : ℕ in atTop, c₁ ≤ β m)
    (hstep : ∀ᶠ m : ℕ in atTop, |β (m + 1) - β m - γ - ν / β m| ≤ err m)
    (hsum : Summable err)
    (φ : ℝ → ℝ) {c₀ a₁ K β₀ : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ b : ℝ, β₀ ≤ b → |φ b - b - c₀ - a₁ / b| ≤ K / b ^ 2) :
    ∃ err' : ℕ → ℝ, Summable err' ∧
      (∀ᶠ m : ℕ in atTop, c₁ ≤ φ (β m)) ∧
      ∀ᶠ m : ℕ in atTop, |φ (β (m + 1)) - φ (β m) - γ - ν / φ (β m)| ≤ err' m := by
  have herr0 : ∀ᶠ m : ℕ in atTop, err m < γ / 2 :=
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hγ))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hfloor.and (hstep.and herr0))
  have hfl : ∀ m, m₁ ≤ m → c₁ ≤ β m := fun m hm => (hm₁ m hm).1
  have hst : ∀ m, m₁ ≤ m → |β (m + 1) - β m - γ - ν / β m| ≤ err m := fun m hm => (hm₁ m hm).2.1
  have her : ∀ m, m₁ ≤ m → err m < γ / 2 := fun m hm => (hm₁ m hm).2.2
  have hinc_lo : ∀ m, m₁ ≤ m → γ / 2 ≤ β (m + 1) - β m := by
    intro m hm
    have h1 := (abs_le.mp (hst m hm)).1
    have hb : 0 < β m := lt_of_lt_of_le hc₁ (hfl m hm)
    have h2 : 0 ≤ ν / β m := div_nonneg hν hb.le
    have h3 := her m hm
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = γ + ν / c₁ + γ / 2 := ⟨_, rfl⟩
  have hinc_hi : ∀ m, m₁ ≤ m → β (m + 1) - β m ≤ D := by
    intro m hm
    have h1 := (abs_le.mp (hst m hm)).2
    have h2 : ν / β m ≤ ν / c₁ := div_le_div_of_nonneg_left hν hc₁ (hfl m hm)
    have h3 := her m hm
    rw [hD]
    linarith
  have hpos : 0 < β m₁ := lt_of_lt_of_le hc₁ (hfl m₁ le_rfl)
  have hgrow := linear_growth_of_increments hγ hinc_lo hpos
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = |c₀| + |a₁| + K := ⟨_, rfl⟩
  have hE₀nn : 0 ≤ E₀ := by rw [hE₀]; positivity
  have hc4 : (0 : ℝ) < γ / 4 := by positivity
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp
    (eventually_floor_of_linear_growth (b := max (max β₀ 1) (2 * E₀ + 2 * c₁)) hc4 hgrow)
  -- the facts at one late index
  have hlate : ∀ m, max (2 * m₁ + 1) m₂ ≤ m →
      m₁ ≤ m ∧ γ / 4 * ((m : ℝ) + 1) ≤ β m ∧ β₀ ≤ β m ∧ 1 ≤ β m ∧ 2 * E₀ + 2 * c₁ ≤ β m := by
    intro m hm
    have h1 : 2 * m₁ + 1 ≤ m := le_trans (le_max_left _ _) hm
    have h2 := hm₂ m (le_trans (le_max_right _ _) hm)
    refine ⟨by omega, hgrow m h1, ?_, ?_, le_trans (le_max_right _ _) h2⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h2
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h2
  have hmove : ∀ m, max (2 * m₁ + 1) m₂ ≤ m → |φ (β m) - β m| ≤ E₀ := by
    intro m hm
    obtain ⟨-, -, hb0, hb1, -⟩ := hlate m hm
    rw [hE₀]
    exact abs_regular_sub_le hK hb1 (hφ _ hb0)
  refine ⟨fun m => err m + (|a₁| * D + 2 * K + 2 * ν * E₀) / (γ / 4) ^ 2 *
    (1 / ((m : ℝ) + 1) ^ 2), ?_, ?_, ?_⟩
  · have hsq : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      refine h.congr fun m => ?_
      push_cast
      ring
    exact hsum.add (hsq.mul_left _)
  · refine eventually_atTop.mpr ⟨max (2 * m₁ + 1) m₂, fun m hm => ?_⟩
    obtain ⟨-, -, -, -, hb2⟩ := hlate m hm
    have h1 := (abs_le.mp (hmove m hm)).1
    linarith
  · refine eventually_atTop.mpr ⟨max (2 * m₁ + 1) m₂, fun m hm => ?_⟩
    have hm' : max (2 * m₁ + 1) m₂ ≤ m + 1 := le_trans hm (Nat.le_succ m)
    obtain ⟨hm1, hq, hb0, hb1, hb2⟩ := hlate m hm
    obtain ⟨-, -, hb0', hb1', -⟩ := hlate (m + 1) hm'
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = β m := ⟨_, rfl⟩
    obtain ⟨b', hb'def⟩ : ∃ b' : ℝ, b' = β (m + 1) := ⟨_, rfl⟩
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = γ / 4 * ((m : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hbdef] at hq hb0 hb1 hb2
    rw [← hb'def] at hb0' hb1'
    rw [← hqdef] at hq
    have hmv := hmove m hm
    have hst1 := hst m hm1
    have hlo := hinc_lo m hm1
    have hhi := hinc_hi m hm1
    have hρ := hφ b (by rw [hbdef]; rw [hbdef] at hb0; exact hb0)
    have hρ' := hφ b' (by rw [hb'def]; rw [hb'def] at hb0'; exact hb0')
    rw [← hbdef] at hmv hst1 hlo hhi
    rw [← hb'def] at hst1 hlo hhi
    rw [← hbdef, ← hb'def]
    have hqpos : 0 < q := by rw [hqdef]; positivity
    have hbpos : 0 < b := lt_of_lt_of_le hqpos hq
    have hbb' : b ≤ b' := by linarith
    have hb'pos : 0 < b' := lt_of_lt_of_le hbpos hbb'
    have hqb' : q ≤ b' := le_trans hq hbb'
    have hφlo : b / 2 ≤ φ b := by
      have h1 := (abs_le.mp hmv).1
      linarith
    have hφpos : 0 < φ b := lt_of_lt_of_le (half_pos hbpos) hφlo
    have hq2 : 0 < q ^ 2 := by positivity
    -- the four parts of the step of `φ ∘ β`
    have hT2 : |a₁ / b' - a₁ / b| ≤ |a₁| * D / q ^ 2 := by
      have e : a₁ / b' - a₁ / b = a₁ * (b - b') / (b * b') := by
        field_simp
      rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hbpos hb'pos)]
      have hnum : |a₁| * |b - b'| ≤ |a₁| * D := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact hhi
      have hden : q ^ 2 ≤ b * b' := by nlinarith
      exact div_le_div₀ (le_trans (by positivity) hnum) hnum hq2 hden
    have hT3 : |(φ b' - b' - c₀ - a₁ / b') - (φ b - b - c₀ - a₁ / b)| ≤ 2 * K / q ^ 2 := by
      have h1 : K / b' ^ 2 ≤ K / q ^ 2 :=
        div_le_div_of_nonneg_left hK hq2 (pow_le_pow_left₀ hqpos.le hqb' 2)
      have h2 : K / b ^ 2 ≤ K / q ^ 2 :=
        div_le_div_of_nonneg_left hK hq2 (pow_le_pow_left₀ hqpos.le hq 2)
      have h3 := abs_sub (φ b' - b' - c₀ - a₁ / b') (φ b - b - c₀ - a₁ / b)
      have h4 : 2 * K / q ^ 2 = K / q ^ 2 + K / q ^ 2 := by ring
      linarith
    have hT4 : |ν / b - ν / φ b| ≤ 2 * ν * E₀ / q ^ 2 := by
      have e : ν / b - ν / φ b = ν * (φ b - b) / (b * φ b) := by
        field_simp
      rw [e, abs_div, abs_mul, abs_of_nonneg hν, abs_of_pos (mul_pos hbpos hφpos)]
      have hnum : ν * |φ b - b| ≤ ν * E₀ := mul_le_mul_of_nonneg_left hmv hν
      have hden : q ^ 2 / 2 ≤ b * φ b := by nlinarith
      have h1 := div_le_div₀ (mul_nonneg hν hE₀nn) hnum (half_pos hq2) hden
      have h2 : ν * E₀ / (q ^ 2 / 2) = 2 * ν * E₀ / q ^ 2 := by
        field_simp
      linarith
    have hsplit : φ b' - φ b - γ - ν / φ b =
        (b' - b - γ - ν / b) + (a₁ / b' - a₁ / b) +
          ((φ b' - b' - c₀ - a₁ / b') - (φ b - b - c₀ - a₁ / b)) + (ν / b - ν / φ b) := by
      ring
    have htri : |φ b' - φ b - γ - ν / φ b| ≤
        |b' - b - γ - ν / b| + |a₁ / b' - a₁ / b| +
          |(φ b' - b' - c₀ - a₁ / b') - (φ b - b - c₀ - a₁ / b)| + |ν / b - ν / φ b| := by
      rw [hsplit]
      have h1 := abs_add_three (b' - b - γ - ν / b) (a₁ / b' - a₁ / b)
        ((φ b' - b' - c₀ - a₁ / b') - (φ b - b - c₀ - a₁ / b))
      have h2 := abs_add_le ((b' - b - γ - ν / b) + (a₁ / b' - a₁ / b) +
        ((φ b' - b' - c₀ - a₁ / b') - (φ b - b - c₀ - a₁ / b))) (ν / b - ν / φ b)
      linarith
    have hsum4 : (|a₁| * D + 2 * K + 2 * ν * E₀) / (γ / 4) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) =
        |a₁| * D / q ^ 2 + 2 * K / q ^ 2 + 2 * ν * E₀ / q ^ 2 := by
      rw [hqdef]
      field_simp
    change |φ b' - φ b - γ - ν / φ b| ≤ err m + (|a₁| * D + 2 * K + 2 * ν * E₀) / (γ / 4) ^ 2 *
      (1 / ((m : ℝ) + 1) ^ 2)
    rw [hsum4]
    linarith

/-- **The two-loop law under a regular change of coupling.** If the coupling `β_lat` is eventually
at least the one-loop slope and obeys the two-loop step law up to a summable error, and
`φ b = b + c₀ + a₁ / b` up to `K / b ^ 2` for all large `b`, then the coupling `φ (β_lat m)` has
a finite two-loop invariant, diverges, and has a unique scale `Λ > 0` for the two-loop asymptotic
law with the same coefficients `11 / (24 π²)` and `51 / 121`. -/
theorem exists_unique_lambda_and_hasymp_of_regular_change
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (β_lat err : ℕ → ℝ)
    (hfloor : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F ≤ β_lat m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |β_lat (m + 1) - β_lat m - faithfulOneLoopSlope F * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / β_lat m| ≤ err m)
    (hsum : Summable err)
    (φ : ℝ → ℝ) {c₀ a₁ K β₀ : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ b : ℝ, β₀ ≤ b → |φ b - b - c₀ - a₁ / b| ≤ K / b ^ 2) :
    (∃ I_lim : ℝ, Tendsto (twoLoopRGInvariant F fun m => φ (β_lat m)) atTop (𝓝 I_lim)) ∧
    Tendsto (fun m => φ (β_lat m)) atTop atTop ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          φ (β_lat m) / F.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨err', hs', hf', hst'⟩ := regular_change_twoLoop_steps (mul_pos hc₁ hlog2)
    (mul_nonneg (by positivity) hlog2.le) hc₁ β_lat err hfloor hstep hsum φ hK hφ
  exact exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps F hℓ hM₀
    (fun m => φ (β_lat m)) err' hf' hst' hs'

end Aperanton.TwoLoopStepLawUnderARegularChangeOfCoupling4D
