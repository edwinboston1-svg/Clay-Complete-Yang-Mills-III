/-
  Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D
  The slope clause of the matching form from the concavity of the logarithm of the box test
  across each step and one value at the cold edge of the window: the increments, the window in
  the step and the band are derived, and no lower bound of the slope is asked.
-/
import Aperanton.LastColdStepRemainderFromASecondOrderBound4D
import Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D

set_option linter.style.header false

/-!
# The slope clause from log-concave steps and the cold edge

Root 1089 derives the slope of the box test on the window from the concavity of its logarithm
across one step, given three facts on the schedule: the window lies inside the step, the increment
is bounded, and the box test stays in a band on the window. In the older chain these facts were
derived from the slope. Here they are derived from the concavity itself.

* `step_bounds_of_logConcave`: a function `B` with `B a = 1/80`, `B b ≥ 1/75`, nondecreasing on
  the nonnegative reals, with `log B` concave on `[a − w, b]`, and a point `x = b − g` with
  `|B x − 1/80| ≤ 3 δ`: then `b − a ≤ D` for any `D ≥ 2 g`, and `|x − a| ≤ 480 δ D / log (16/15)`.
  The chord of `log B` from `a` to `b` rises by `log (16/15)`, so a point whose value is within
  `3 δ` of the bar is at most the fraction `240 δ / log (16/15)` of the way up the step.
* `band_of_logConcave_edge`: with `1/80 − 1/2500 ≤ B (a − w)` and `a + w ≤ b`, the band
  `|B β − 1/80| ≤ 1/2400` holds on the window `|β − a| ≤ w`: to the left by monotonicity, to the
  right because `B β · B (a − w) ≤ B a ^ 2` for a log-concave function.
* `clayComplete4D_of_lastCold_twoLadder_matching_logConcave`: the finish line of the matching form
  with the slope clause replaced by the concavity of the logarithm of the box test on
  `[L m − w, L (m + 1)]` and the cold-edge value `1/80 − 1/2500 ≤ B_m (L m − w)`, and with the
  sign of the one-step coupling derived.
-/

namespace Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D

/-- the rise of the logarithm across the step: from the bar `1/80` to at least `1/75` -/
theorem log_rise {B : ℝ → ℝ} {a b : ℝ} (hBa : B a = 1 / 80) (hBb : 1 / 75 ≤ B b) :
    Real.log (16 / 15) ≤ Real.log (B b) - Real.log (B a) := by
  have h1 : Real.log (1 / 75) ≤ Real.log (B b) := Real.log_le_log (by norm_num) hBb
  have h2 : Real.log (1 / 80) + Real.log (16 / 15) = Real.log (1 / 75) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hBa]
  linarith

/-- the matched point inside the step: it is at most the fraction `240 δ / c` of the way up -/
theorem step_inside {B : ℝ → ℝ} {a b x w D g δ c : ℝ} (hc0 : 0 < c)
    (hcfb : c ≤ Real.log (B b) - Real.log (B a)) (hBa : B a = 1 / 80) (hab : a < b)
    (hw0 : 0 ≤ w) (hx : x = b - g) (hg0 : 0 ≤ g) (hgD : 2 * g ≤ D) (hδ0 : 0 ≤ δ)
    (hδ1 : 480 * δ ≤ c) (hBxpos : 0 < B x) (hBxhi : B x ≤ 1 / 80 + 3 * δ)
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β => Real.log (B β))) (hax : a ≤ x) :
    b - a ≤ D ∧ (x - a) * c ≤ 480 * δ * D := by
  have hba : 0 < b - a := by linarith
  have hD0 : 0 ≤ D := by linarith
  have haS : a ∈ Set.Icc (a - w) b := ⟨by linarith, hab.le⟩
  have hbS : b ∈ Set.Icc (a - w) b := ⟨by linarith, le_rfl⟩
  have hfa : Real.log (B a) = Real.log (1 / 80) := by rw [hBa]
  have ht0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
  have ht1 : (x - a) / (b - a) ≤ 1 := by
    rw [div_le_one hba]
    linarith
  have hxat : x - a = (x - a) / (b - a) * (b - a) := by
    field_simp
  generalize (x - a) / (b - a) = t at ht0 ht1 hxat
  have hcomb : (1 - t) * a + t * b = x := by linarith
  have hcv := hconc.2 haS hbS (by linarith : 0 ≤ 1 - t) ht0 (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul] at hcv
  rw [hcomb, hfa] at hcv
  have hfx : Real.log (B x) ≤ Real.log (1 / 80) + 240 * δ := by
    have h1 : Real.log (B x) ≤ Real.log (1 / 80 + 3 * δ) := Real.log_le_log hBxpos hBxhi
    have h2 : Real.log (1 / 80 + 3 * δ) = Real.log (1 / 80) + Real.log (1 + 240 * δ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 240 * δ)
    linarith
  have hp := mul_le_mul_of_nonneg_left hcfb ht0
  rw [hfa] at hp
  have htc : t * c ≤ 240 * δ := by linarith
  have ht2 : t ≤ 1 / 2 := by
    by_contra h
    rw [not_le] at h
    have := mul_pos (sub_pos.mpr h) hc0
    linarith
  have hbaD : b - a ≤ D := by
    have h1 : b - a = g + t * (b - a) := by linarith
    have h2 := mul_le_mul_of_nonneg_right ht2 hba.le
    linarith
  refine ⟨hbaD, ?_⟩
  rw [hxat]
  have h1 := mul_le_mul htc hbaD hba.le (by positivity : (0 : ℝ) ≤ 240 * δ)
  have h2 := mul_nonneg hδ0 hD0
  have e : t * (b - a) * c = t * c * (b - a) := by ring
  rw [e]
  linarith

/-- the matched point to the cold side of the bar, inside the window -/
theorem step_cold_near {B : ℝ → ℝ} {a b x w D δ c : ℝ}
    (hcfb : c ≤ Real.log (B b) - Real.log (B a)) (hBa : B a = 1 / 80) (hab : a < b)
    (hbaD : b - a ≤ D) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 1 / 7200) (hBxlo : 1 / 80 - 3 * δ ≤ B x)
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β => Real.log (B β)))
    (hxw : a - w ≤ x) (hxa : x < a) :
    (a - x) * c ≤ 480 * δ * D := by
  have hba : 0 < b - a := by linarith
  have hBxpos : 0 < B x := by linarith
  have hxS : x ∈ Set.Icc (a - w) b := ⟨hxw, by linarith⟩
  have hbS : b ∈ Set.Icc (a - w) b := ⟨by linarith, le_rfl⟩
  have hs := hconc.slope_anti_adjacent hxS hbS hxa hab
  have hs' : (Real.log (B b) - Real.log (B a)) * (a - x) ≤
      (Real.log (B a) - Real.log (B x)) * (b - a) :=
    (div_le_div_iff₀ hba (by linarith : (0 : ℝ) < a - x)).mp hs
  have hfax : Real.log (B a) - Real.log (B x) ≤ 480 * δ := by
    rw [hBa, ← Real.log_div (by norm_num) hBxpos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 80) hBxpos)
    have h2 : 1 / 80 / B x - 1 ≤ 480 * δ := by
      rw [sub_le_iff_le_add, div_le_iff₀ hBxpos]
      have h3 := mul_le_mul_of_nonneg_left hBxlo (by positivity : (0 : ℝ) ≤ 480 * δ + 1)
      have h4 := mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ 1 / 480 - δ)
      linarith
    linarith
  have e1 : (a - x) * c = c * (a - x) := by ring
  rw [e1]
  exact le_trans (mul_le_mul_of_nonneg_right hcfb (by linarith : (0 : ℝ) ≤ a - x))
    (le_trans hs' (le_trans (mul_le_mul_of_nonneg_right hfax hba.le)
      (mul_le_mul_of_nonneg_left hbaD (by positivity : (0 : ℝ) ≤ 480 * δ))))

/-- the matched point cannot lie to the cold side of the window -/
theorem step_cold_far_false {B : ℝ → ℝ} {a b x w D δ c : ℝ} (hc0 : 0 < c)
    (hcfb : c ≤ Real.log (B b) - Real.log (B a)) (hBa : B a = 1 / 80) (hab : a < b)
    (hbaD : b - a ≤ D) (hw : 0 < w) (hδ2 : δ ≤ 1 / 7200)
    (hBxlo : 1 / 80 - 3 * δ ≤ B x) (hmono : MonotoneOn B (Set.Ici 0)) (hx0 : 0 ≤ x)
    (haw : 0 ≤ a - w)
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β => Real.log (B β)))
    (hexcl : 240 * δ < 1 - Real.exp (-(w * c / D))) (hxw : x < a - w) : False := by
  have hba : 0 < b - a := by linarith
  have hD : 0 < D := by linarith
  have hawS : a - w ∈ Set.Icc (a - w) b := ⟨le_rfl, by linarith⟩
  have hbS : b ∈ Set.Icc (a - w) b := ⟨by linarith, le_rfl⟩
  have hs := hconc.slope_anti_adjacent hawS hbS (by linarith : a - w < a) hab
  have hBw : B x ≤ B (a - w) := hmono (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr haw) hxw.le
  have hs0 := (div_le_div_iff₀ hba (by linarith : (0 : ℝ) < a - (a - w))).mp hs
  have e : a - (a - w) = w := by ring
  rw [e] at hs0
  have h1 : Real.log (1 / 80 - 3 * δ) ≤ Real.log (B (a - w)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hpos : 0 < 1 - 240 * δ := by linarith
  have h2 : Real.log (1 / 80 - 3 * δ) = Real.log (1 / 80) + Real.log (1 - 240 * δ) := by
    rw [← Real.log_mul (by norm_num) hpos.ne']
    congr 1
    ring
  have h3 : -(w * c / D) < Real.log (1 - 240 * δ) :=
    (Real.lt_log_iff_exp_lt hpos).mpr (by linarith)
  have h4 : Real.log (B a) - Real.log (B (a - w)) < w * c / D := by
    rw [hBa]
    linarith
  have h5 : (Real.log (B a) - Real.log (B (a - w))) * (b - a) < w * c := by
    rcases le_or_gt (Real.log (B a) - Real.log (B (a - w))) 0 with hQ | hQ
    · have h6 := mul_nonpos_of_nonpos_of_nonneg hQ hba.le
      have h7 := mul_pos hw hc0
      linarith
    · have h6 := mul_le_mul_of_nonneg_left hbaD hQ.le
      have h7 := (lt_div_iff₀ hD).mp h4
      linarith
  have h8 := mul_le_mul_of_nonneg_right hcfb hw.le
  have e2 : c * w = w * c := mul_comm c w
  linarith

/-- **The increment and the matched point from the log-concave step.** -/
theorem step_bounds_of_logConcave {B : ℝ → ℝ} {a b x w D g δ : ℝ}
    (hBa : B a = 1 / 80) (hBb : 1 / 75 ≤ B b) (hle : a ≤ b)
    (hx : x = b - g) (hg0 : 0 ≤ g) (hgD : 2 * g ≤ D)
    (hδ0 : 0 ≤ δ) (hBx : |B x - 1 / 80| ≤ 3 * δ)
    (hδ1 : 480 * δ ≤ Real.log (16 / 15))
    (hw : 0 < w) (haw : 0 ≤ a - w) (hx0 : 0 ≤ x)
    (hmono : MonotoneOn B (Set.Ici 0))
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β => Real.log (B β)))
    (hexcl : 240 * δ < 1 - Real.exp (-(w * Real.log (16 / 15) / D))) :
    b - a ≤ D ∧ |x - a| ≤ 480 * δ * D / Real.log (16 / 15) := by
  have hc0 : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
  have hc1 : Real.log (16 / 15) ≤ 1 / 15 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
    linarith
  have hcfb := log_rise hBa hBb
  have hab : a < b := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, hBa] at hBb
      norm_num at hBb
  have hBx' := abs_le.mp hBx
  have hBxlo : 1 / 80 - 3 * δ ≤ B x := by linarith [hBx'.1]
  have hBxhi : B x ≤ 1 / 80 + 3 * δ := by linarith [hBx'.2]
  have hδ2 : δ ≤ 1 / 7200 := by linarith
  have hBxpos : 0 < B x := by linarith
  rcases le_or_gt a x with hax | hxa
  · obtain ⟨h1, h2⟩ := step_inside hc0 hcfb hBa hab hw.le hx hg0 hgD hδ0 hδ1 hBxpos hBxhi hconc hax
    refine ⟨h1, ?_⟩
    rw [abs_of_nonneg (by linarith), le_div_iff₀ hc0]
    exact h2
  · have hbaD : b - a ≤ D := by linarith
    refine ⟨hbaD, ?_⟩
    rw [abs_of_neg (by linarith), le_div_iff₀ hc0]
    rcases le_or_gt (a - w) x with hxw | hxw
    · have h2 := step_cold_near hcfb hBa hab hbaD hδ0 hδ2 hBxlo hconc hxw hxa
      linarith
    · exact (step_cold_far_false hc0 hcfb hBa hab hbaD hw hδ2 hBxlo hmono hx0 haw hconc hexcl
        hxw).elim

/-- **The band from the cold edge.** -/
theorem band_of_logConcave_edge {B : ℝ → ℝ} {a b w : ℝ}
    (hBa : B a = 1 / 80) (hw : 0 < w) (haw : 0 ≤ a - w) (hab : a + w ≤ b)
    (hmono : MonotoneOn B (Set.Ici 0))
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β => Real.log (B β)))
    (hedge : 1 / 80 - 1 / 2500 ≤ B (a - w)) :
    ∀ β, |β - a| ≤ w → |B β - 1 / 80| ≤ 1 / 2400 := by
  intro β hβ
  have hβ' := abs_le.mp hβ
  have ha0 : 0 ≤ a := by linarith
  have hBw_le : B (a - w) ≤ B a :=
    hmono (Set.mem_Ici.mpr haw) (Set.mem_Ici.mpr ha0) (by linarith)
  rcases le_or_gt β a with hβa | hβa
  · have h1 : B (a - w) ≤ B β :=
      hmono (Set.mem_Ici.mpr haw) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have h2 : B β ≤ B a := hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr ha0) hβa
    rw [abs_le]
    constructor <;> linarith
  · have h1 : B a ≤ B β := hmono (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr (by linarith)) hβa.le
    have hawS : a - w ∈ Set.Icc (a - w) b := ⟨le_rfl, by linarith⟩
    have hβS : β ∈ Set.Icc (a - w) b := ⟨by linarith, by linarith⟩
    have hs := hconc.slope_anti_adjacent hawS hβS (by linarith : a - w < a) hβa
    have hBwpos : 0 < B (a - w) := by linarith
    have hBapos : 0 < B a := by rw [hBa]; norm_num
    have hBβpos : 0 < B β := by linarith
    have hs0 := (div_le_div_iff₀ (by linarith : (0 : ℝ) < β - a)
      (by linarith : (0 : ℝ) < a - (a - w))).mp hs
    have e : a - (a - w) = w := by ring
    rw [e] at hs0
    have hQ : 0 ≤ Real.log (B a) - Real.log (B (a - w)) := by
      have := Real.log_le_log hBwpos hBw_le
      linarith
    have h3 : (Real.log (B a) - Real.log (B (a - w))) * (β - a) ≤
        (Real.log (B a) - Real.log (B (a - w))) * w :=
      mul_le_mul_of_nonneg_left (by linarith) hQ
    have h5 := le_of_mul_le_mul_right (le_trans hs0 h3) hw
    have h6 : Real.log (B β * B (a - w)) ≤ Real.log (B a * B a) := by
      rw [Real.log_mul hBβpos.ne' hBwpos.ne', Real.log_mul hBapos.ne' hBapos.ne']
      linarith
    have hprod : B β * B (a - w) ≤ B a * B a :=
      (Real.log_le_log_iff (mul_pos hBβpos hBwpos) (mul_pos hBapos hBapos)).mp h6
    rw [hBa] at hprod h1
    have h7 := mul_le_mul_of_nonneg_left hedge hBβpos.le
    rw [abs_le]
    constructor <;> linarith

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
open Aperanton.LastColdOneStepSignFromTheWindow4D
open Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
open Aperanton.LastColdStepRemainderFromASecondOrderBound4D
open Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D

/-- **The finish line of the matching form, the slope from log-concave steps.** From some `m₀` on:
the logarithm of the box test of the side `2 ^ m * M₀` is concave in the coupling from the cold
edge `L m − w` of the window to the next last cold coupling; the box test at that cold edge is at
least `1/80 − 1/2500`; the box test is nondecreasing on the nonnegative couplings; the one-step
coupling is `S β = β − γ − ν / β + r β` with `|r b| ≤ K / b ^ 2` for `b ≥ β₀`; and the two-ladder
base data hold with a summable oscillation; together with the weld's Layer 2A span and Layer 3B
hypotheses. No lower bound of the slope, no window clause, no sign clause and no summability
along the schedule is asked. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_logConcave
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : K / β₀ ^ 2 ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hβ₀big : 5 / 4 * (faithfulOneLoopSlope F_sc * Real.log 2) +
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 / β₀ ≤ β₀)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hw0 : 0 < w) (hw2 : w ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 2)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hconc : ∀ m, m₀ ≤ m → ConcaveOn ℝ
      (Set.Icc (dyadicLastColdSchedule G L M₀ m - w) (dyadicLastColdSchedule G L M₀ (m + 1)))
      (fun β => Real.log (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))))
    (hedge : ∀ m, m₀ ≤ m → 1 / 80 - 1 / 2500 ≤
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m - w) (2 ^ m * M₀))
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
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
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  set γ : ℝ := faithfulOneLoopSlope F_sc * Real.log 2 with hγdef
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hνdef
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := mul_pos hc₁ hlog2
  have hν : 0 ≤ ν := by rw [hνdef]; exact mul_nonneg (by positivity) hlog2.le
  have hLpos : ∀ m, 0 < Lseq m := fun m =>
    lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos m) hM₀)
  have hLmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  have hK : 0 ≤ K := by
    have h := le_trans (abs_nonneg _) (hr β₀ le_rfl)
    have h3 : 0 < β₀ ^ 2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg h3
    linarith
  have hbar : ∀ m, swapDefect4D G L.carrier.wilsonPlaq (Lseq m) (2 ^ m * M₀) = 1 / 80 :=
    fun m => swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  have hdouble : ∀ m, (1 / 75 : ℝ) ≤
      swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ m * M₀) :=
    fun m => one_div_seventy_five_le_at_next_lastCold L hM₀ m
  have hLβ : ∀ m, m₀ ≤ m → β₀ ≤ Lseq (m + 1) := fun m hm =>
    le_trans hstart (hLmono (Nat.le_succ_of_le hm))
  have hrsmall : ∀ m, m₀ ≤ m → |r (Lseq (m + 1))| ≤ γ / 4 := by
    intro m hm
    have h1 := hr (Lseq (m + 1)) (hLβ m hm)
    have h2 : K / Lseq (m + 1) ^ 2 ≤ K / β₀ ^ 2 :=
      div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ hβ₀.le (hLβ m hm) 2)
    linarith
  set D : ℝ := 5 / 2 * γ + 2 * (ν / β₀) with hDdef
  have hνβ : 0 ≤ ν / β₀ := div_nonneg hν hβ₀.le
  have hD : 0 < D := by rw [hDdef]; linarith
  have hstep : ∀ m, S (Lseq (m + 1)) =
      Lseq (m + 1) - (γ + ν / Lseq (m + 1) - r (Lseq (m + 1))) := by
    intro m
    rw [hS]
    ring
  have hg : ∀ m, m₀ ≤ m → 3 / 4 * γ ≤ γ + ν / Lseq (m + 1) - r (Lseq (m + 1)) ∧
      2 * (γ + ν / Lseq (m + 1) - r (Lseq (m + 1))) ≤ D := by
    intro m hm
    have h1 := abs_le.mp (hrsmall m hm)
    have h2 : 0 ≤ ν / Lseq (m + 1) := div_nonneg hν (hLpos (m + 1)).le
    have h3 : ν / Lseq (m + 1) ≤ ν / β₀ := div_le_div_of_nonneg_left hν hβ₀ (hLβ m hm)
    refine ⟨by linarith, ?_⟩
    rw [hDdef]
    linarith
  have hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (Lseq (m + 1)) := by
    intro m hm
    rw [hstep m]
    have h1 := (hg m hm).2
    have h2 := hLβ m hm
    rw [hDdef] at h1
    linarith
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hBx : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀) - 1 / 80| ≤
        3 * δ m := by
    intro m hm
    have h1 := hmatch m hm
    rw [hbar (m + 1), abs_sub_comm] at h1
    exact h1
  have hc0 : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
  have hexp : 0 < 1 - Real.exp (-(w * Real.log (16 / 15) / D)) := by
    have h1 : 0 < w * Real.log (16 / 15) / D := by positivity
    have h2 : Real.exp (-(w * Real.log (16 / 15) / D)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at h2
    linarith
  have htend := hδs.tendsto_atTop_zero
  have hδlim : ∀ᶠ m in atTop, δ m < Real.log (16 / 15) / 480 ∧
      δ m < (1 - Real.exp (-(w * Real.log (16 / 15) / D))) / 240 ∧
      δ m < γ * Real.log (16 / 15) / (4 * 480 * D) :=
    (htend.eventually (eventually_lt_nhds (by positivity))).and
      ((htend.eventually (eventually_lt_nhds (div_pos hexp (by norm_num)))).and
        (htend.eventually (eventually_lt_nhds (by positivity))))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hδlim
  set m₅ := max m₀ m₁ with hm₅
  have key : ∀ m, m₅ ≤ m →
      Lseq (m + 1) - Lseq m ≤ D ∧ Lseq m + w ≤ Lseq (m + 1) := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    obtain ⟨hd1, hd2, hd3⟩ := hm₁ m (le_trans (le_max_right _ _) hm)
    have hwL : w ≤ Lseq m := le_trans hw (hLmono hm0)
    obtain ⟨hgl, hgD⟩ := hg m hm0
    obtain ⟨hinc, hxa⟩ := step_bounds_of_logConcave
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
      (a := Lseq m) (b := Lseq (m + 1)) (x := S (Lseq (m + 1))) (w := w) (D := D)
      (g := γ + ν / Lseq (m + 1) - r (Lseq (m + 1))) (δ := δ m)
      (hbar m) (hdouble m) (hLmono (Nat.le_succ m)) (hstep m) (by linarith) hgD
      (hδ0 m) (hBx m hm0) (by linarith) hw0 (by linarith) (hSnn m hm0) (hmono m hm0)
      (hconc m hm0) (by linarith)
    refine ⟨hinc, ?_⟩
    have hxa' : |S (Lseq (m + 1)) - Lseq m| ≤ γ / 4 := by
      refine le_trans hxa ?_
      rw [div_le_iff₀ hc0]
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * 480 * D)).mp hd3
      linarith
    have h1 := abs_le.mp hxa'
    have h2 := hstep m
    linarith
  have hκ : 0 < 29 / 2400 * (Real.log (32 / 31) / (D + w)) :=
    mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) (by linarith))
  have hslope : ∀ m, m₅ ≤ m → ∀ β β',
      |β - Lseq m| ≤ w → |β' - Lseq m| ≤ w →
      29 / 2400 * (Real.log (32 / 31) / (D + w)) * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)| := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    obtain ⟨hinc, hab⟩ := key m hm
    have hwL : w ≤ Lseq m := le_trans hw (hLmono hm0)
    exact lipschitz_below_of_logConcave_step
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw0.le (hbar m)
      (hdouble m) hab hinc
      (band_of_logConcave_edge (hbar m) hw0 (by linarith) hab (hmono m hm0) (hconc m hm0)
        (hedge m hm0))
      (hconc m hm0)
  exact clayComplete4D_of_lastCold_twoLadder_matching_second_order L F_sc hplaq hcR hℓ S r δ m₅
    hκ hδ0 hδs hβ₀ hr (le_trans hstart (hLmono (le_max_left _ _))) hsmall hS hslope hw0
    (fun m hm => hmono m (le_trans (le_max_left _ _) hm))
    (fun m hm => hSnn m (le_trans (le_max_left _ _) hm))
    (le_trans hw (hLmono (le_max_left _ _)))
    (fun m hm => htwo m (le_trans (le_max_left _ _) hm)) (@hlayer2A_span) hlayer3B_cf

end Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D
