/-
  Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D
  The exit weld of the route to the sixth named statement: LatticeTwoPointMatch of Wilson's own
  two-point function against any radial profile that is close to the two-loop model under the
  two-loop weight gives LatticeTwoPointMatch against the two-loop model, hence
  WilsonTwoLoopTwoPointMatch from a matching against cAFCube / (r^8 u(r)^2) for a coupling profile
  u that tracks the two-loop logarithm; a tool with no hypothesis on the Wilson weight of its own,
  which proves no named statement.
-/
import Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D

set_option linter.style.header false

/-!
THE TWO-LOOP MATCHING OF THE TWO-POINT FUNCTION FROM A PROFILE OF THE COUPLING

WHAT IT BINDS. The library's predicate `LatticeTwoPointMatch` on the site two-point function
`siteCorr` of Wilson's expectation, with the two-loop weight `twoLoopMatchWeight`, the
two-loop logarithm `twoLoopLog` and the two-loop model `twoLoopModelRadial`; the statement
`WilsonTwoLoopTwoPointMatch` on the tori `twoLoopTorusSide` with the spacings
`twoLoopSpacing`, which stands in the place of the sixth named statement of the finish
line; the Euclidean norm `euclidNorm4` of four-vectors.

WHAT IT PROVES.
* `euclidNorm4_add_le`: the triangle inequality of `euclidNorm4`.
* `pairWindow_dist_sandwich`: on the pair window of `LatticeTwoPointMatch` at the distance
  `r` the two points are between `r / 2` and `3 r / 2` apart.
* `twoLoopMatchWeight_le_of_window`: for a ratio `0 ≤ κ ≤ 1 / 2` and `Λ r ≤ exp (-2)` the
  two-loop weight at `r` is at most `2048` times the weight at every `ρ` of that window.
* `latticeTwoPointMatch_of_profile`: FROM `LatticeTwoPointMatch` against ANY function `tp`
  of the distance at the two-loop weight, and the radial limit `weight * |tp - model| → 0`
  at zero: `LatticeTwoPointMatch` against the two-loop model itself.
* `latticeTwoPointMatch_twoLoop_of_tracking`: the same with `tp ρ = c / (ρ ^ 8 * u ρ ^ 2)`
  for a profile `u` of the coupling that tracks the two-loop logarithm within
  `C log log / log`.
* `cAFCube_pos`: the amplitude `cAFCube` of a compact connected simple group is positive.
* `wilsonTwoLoopTwoPointMatch_of_profile`: `WilsonTwoLoopTwoPointMatch` FROM
  `LatticeTwoPointMatch` against `cAFCube / (ρ ^ 8 * u ρ ^ 2)` for such a profile.

FROM WHICH HYPOTHESES. The first three and `cAFCube_pos` take no hypothesis beyond their
standing ones. The others are welds: they take a matching of Wilson's own two-point function
against a profile as a hypothesis and prove no statement on Wilson's measure. They say in
which form a proof of the sixth named statement may end.

THE DOMAIN. Real numbers and four-vectors; compact connected simple groups, every sequence
of sides, spacings, couplings and fields; for the last theorem every base side that is not
zero, every torus exponent and every schedule.
-/

namespace Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D

open Filter
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (euclidNorm4)
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
  (twoLoopMatchWeight_stepCoupling_tendsto_zero)

/-- The triangle inequality of the Euclidean norm of four-vectors. -/
theorem euclidNorm4_add_le (a b : Spacetime4) :
    euclidNorm4 (a + b) ≤ euclidNorm4 a + euclidNorm4 b := by
  have ha : 0 ≤ euclidNormSq4 a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ euclidNormSq4 b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤
      euclidNormSq4 a * euclidNormSq4 b := by
    have hlag : euclidNormSq4 a * euclidNormSq4 b -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
        (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by
      rw [euclidNormSq4_eq, euclidNormSq4_eq]
      ring
    have hnn : 0 ≤ (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
        (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by positivity
    linarith
  have hprod : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤
      Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b) := by
    have hsq_rt : (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) ^ 2 =
        euclidNormSq4 a * euclidNormSq4 b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [← hsq_rt] at hcs
    exact (abs_le_of_sq_le_sq' hcs (by positivity)).2
  unfold euclidNorm4
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (Real.sqrt (euclidNormSq4 a) + Real.sqrt (euclidNormSq4 b)) ^ 2 =
      euclidNormSq4 a + euclidNormSq4 b +
        2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by
    calc (Real.sqrt (euclidNormSq4 a) + Real.sqrt (euclidNormSq4 b)) ^ 2
        = (Real.sqrt (euclidNormSq4 a)) ^ 2 + (Real.sqrt (euclidNormSq4 b)) ^ 2 +
            2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by ring
      _ = euclidNormSq4 a + euclidNormSq4 b +
            2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h2 : euclidNormSq4 (a + b) =
      euclidNormSq4 a + euclidNormSq4 b +
        2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]
    ring
  rw [h1, h2]
  linarith

/-- **The pair window.** On the pair window at the distance `r` (the first point within `δ`
    of the origin, the second within `δ` of `(r, 0, 0, 0)`, with `4 δ ≤ r`) the two points
    are between `r / 2` and `3 r / 2` apart. -/
theorem pairWindow_dist_sandwich {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    {x : SpacetimeN 2}
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    r / 2 ≤ euclidNorm4 (x 0 - x 1) ∧ euclidNorm4 (x 0 - x 1) ≤ 3 / 2 * r := by
  have hu : euclidNorm4 (x 0) ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ.le, hx0⟩
  have hw : euclidNorm4 (x 1 - ![r, 0, 0, 0]) ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ.le, hx1⟩
  have hneg : ∀ v : Spacetime4, euclidNorm4 (-v) = euclidNorm4 v := by
    intro v
    unfold euclidNorm4
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    simp
  have hax : euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r := by
    unfold euclidNorm4
    have hsq : euclidNormSq4 (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
      rw [euclidNormSq4_eq]
      simp
    rw [hsq, Real.sqrt_sq hr.le]
  have ht2 := euclidNorm4_add_le (x 0) (-(x 1 - ![r, 0, 0, 0]))
  rw [hneg] at ht2
  refine ⟨?_, ?_⟩
  · have hdec : (![r, 0, 0, 0] : Spacetime4) =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(x 0 - x 1) := by abel
    have ht1 := euclidNorm4_add_le (x 0 + -(x 1 - ![r, 0, 0, 0])) (-(x 0 - x 1))
    rw [← hdec, hax, hneg] at ht1
    linarith
  · have hdec : x 0 - x 1 =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(![r, 0, 0, 0] : Spacetime4) := by abel
    have ht1 := euclidNorm4_add_le (x 0 + -(x 1 - ![r, 0, 0, 0]))
      (-(![r, 0, 0, 0] : Spacetime4))
    rw [← hdec, hneg, hax] at ht1
    linarith

/-- **The two-loop weight on the pair window.** For a ratio `0 ≤ κ ≤ 1 / 2`, a distance `r`
    with `Λ r ≤ exp (-2)` and every `ρ` between `r / 2` and `3 r / 2`, the two-loop weight
    at `r` is at most `2048` times the weight at `ρ`: the eighth power loses `2 ^ 8` and the
    cube of the two-loop logarithm loses `2 ^ 3`. -/
theorem twoLoopMatchWeight_le_of_window {κ Λ r ρ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hΛ : 0 < Λ) (hr : 0 < r) (hsmall : Λ * r ≤ Real.exp (-2))
    (hlo : r / 2 ≤ ρ) (hhi : ρ ≤ 3 / 2 * r) :
    twoLoopMatchWeight κ Λ r ≤ 2048 * twoLoopMatchWeight κ Λ ρ := by
  have hρ : 0 < ρ := by linarith
  have hΛr : 0 < Λ * r := mul_pos hΛ hr
  have hΛρ : 0 < Λ * ρ := mul_pos hΛ hρ
  have hAeq : Real.log (1 / (Λ * r)) = -Real.log (Λ * r) := by
    rw [one_div, Real.log_inv]
  have hBeq : Real.log (1 / (Λ * ρ)) = -Real.log (Λ * ρ) := by
    rw [one_div, Real.log_inv]
  have hlr : Real.log (Λ * r) ≤ -2 := by
    have h := Real.log_le_log hΛr hsmall
    rwa [Real.log_exp] at h
  have hlρ : Real.log (Λ * ρ) ≤ Real.log (Λ * r) + 1 / 2 := by
    have h1 : Λ * ρ ≤ 3 / 2 * (Λ * r) := by
      calc Λ * ρ ≤ Λ * (3 / 2 * r) := mul_le_mul_of_nonneg_left hhi hΛ.le
        _ = 3 / 2 * (Λ * r) := by ring
    have h2 := Real.log_le_log hΛρ h1
    have h3 : Real.log (3 / 2 * (Λ * r)) = Real.log (3 / 2) + Real.log (Λ * r) :=
      Real.log_mul (by norm_num) hΛr.ne'
    have h4 : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hA2 : 2 ≤ Real.log (1 / (Λ * r)) := by
    rw [hAeq]
    linarith
  have hBA : Real.log (1 / (Λ * r)) - 1 / 2 ≤ Real.log (1 / (Λ * ρ)) := by
    rw [hAeq, hBeq]
    linarith
  have hlogA0 : 0 ≤ Real.log (Real.log (1 / (Λ * r))) := Real.log_nonneg (by linarith)
  have hlogA1 : Real.log (Real.log (1 / (Λ * r))) ≤ Real.log (1 / (Λ * r)) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hlogB0 : 0 ≤ Real.log (Real.log (1 / (Λ * ρ))) := Real.log_nonneg (by linarith)
  have hTr : twoLoopLog κ Λ r =
      Real.log (1 / (Λ * r)) + κ * Real.log (Real.log (1 / (Λ * r))) := rfl
  have hTρ : twoLoopLog κ Λ ρ =
      Real.log (1 / (Λ * ρ)) + κ * Real.log (Real.log (1 / (Λ * ρ))) := rfl
  have hκA0 : 0 ≤ κ * Real.log (Real.log (1 / (Λ * r))) := mul_nonneg hκ0 hlogA0
  have hκA1 : κ * Real.log (Real.log (1 / (Λ * r))) ≤
      1 / 2 * Real.log (Real.log (1 / (Λ * r))) :=
    mul_le_mul_of_nonneg_right hκ1 hlogA0
  have hκB0 : 0 ≤ κ * Real.log (Real.log (1 / (Λ * ρ))) := mul_nonneg hκ0 hlogB0
  have hTr_pos : 0 < twoLoopLog κ Λ r := by
    rw [hTr]
    linarith
  have hTρ_pos : 0 < twoLoopLog κ Λ ρ := by
    rw [hTρ]
    linarith
  have hT : twoLoopLog κ Λ r ≤ 2 * twoLoopLog κ Λ ρ := by
    rw [hTr, hTρ]
    linarith
  have h8 : r ^ 8 ≤ (2 * ρ) ^ 8 := pow_le_pow_left₀ hr.le (by linarith) 8
  have h3 : twoLoopLog κ Λ r ^ 3 ≤ (2 * twoLoopLog κ Λ ρ) ^ 3 :=
    pow_le_pow_left₀ hTr_pos.le hT 3
  have hwr : twoLoopMatchWeight κ Λ r = r ^ 8 * twoLoopLog κ Λ r ^ 3 := by
    unfold twoLoopMatchWeight
    rw [abs_of_pos hTr_pos]
  have hwρ : twoLoopMatchWeight κ Λ ρ = ρ ^ 8 * twoLoopLog κ Λ ρ ^ 3 := by
    unfold twoLoopMatchWeight
    rw [abs_of_pos hTρ_pos]
  rw [hwr, hwρ]
  calc r ^ 8 * twoLoopLog κ Λ r ^ 3
      ≤ (2 * ρ) ^ 8 * (2 * twoLoopLog κ Λ ρ) ^ 3 :=
        mul_le_mul h8 h3 (pow_nonneg hTr_pos.le 3) (pow_nonneg (by linarith) 8)
    _ = 2048 * (ρ ^ 8 * twoLoopLog κ Λ ρ ^ 3) := by ring

/-- The triangle inequality under two weights: a bound of `w * |S - t|` by `ε / 2` and of
    `w' * |t - mo|` by `ε / 4096`, with `0 ≤ w ≤ 2048 * w'`, bound `w * |S - mo|` by `ε`. -/
theorem weighted_abs_sub_le_of_window {w w' S t mo ε : ℝ} (hw : 0 ≤ w)
    (h1 : w * |S - t| ≤ ε / 2) (hww : w ≤ 2048 * w')
    (h2 : w' * |t - mo| ≤ ε / 4096) : w * |S - mo| ≤ ε := by
  have htri : |S - mo| ≤ |S - t| + |t - mo| := abs_sub_le S t mo
  have ha : w * |S - mo| ≤ w * |S - t| + w * |t - mo| := by
    have h := mul_le_mul_of_nonneg_left htri hw
    rwa [mul_add] at h
  have hb : w * |t - mo| ≤ 2048 * (w' * |t - mo|) := by
    have h := mul_le_mul_of_nonneg_right hww (abs_nonneg (t - mo))
    rwa [mul_assoc] at h
  linarith

/-- **The two-loop matching FROM a profile.** FROM `LatticeTwoPointMatch` of the site
    two-point functions against ANY function `tp` of the distance, at the two-loop weight
    of a ratio `0 ≤ κ ≤ 1 / 2` and a scale `Λ > 0`, and FROM the radial limit
    `twoLoopMatchWeight κ Λ ρ * |tp ρ - twoLoopModelRadial c κ Λ ρ| → 0` at zero:
    `LatticeTwoPointMatch` against the two-loop model. The weight is read at the nominal
    distance `r` and the model at the distance of the two points, which the pair window
    keeps within a factor two of `r`. -/
theorem latticeTwoPointMatch_of_profile
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {κ Λ c : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hΛ : 0 < Λ) (tp : ℝ → ℝ)
    (hlat : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight κ Λ) tp)
    (hrad : Tendsto
      (fun ρ : ℝ ↦ twoLoopMatchWeight κ Λ ρ * |tp ρ - twoLoopModelRadial c κ Λ ρ|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight κ Λ) (twoLoopModelRadial c κ Λ) := by
  intro ε hε
  obtain ⟨r₁, hr₁, hmatch⟩ := hlat (ε / 2) (half_pos hε)
  have hε' : (0 : ℝ) < ε / 4096 := div_pos hε (by norm_num)
  have hev : ∀ᶠ ρ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      twoLoopMatchWeight κ Λ ρ * |tp ρ - twoLoopModelRadial c κ Λ ρ| < ε / 4096 :=
    hrad.eventually (Iio_mem_nhds hε')
  obtain ⟨ρ₀, hρ₀, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hexp : 0 < Real.exp (-2) / Λ := div_pos (Real.exp_pos _) hΛ
  refine ⟨min r₁ (min (ρ₀ / 2) (Real.exp (-2) / Λ)),
    lt_min hr₁ (lt_min (half_pos hρ₀) hexp), ?_⟩
  intro r hr hr_le δ hδ h4δ
  have hr1 : r ≤ r₁ := hr_le.trans (min_le_left _ _)
  have hr2 : r ≤ ρ₀ / 2 := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ Real.exp (-2) / Λ :=
    hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : Λ * r ≤ Real.exp (-2) := by
    calc Λ * r = r * Λ := mul_comm Λ r
      _ ≤ Real.exp (-2) := (le_div_iff₀ hΛ).mp hr3
  filter_upwards [hmatch r hr hr1 hδ h4δ] with m hm
  intro x hx0 hx1
  obtain ⟨hlo, hhi⟩ := pairWindow_dist_sandwich hr hδ h4δ hx0 hx1
  have hρpos : 0 < euclidNorm4 (x 0 - x 1) := by linarith
  have hdist : dist (euclidNorm4 (x 0 - x 1)) 0 < ρ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρpos]
    linarith
  have h2 : twoLoopMatchWeight κ Λ (euclidNorm4 (x 0 - x 1)) *
      |tp (euclidNorm4 (x 0 - x 1)) -
        twoLoopModelRadial c κ Λ (euclidNorm4 (x 0 - x 1))| ≤ ε / 4096 :=
    le_of_lt (hball hdist (Set.mem_Ioi.mpr hρpos))
  exact weighted_abs_sub_le_of_window (twoLoopMatchWeight_nonneg κ Λ r) (hm x hx0 hx1)
    (twoLoopMatchWeight_le_of_window hκ0 hκ1 hΛ hr hsmall hlo hhi) h2

/-- **The two-loop matching FROM a profile of the coupling that tracks the two-loop
    logarithm.** FROM `LatticeTwoPointMatch` against `c / (ρ ^ 8 * u ρ ^ 2)` at the two-loop
    weight of the ratio `twoLoopRatio4D` and a scale `Λ > 0`, for an amplitude `c > 0` and a
    profile `u` within `C log log / log` of the two-loop logarithm near zero:
    `LatticeTwoPointMatch` against the two-loop model with the amplitude `c`. -/
theorem latticeTwoPointMatch_twoLoop_of_tracking
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {c Λ C_log : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) (hC : 0 ≤ C_log) {u_eff : ℝ → ℝ}
    (htrack : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |u_eff r - twoLoopLog (twoLoopRatio4D G L) Λ r| ≤
        C_log * Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r)))
    (hlat : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ)
      (fun ρ : ℝ ↦ c / (ρ ^ 8 * u_eff ρ ^ 2))) :
    LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ)
      (twoLoopModelRadial c (twoLoopRatio4D G L) Λ) := by
  have hκ : twoLoopRatio4D G L = 51 / 121 := twoLoopRatio4D_eq G L
  have hκ0 : (0 : ℝ) ≤ twoLoopRatio4D G L := by
    rw [hκ]
    norm_num
  have hκ1 : twoLoopRatio4D G L ≤ 1 / 2 := by
    rw [hκ]
    norm_num
  exact latticeTwoPointMatch_of_profile L N_lat hN_pos a_lat β_lat φ_lat hκ0 hκ1 hΛ _ hlat
    (twoLoopMatchWeight_stepCoupling_tendsto_zero L hc hΛ hC htrack)

/-- The amplitude `cAFCube` of a compact connected simple group is positive: the dimension
    of the carrier is at least two, the Killing ratio is positive and the dimension of the
    algebra is at least three. -/
theorem cAFCube_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < UVShortDistanceAFAndAnnulus4D.cAFCube L.repDim
      (SimpleLieKillingCasimir4D.killingRatio L)
      (SimpleLieSharpRateAndE8Group4D.simpleLieDim L) := by
  have hk : 0 < SimpleLieKillingCasimir4D.killingRatio L :=
    SimpleLieKillingCasimir4D.killingRatio_pos L
  have h3 : 3 ≤ SimpleLieSharpRateAndE8Group4D.simpleLieDim L :=
    SimpleLieMatrixReduction4D.three_le_finrank_lieTangent L
  have hdim : (0 : ℝ) < (SimpleLieSharpRateAndE8Group4D.simpleLieDim L : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hd2 : 2 ≤ L.repDim := L.hrepDim
  have hd : (0 : ℝ) < (L.repDim : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold UVShortDistanceAFAndAnnulus4D.cAFCube
  exact div_pos (mul_pos (by norm_num) hdim)
    (mul_pos (mul_pos (by norm_num) (pow_pos hd 2)) (pow_pos hk 4))

/-- **The two-loop matching of Wilson's own two-point function FROM a profile.** FROM
    `LatticeTwoPointMatch` of the site two-point function of the rescaled cube field
    against `cAFCube / (ρ ^ 8 * u ρ ^ 2)`, at the two-loop weight and one scale `Λ > 0`, for
    a profile `u` of the coupling within `C log log / log` of the two-loop logarithm:
    the statement `WilsonTwoLoopTwoPointMatch`, on every schedule. A weld: the matching
    against the profile is a hypothesis. -/
theorem wilsonTwoLoopTwoPointMatch_of_profile
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {Λ C_log : ℝ} (hΛ : 0 < Λ) (hC : 0 ≤ C_log) {u_eff : ℝ → ℝ}
    (htrack : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |u_eff r - twoLoopLog (twoLoopRatio4D G L) Λ r| ≤
        C_log * Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r)))
    (hlat : LatticeTwoPointMatch L (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (SimpleLieKillingCasimir4D.killingRatio L)
          (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ)
      (fun ρ : ℝ ↦ UVShortDistanceAFAndAnnulus4D.cAFCube L.repDim
          (SimpleLieKillingCasimir4D.killingRatio L)
          (SimpleLieSharpRateAndE8Group4D.simpleLieDim L) / (ρ ^ 8 * u_eff ρ ^ 2))) :
    FourthAndSixthStatementsFromWilsonsOwnCorrelators4D.WilsonTwoLoopTwoPointMatch
      L ℓ_conf M₁ K β_sc := by
  refine ⟨Λ, hΛ, ?_⟩
  exact latticeTwoPointMatch_twoLoop_of_tracking L _ _ _ _ _ (cAFCube_pos L) hΛ hC
    htrack hlat

end Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D
