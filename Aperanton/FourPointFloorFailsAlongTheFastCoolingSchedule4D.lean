/-
  Aperanton.FourPointFloorFailsAlongTheFastCoolingSchedule4D
  The floor of Wilson's own four-point cumulant of the cell field fails along the fast-cooling
  schedule, which tends to infinity.
-/
import Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
import Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D

set_option linter.style.header false

/-!
# The floor of the four-point cumulant fails along the fast-cooling schedule

WHAT IT PROVES. Along the library's fast-cooling schedule, which tends to infinity, the floor of
Wilson's own rescaled four-point cumulant of the cell field (the hypothesis that the finish line
of FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D takes in the place of the fourth
statement) is false, for every group, carrier, base side and torus exponent. FROM WHICH
HYPOTHESES: none. ITS STRENGTH: a control: the floor cannot be asked of every divergent schedule,
only of the read ones, as that finish line asks it.

The kernel accepted this text on 2026-12-11 (the check `d3785bbdb98b`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.FourPointFloorFailsAlongTheFastCoolingSchedule4D

/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (L :
    Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F :
    Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d), F.wilsonPlaq =
    L.carrier.wilsonPlaq → ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ),
    Filter.Tendsto (Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D.fastCoolSchedule F (min
    F.c_R (Aperanton.SimpleLieKillingCasimir4D.killingRatio L)) ℓ_conf M₁ K) Filter.atTop
    Filter.atTop ∧ ¬
    Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D.CubeFieldFourPointFloorHyp
    F ℓ_conf M₁ K (Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D.fastCoolSchedule F (min
    F.c_R (Aperanton.SimpleLieKillingCasimir4D.killingRatio L)) ℓ_conf M₁ K))

/-!
THE FLOOR OF THE FOUR-POINT CUMULANT FAILS ON THE FAST-COOLING SCHEDULE

WHAT IT PROVES. `not_cubeFieldFourPointFloor_fastCool`: along `fastCoolSchedule F c_min`
with `0 < c_min ≤ F.c_R` the floor `CubeFieldFourPointFloorHyp` of Wilson's own four-point
cumulant of the cell field fails, for every base side and every torus exponent. The event
of the library's bound on that schedule is taken at the threshold `2 d + 1`, where it is
everything, so the bound `64 / (m + 2)` is a bound on Wilson's own scaled cumulant.

FROM WHICH HYPOTHESES. None on the Wilson weight. The schedule tends to infinity by the
library's theorem; so the floor cannot be asked of every schedule that tends to infinity.
-/

section FastCool

open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D

/-- **The floor fails on the fast-cooling schedule.** -/
theorem not_cubeFieldFourPointFloor_fastCool
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {c_min : ℝ} (hc_pos : 0 < c_min) (hc_le : c_min ≤ F.c_R) :
    ¬ CubeFieldFourPointFloorHyp F ℓ_conf M₁ K
      (fastCoolSchedule F c_min ℓ_conf M₁ K) := by
  intro h
  obtain ⟨T₀, c, _, _, hI, hc, hev⟩ := h
  have hsupp : ∀ i : Fin 4, ∃ v : Spacetime4, T₀.f i v ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    have hz : (∫ v : Spacetime4, T₀.f i v) = 0 := by
      simp [hcon]
    have hprod : quadIntegralProd T₀ = 0 := by
      unfold quadIntegralProd
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, Complex.zero_re])
    rw [hprod] at hI
    exact lt_irrefl 0 hI
  choose y hy using hsupp
  have hZ : ∀ m : ℕ,
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ≤
        |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m| := fun m ↦ by
    refine le_trans ?_ (le_abs_self _)
    unfold canonicalCubeScale
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hc_le) (by positivity)
  have hη : ∀ m : ℕ, ((m + 2 : ℝ))⁻¹ ≤ 2 * (d : ℝ) + 1 := fun m ↦ by
    have h1 : ((m + 2 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 2))
    have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hkey : ∀ (m : ℕ) (σ : Fin 4 → Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
        connSiteCumulant4 G F.wilsonPlaq (fastCoolSchedule F c_min ℓ_conf M₁ K m)
          (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField F.wilsonPlaq) σ ≤
        64 * ((m + 2 : ℝ))⁻¹ := by
    intro m σ
    have haux : |canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
        condSiteCumulant4Good4D G F.wilsonPlaq (fastCoolSchedule F c_min ℓ_conf M₁ K m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (spanningCutSetGoodEvent4D F (2 * (d : ℝ) + 1) (twoLoopTorusSide M₁ K m)
            (dyadicConfBase M₁ m))
          (plaqCubeCellField F.wilsonPlaq) σ| ≤ 64 * ((m + 2 : ℝ))⁻¹ :=
      fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6.fastCool_condCumulant4_le_ssft
        (F_sc := F) (c_min := c_min) (ℓ_conf := ℓ_conf) (hℓ := hℓ) (M₁ := M₁) (K := K)
        (m := m) (hZF_le := hZ m) (hηε := hη m) (σ := σ)
    rw [condSiteCumulant4Good4D_eq_connSiteCumulant4_of_eq_univ F
      (fastCoolSchedule F c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m))
      (spanningCutSetGoodEvent4D_eq_univ F (lt_add_one _) (twoLoopTorusSide M₁ K m)
        (dyadicConfBase M₁ m)) σ] at haux
    exact (le_abs_self _).trans haux
  have hlim0 : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ 64 * ((m + 2 : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hlim0.const_mul (64 : ℝ)
  obtain ⟨m, hm1, hm2⟩ := (hev.and (hlim.eventually (Iio_mem_nhds hc))).exists
  have hm2' : 64 * ((m + 2 : ℝ))⁻¹ < c := hm2
  exact (not_le.mpr hm2') ((hm1 y hy).trans (hkey m _))

end FastCool

open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D in
theorem claim : Target := by
  unfold Target
  intro G _ _ _ _ _ _ _ _ L d F hplaq ℓ_conf hℓ M₁ _ K
  have hmain : Filter.Tendsto
      (Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D.fastCoolSchedule F
        (min F.c_R (Aperanton.SimpleLieKillingCasimir4D.killingRatio L)) ℓ_conf M₁ K)
      Filter.atTop Filter.atTop :=
    (fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6
      L F hplaq hℓ M₁ K).1
  exact ⟨hmain,
    not_cubeFieldFourPointFloor_fastCool
      F hℓ M₁ K
      (lt_min F.hc_R_pos (Aperanton.SimpleLieKillingCasimir4D.killingRatio_pos L))
      (min_le_left _ _)⟩

end Aperanton.FourPointFloorFailsAlongTheFastCoolingSchedule4D
