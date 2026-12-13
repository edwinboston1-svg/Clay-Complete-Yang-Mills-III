/-
  Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
  At a threshold above twice the dimension of the carrier the spanning-cut-set event is the whole
  configuration space, so the conditioned cumulant and two-point function are Wilson's own; the
  fourth and the sixth named statement follow, on every schedule and with no loss of tolerance,
  from the same statements on Wilson's own correlators.
-/
import Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D

set_option linter.style.header false

/-!
THE GOOD EVENT IS EVERYTHING ABOVE TWICE THE DIMENSION OF THE CARRIER

WHAT IT BINDS. The spanning-cut-set event `spanningCutSetGoodEvent4D` of the short-distance
statements; Wilson's expectation `ymExpect4D` through the conditioned cumulant
`condSiteCumulant4Good4D` and the connected cumulant `connSiteCumulant4` of the cell field
`plaqCubeCellField`, and through the conditioned two-point function `condSiteCorr2Match4D`
and the site two-point function `siteCorr`; the fourth named statement of the finish line,
`SpanningCutSetCondPlanarSquareBoxHyp`, and the sixth,
`SpanningCutSetLogSubgridTwoLoopCoarseHyp`; the library's predicate `LatticeTwoPointMatch`.

WHAT IT PROVES.
* `spanningCutSetGoodEvent4D_eq_univ`: at a threshold above `2 d` no site is rough, so the
  event is the whole space of configurations, on every torus and at every radius.
* `condSiteCumulant4Good4D_eq_connSiteCumulant4_of_eq_univ` and
  `condSiteCorr2Match4D_eq_siteCorr_of_eq_univ`: on an event that is everything the
  conditioned cumulant of the cell field is Wilson's own connected cumulant, and the
  conditioned two-point function is the site two-point function.
* `condPlanarSquareBox_of_wilson_box`: the fourth named statement FROM the same two-sided
  planar-square statement on Wilson's own cumulant, at the same tolerance one eighth, on
  EVERY schedule of couplings.
* `logSubgridTwoLoopCoarse_of_latticeTwoPointMatch`: the sixth named statement FROM
  `LatticeTwoPointMatch` at the two-loop weight and the two-loop model with the amplitude
  `cAFCube`, at one scale, on EVERY schedule of couplings.

FROM WHICH HYPOTHESES. The first three take no hypothesis beyond their standing ones. The
last two take the statement on Wilson's own correlator as a hypothesis and prove neither
named statement: they discharge the clause on the event, with the threshold `2 d + 1`, and
leave the correlator. No divergence of the schedule is used and no tolerance is lost.

THE DOMAIN. Compact second countable Hausdorff groups with a faithful carrier; for the last
two, compact connected simple groups, every base side that is not zero, every torus
exponent, every schedule.
-/

namespace Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D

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

/-- The plaquette function of a faithful carrier is at most its value at the unit in
    absolute value, and that value is positive. -/
theorem abs_wilsonPlaq_le_and_one_pos
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1) ∧ 0 < F.wilsonPlaq 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hone : F.wilsonPlaq 1 = (d : ℝ) := by
    have hud : (d : ℝ) - F.wilsonPlaq 1 =
        SimpleLieMatrixReduction4D.unitaryDefect
          (SimpleLieMatrixReduction4D.repToUnitaryHom F.rep 1) := rfl
    rw [map_one] at hud
    have h0 := SimpleLieMatrixReduction4D.unitaryDefect_eq_half_frobNorm_sub_sq
      (1 : Matrix.unitaryGroup (Fin d) ℂ)
    change SimpleLieMatrixReduction4D.unitaryDefect (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      (1 / 2 : ℝ) *
        SimpleLieMatrixReduction4D.frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 at h0
    rw [sub_self, SimpleLieMatrixReduction4D.frobNorm_zero] at h0
    linarith
  refine ⟨fun u ↦ ?_, by linarith⟩
  rw [hone]
  exact abs_charPlaq_le_dim G F.rep u

/-- **The event is everything above twice the dimension.** A rough site has a plaquette of
    character deficit at least `ε₀`, and a deficit is at most `2 d`: for `2 d < ε₀` no path
    of rough sites exists and the spanning-cut-set event is the whole space. -/
theorem spanningCutSetGoodEvent4D_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε₀ : ℝ} (hε : 2 * (d : ℝ) < ε₀) (M R : ℕ) :
    spanningCutSetGoodEvent4D F ε₀ M R = Set.univ := by
  ext U
  simp only [Set.mem_univ, iff_true]
  change ¬ ∃ γ, IsSpanningRoughPath4D F ε₀ M R U γ
  rintro ⟨γ, hne, _, hmem, _, _⟩
  rcases (hmem (γ.head hne) (List.head_mem hne)).1 with ⟨pl, hpl⟩
  have hpl' : ε₀ ≤ (d : ℝ) -
      F.wilsonPlaq (plaquetteHolonomy4D U (γ.head hne, pl)) := hpl
  have hb : |F.wilsonPlaq (plaquetteHolonomy4D U (γ.head hne, pl))| ≤ (d : ℝ) :=
    abs_charPlaq_le_dim G F.rep _
  have hlo := (abs_le.mp hb).1
  linarith

/-- **On an event that is everything the conditioned cumulant of the cell field is
    Wilson's own connected cumulant.** -/
theorem condSiteCumulant4Good4D_eq_connSiteCumulant4_of_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : E = Set.univ) (σ : Fin 4 → Site4D N) :
    condSiteCumulant4Good4D G F.wilsonPlaq β N E (plaqCubeCellField F.wilsonPlaq) σ =
      connSiteCumulant4 G F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq) σ := by
  subst hE
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  obtain ⟨habs, hs1⟩ := abs_wilsonPlaq_le_and_one_pos F
  have h0 : ymExpect4D G F.wilsonPlaq β N
      (Set.indicator (Set.univ : Set (Link4D N → G))ᶜ (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [Set.compl_univ, Set.indicator_empty]
    exact WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0
  have h := (ymExpect4D_goodEvent_excision_cov2_and_cumulant4 hs β N
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun z v U ↦ plaqCubeCellField_shift F.wilsonPlaq z v U)
    (fun z U ↦ abs_plaqCubeCellField_le F.wilsonPlaq habs hs1 z U)
    MeasurableSet.univ (le_of_eq_of_le h0 (by norm_num)) (σ 0) (σ 1) σ).2
  rw [h0, mul_zero] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

/-- **On an event that is everything the conditioned two-point function is the site
    two-point function.** -/
theorem condSiteCorr2Match4D_eq_siteCorr_of_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {E : Set (Link4D N → G)} (hE : E = Set.univ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (x : SpacetimeN 2) :
    condSiteCorr2Match4D G s β N a E φ x = siteCorr s β N a φ 2 x := by
  subst hE
  unfold condSiteCorr2Match4D condExpectMatch4D siteCorr siteCorrSites
  rw [Set.indicator_univ, Set.indicator_univ,
    WilsonTimeSymmetries4D.ymExpect4D_const G hs _ _ 1, div_one]

/-- A two-sided bound on Wilson's own scaled cumulant is the same bound on the conditioned
    one, on an event that is everything. -/
theorem abs_scaled_condSiteCumulant4_sub_le_of_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : E = Set.univ) (σ : Fin 4 → Site4D N) {Z t b : ℝ}
    (h : |Z * connSiteCumulant4 G F.wilsonPlaq β N
      (plaqCubeCellField F.wilsonPlaq) σ - t| ≤ b) :
    |Z * condSiteCumulant4Good4D G F.wilsonPlaq β N E
      (plaqCubeCellField F.wilsonPlaq) σ - t| ≤ b := by
  rw [condSiteCumulant4Good4D_eq_connSiteCumulant4_of_eq_univ F β N hE σ]
  exact h

/-- A weighted bound on the site two-point function is the same bound on the conditioned
    one, on an event that is everything. -/
theorem weighted_condSiteCorr2_le_of_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {E : Set (Link4D N → G)} (hE : E = Set.univ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (x : SpacetimeN 2) {w t ε : ℝ}
    (h : w * |siteCorr s β N a φ 2 x - t| ≤ ε) :
    w * |condSiteCorr2Match4D G s β N a E φ x - t| ≤ ε := by
  rw [condSiteCorr2Match4D_eq_siteCorr_of_eq_univ hs β N a hE φ x]
  exact h

/-- **The fourth named statement FROM Wilson's own cumulant, on every schedule.** The
    two-sided planar-square statement on the connected cumulant `connSiteCumulant4` of the
    cell field, at the tolerance one eighth and with the coupling bounded below, gives
    `SpanningCutSetCondPlanarSquareBoxHyp`: its event is taken at the threshold `2 d + 1`,
    where it is everything. No divergence of the schedule is asked. -/
theorem condPlanarSquareBox_of_wilson_box
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : ∃ (s₀ : ℕ) (g_floor : ℝ) (g_eff : ℕ → ℝ), 0 < g_floor ∧
      ∀ᶠ m : ℕ in atTop, g_floor ≤ |g_eff m| ∧
        ∀ x : SpacetimeN 4,
          (∀ i : Fin 4,
            (UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D
              ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
          |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
              connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F_sc.wilsonPlaq)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
            SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
              (SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 8 : ℝ) *
            (SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
              (SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
              (SuzukiEMTAndNonTrivial4D.squareConfig4D
                (UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc := by
  obtain ⟨s₀, g_floor, g_eff, hg, hev⟩ := h
  have hε₀ : (0 : ℝ) < 2 * (d_sc : ℝ) + 1 := by positivity
  refine ⟨s₀, 2 * (d_sc : ℝ) + 1, g_floor, g_eff, hε₀, hg, ?_⟩
  filter_upwards [hev] with m hm
  refine ⟨hm.1, fun x hx ↦ ?_⟩
  exact abs_scaled_condSiteCumulant4_sub_le_of_eq_univ F_sc (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m))
    (spanningCutSetGoodEvent4D_eq_univ F_sc (lt_add_one _)
      (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m)) _ (hm.2 x hx)

/-- **The sixth named statement FROM Wilson's own two-point function, on every schedule.**
    The library's `LatticeTwoPointMatch` of the site two-point function of the rescaled cube
    field, at the two-loop weight and the two-loop model with the amplitude `cAFCube` at one
    scale `Λ`, gives `SpanningCutSetLogSubgridTwoLoopCoarseHyp`: its event is taken at the
    threshold `2 d + 1`, where it is everything, and its octave guard is dropped. No
    divergence of the schedule is asked. -/
theorem logSubgridTwoLoopCoarse_of_latticeTwoPointMatch
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : ∃ Λ : ℝ, 0 < Λ ∧
      LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
        (twoLoopSpacing ℓ_conf M₁) β_sc
        (fun m ↦ rescaledCubeField L_sc.carrier
          (canonicalCubeScale (SimpleLieKillingCasimir4D.killingRatio L_sc)
            (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
        (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ)
        (twoLoopModelRadial
          (UVShortDistanceAFAndAnnulus4D.cAFCube L_sc.repDim
            (SimpleLieKillingCasimir4D.killingRatio L_sc)
            (SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc))
          (twoLoopRatio4D G_sc L_sc) Λ)) :
    SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨Λ, hΛ, hmatch⟩ := h
  have hε₀ : (0 : ℝ) < 2 * (d_sc : ℝ) + 1 := by positivity
  refine ⟨2 * (d_sc : ℝ) + 1, Λ, hε₀, hΛ, ?_⟩
  intro ε hε
  obtain ⟨r₀, hr₀, hr⟩ := hmatch ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr_pos hr_le δ hδ h4δ
  filter_upwards [hr r hr_pos hr_le hδ h4δ] with m hm
  intro _ x hx0 hx1
  exact weighted_condSiteCorr2_le_of_eq_univ L_sc.carrier.continuous_wilsonPlaq (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
    (spanningCutSetGoodEvent4D_eq_univ F_sc (lt_add_one _)
      (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m)) _ x (hm x hx0 hx1)

end Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
