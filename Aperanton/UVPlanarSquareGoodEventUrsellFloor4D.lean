/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Planar-Square Good-Event Ursell Interaction Floor and Zero-Coupling Refutation

WHAT IT BINDS. The four-dimensional Wilson lattice expectation on the dyadic two-loop four-torus
with canonical hypercube rescaling, the 24-face cell observable, the spanning-cut-set small-field
good event, connected four-site and continuum Ursell cumulants, and the two-loop UV-window Layer-2A
target bundles of Root 883.

WHAT THE MODULE PROVES.

* PSUF0 (`condExpectGood4D`, `condSiteCovGood4D`, `condSiteCumulant4Good4D`,
  `ymExpect4D_goodEvent_excision_cov2_and_cumulant4`): for every compact topological group,
  continuous plaquette function, real coupling, four-torus, shift-covariant continuous site field
  bounded in absolute value by 1, and measurable good event whose complement weight is at most
  1/2, the unconditional two-site covariance differs from `condSiteCovGood4D` by at most 24 times
  the complement weight and the connected four-site cumulant differs from
  `condSiteCumulant4Good4D` by at most 768 times the complement weight.
* PSUF1 (`spanningCutSet_rescaled_cumulant4_excision_tendsto_zero`): along any divergent
  coupling schedule (positive confinement scale and positive plaquette threshold), the complement
  weight of the spanning-cut-set good event at the dyadic base radius eventually falls below 1/2,
  and 768 times the fourth power of the canonical cube scale times that complement weight is
  bounded by an explicit nonnegative sequence converging to 0.
* PSUF2 (`SpanningCutSetCondPlanarSquareBoxHyp`,
  `faithfulUVBoxCumulant4_of_spanningCutSet_condBox`,
  `hUrs_uvWindow_of_spanningCutSet_condBox`): under a divergent coupling schedule and
  `SpanningCutSetCondPlanarSquareBoxHyp` (conditional planar-square four-site cumulant within 1/8
  of the 48-contraction Maxwell planar-square four-cycle limit at a fixed physical octave with
  uniformly positive effective coupling floor), combines the 1/8 conditional margin with the
  vanishing spanning-cut-set excision remainder to establish the pointwise box cumulant bound and
  discharge the exact four-point Ursell interaction floor clause of the UV-window two-loop
  Layer-2A target bundles.
* PSUF3 (`dyadic_step_cancels_canonicalCubeScale_pow4`,
  `nonAbelian_physicalOctave_vs_abelian_bare_coupling`): across dyadic blocking steps from coarse
  octave s0 to fine rung m, the fourth power of (1 / 16)^(m - s0) cancels the fourth power of
  the canonical cube scale at rung m onto the m-free physical-octave prefactor at s0; the
  physical-octave effective coupling fourth power is strictly positive and m-independent whenever
  the crossing inverse coupling is positive, whereas an unsubtracted bare coupling fourth power
  converges to 0 along every divergent schedule.
* PSUF4 (`inUnitCubeVerts4D`, `plaqCubeCellField_congr_unitCubeVerts`,
  `ymExpect4D_zero_disjoint_link_mul_4D`, `ymExpect4D_zero_isolated_first_cumulant4_eq_zero`,
  `zero_beta_ursellCumulant4_eventually_zero_all_quadruples`,
  `zero_beta_refutes_uvWindow_twoLoopLayer2A`, `su2_planarSquare_constants_and_goodEvent_anchor`):
  at zero coupling with divergent torus-growth exponent, unit-cube 16-vertex link locality and
  (1, 3) product-Haar factorization force the continuum-paired rescaled fourth cumulant to vanish
  eventually for every separated test quadruple, refuting both UV-window two-loop Layer-2A target
  bundles at zero coupling, accompanied by concrete SU(2) constants and excision anchors.

THE DOMAIN OF THE THEOREMS. PSUF0 and PSUF4 locality/zero-coupling factorization hold on every
compact second-countable Hausdorff topological group with Borel Haar measure, continuous plaquette
function, and four-torus. PSUF1, PSUF2, PSUF3, and PSUF4 refutations hold on compact connected
simple Lie groups with a faithful matrix gauge carrier, positive confinement scale, and nonzero
initial lattice base side.
GRADE AT ENTRY (2026-12-08, the desk; root 933).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the dyadic two-loop torus, the 24-face cell
field plaqCubeCellField with the canonical cube scale, the spanning-cut-set event
spanningCutSetGoodEvent4D at the dyadic base radius, the connected four-site cumulant
connSiteCumulant4 and the continuum Ursell cumulant ursellCumulant4 of the rescaled family, and
the clause hUrs of the two short-distance bundles of root 883.

WHAT IT PROVES.
(1) PSUF0 (condExpectGood4D, condSiteCovGood4D, condSiteCumulant4Good4D,
    ymExpect4D_goodEvent_excision_cov2_and_cumulant4): for a measurable event whose complement
    weighs at most 1/2 and a continuous shift-covariant site field bounded by 1, the two-site
    covariance differs from the covariance conditioned on the event by at most 24 times the
    complement's weight, and the connected four-site cumulant from the conditioned one by at
    most 768 times it.
(2) PSUF1 (spanningCutSet_rescaled_cumulant4_excision_tendsto_zero): along every coupling
    schedule that tends to infinity, the complement of the spanning-cut-set event at the
    dyadic base radius weighs eventually less than 1/2, and 768 Z_m^4 times its weight is at
    most a nonnegative sequence that tends to 0.
(3) PSUF2 (SpanningCutSetCondPlanarSquareBoxHyp,
    faithfulUVBoxCumulant4_of_spanningCutSet_condBox, hUrs_uvWindow_of_spanningCutSet_condBox):
    from a schedule that tends to infinity and SpanningCutSetCondPlanarSquareBoxHyp, the box
    statement FaithfulUVBoxCumulant4Hyp and the clause hUrs: a separated test quadruple T0 and
    delta4 > 0 with delta4 <= |ursellCumulant4 (the rescaled family at m) T0| eventually.
(4) PSUF3 (dyadic_step_cancels_canonicalCubeScale_pow4,
    nonAbelian_physicalOctave_vs_abelian_bare_coupling): the factor (1/16)^(m - s0) to the
    fourth power cancels the fourth power of the cube scale at the rung m onto a prefactor of
    the octave s0 free of m; the effective coupling of a fixed octave has a fourth power that
    is positive and free of m, while the bare coupling's fourth power tends to 0 along every
    schedule that tends to infinity.
(5) PSUF4 (inUnitCubeVerts4D, plaqCubeCellField_congr_unitCubeVerts,
    ymExpect4D_zero_disjoint_link_mul_4D, ymExpect4D_zero_isolated_first_cumulant4_eq_zero,
    zero_beta_ursellCumulant4_eventually_zero_all_quadruples,
    zero_beta_refutes_uvWindow_twoLoopLayer2A,
    su2_planarSquare_constants_and_goodEvent_anchor): at the coupling 0 with a torus exponent
    that tends to infinity the rescaled fourth cumulant vanishes eventually at every separated
    test quadruple, so both short-distance bundles of root 883 are false at the schedule 0;
    the constants of SU(2).

HOW IT MEETS THE OTHER ROOTS. The clause hUrs of root 883's bundle
CoverUVWindowGoodEventTwoLoopLayer2AHyp (the bundle whose clause hmgf the ladder line works
on) is reduced to ONE statement about the ensemble conditioned on the small-field event; the
passage from the conditioned ensemble to Wilson's own is proved here (PSUF0, PSUF1). The
degenerate instance of the bundle at the schedule 0 is decided: the bundle is false there.

ITS STRENGTH. The clause hUrs is derived from SpanningCutSetCondPlanarSquareBoxHyp, a
hypothesis: an octave s0, a threshold eps0 > 0, a floor g_floor > 0 and numbers g_eff m with
|g_eff m| >= g_floor such that, eventually in m, at every point x of the support of the
planar-square test quadruple of the octave, Z_m^4 times the four-site cumulant CONDITIONED on
the spanning-cut-set event differs from ymFreeUrsell4(dim) x (g_eff m)^4 by at most one eighth
of ymFreeUrsell4 at the square of side uvOctaveScale / 20 times (g_eff m)^4. The module
proves the excision and the weld; the statement about the conditioned cumulant, with its
effective coupling bounded below, is asked.

THE DOMAIN OF ITS THEOREMS. PSUF0 and the locality and product statements of PSUF4: every
compact second countable Hausdorff group with its Haar measure, every continuous plaquette
function, every 4D torus. PSUF1 to PSUF3 and the refutations of PSUF4: compact connected
simple Lie groups with a faithful matrix carrier, a positive confinement scale, a nonzero
base side; PSUF2 along schedules that tend to infinity.

THE CONTROL WORKS: the false claim (the short-distance bundle with the spanning-cut-set event
holds at the schedule 0; the module proves its negation) is rejected with a type mismatch at
the claim, LEAN_RC=1.

Every one of the seventeen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.UVPlanarSquareGoodEventUrsellFloor4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

noncomputable section

/-! ## Section 0 (PSUF0). Direct Wilson good-event excision on covariances and 4th cumulants -/

/-- Conditional Wilson mean on a measurable good event `E ⊆ Link4D N → G`. -/
def condExpectGood4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (f : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (Set.indicator E f) /
    ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))

/-- Conditional two-site covariance under `condExpectGood4D`. -/
def condSiteCovGood4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ) (x₀ x₁ : Site4D N) : ℝ :=
  condExpectGood4D G s β N E fun U ↦
    (φ x₀ U - condExpectGood4D G s β N E (φ x₀)) *
      (φ x₁ U - condExpectGood4D G s β N E (φ x₁))

/-- Conditional four-site connected Ursell cumulant under `condExpectGood4D`. -/
def condSiteCumulant4Good4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N) : ℝ :=
  condExpectGood4D G s β N E
      (fun U ↦ ∏ i : Fin 4, (φ (σ i) U - condExpectGood4D G s β N E (φ (σ i)))) -
    condSiteCovGood4D G s β N E φ (σ 0) (σ 1) * condSiteCovGood4D G s β N E φ (σ 2) (σ 3) -
    condSiteCovGood4D G s β N E φ (σ 0) (σ 2) * condSiteCovGood4D G s β N E φ (σ 1) (σ 3) -
    condSiteCovGood4D G s β N E φ (σ 0) (σ 3) * condSiteCovGood4D G s β N E φ (σ 1) (σ 2)

private lemma ymExpect4D_indicator_excision_core_psuf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ U, |f U| ≤ M) :
    let p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)))
    let P_E := ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))
    0 ≤ p_bad ∧ 1 / 2 ≤ P_E ∧ P_E + p_bad = 1 ∧
    |ymExpect4D G s β N f| ≤ M ∧
    |condExpectGood4D G s β N E f| ≤ M ∧
    |ymExpect4D G s β N f - condExpectGood4D G s β N E f| ≤ 4 * M * p_bad := by
  intro p_bad P_E
  set μ := linkHaar4D G N
  set Z := wilsonPartition4D G s β N
  have hZ_pos : 0 < Z := wilsonPartition4D_pos G hs β N
  have hB_cont : Continuous (wilsonBoltzmann4D s β (N := N)) :=
    continuous_wilsonBoltzmann4D G hs β
  have hB_nn : ∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U :=
    fun _ ↦ (Real.exp_pos _).le
  have h1_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * f U) μ :=
    (hB_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_mul : ∀ (A : Set (Link4D N → G)) (g : (Link4D N → G) → ℝ),
      (fun U ↦ wilsonBoltzmann4D s β U * Set.indicator A g U) =
        Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * g U) := fun A g ↦ by
    funext U
    by_cases hU : U ∈ A <;> simp [hU]
  have hsplit_any : ∀ (g : (Link4D N → G) → ℝ), Continuous g →
      ymExpect4D G s β N g =
        ymExpect4D G s β N (Set.indicator E g) + ymExpect4D G s β N (Set.indicator Eᶜ g) := by
    intro g hg
    have hg_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * g U) μ :=
      (hB_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [← add_div, hind_mul E g, hind_mul Eᶜ g,
      ← integral_add (hg_int.indicator hE) (hg_int.indicator hE.compl)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E <;> simp [hU]
  have hsum1 : P_E + p_bad = 1 := by
    have h1 := hsplit_any (fun _ ↦ (1 : ℝ)) continuous_const
    have hconst1 : ymExpect4D G s β N (fun _ ↦ (1 : ℝ)) = 1 := by
      unfold ymExpect4D; simp only [mul_one]; exact div_self hZ_pos.ne'
    linarith
  have hp_nn : 0 ≤ p_bad := by
    dsimp only [p_bad]; unfold ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
    rw [congrFun (hind_mul Eᶜ (fun _ ↦ (1 : ℝ))) U]
    exact Set.indicator_nonneg (fun V _ ↦ by rw [mul_one]; exact hB_nn V) U
  have hPE_ge : 1 / 2 ≤ P_E := by linarith
  have hPE_pos : 0 < P_E := by linarith
  have hbd_ind : ∀ (A : Set (Link4D N → G)), MeasurableSet A →
      |ymExpect4D G s β N (Set.indicator A f)| ≤
        M * ymExpect4D G s β N (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
    intro A hA
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc, hind_mul A f,
      hind_mul A (fun _ ↦ (1 : ℝ))]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    calc |∫ U, Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U ∂μ|
        ≤ ∫ U, |Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, M * Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) U ∂μ := by
          refine integral_mono (hf_int.indicator hA).abs ((h1_int.indicator hA).const_mul M)
            fun U ↦ ?_
          by_cases hU : U ∈ A
          · simp only [Set.indicator_of_mem hU, abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
          · simp [hU]
  have hbd_full : |ymExpect4D G s β N f| ≤ M := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ U, wilsonBoltzmann4D s β U * f U ∂μ|
        ≤ ∫ U, |wilsonBoltzmann4D s β U * f U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ U, M * (wilsonBoltzmann4D s β U * (1 : ℝ)) ∂μ :=
          integral_mono hf_int.abs (h1_int.const_mul M) fun U ↦ by
            rw [abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
      _ = M * Z := by rw [integral_const_mul]; simp only [mul_one]; rfl
  have hbd_cond : |condExpectGood4D G s β N E f| ≤ M := by
    dsimp only [condExpectGood4D]
    rw [abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
    exact hbd_ind E hE
  have hdiff : |ymExpect4D G s β N f - condExpectGood4D G s β N E f| ≤ 4 * M * p_bad := by
    have hsplit_f := hsplit_any f hf_cont
    have hrew : ymExpect4D G s β N f - condExpectGood4D G s β N E f =
        (ymExpect4D G s β N (Set.indicator Eᶜ f) - p_bad * ymExpect4D G s β N f) / P_E := by
      change ymExpect4D G s β N f - ymExpect4D G s β N (Set.indicator E f) / P_E = _
      have hm1 : ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad =
          ymExpect4D G s β N f := by
        calc ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad
            = ymExpect4D G s β N f * (P_E + p_bad) := by ring
          _ = ymExpect4D G s β N f := by rw [hsum1, mul_one]
      field_simp [hPE_pos.ne']
      linarith [hm1, hsplit_f]
    rw [hrew, abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
    have htri := abs_sub (ymExpect4D G s β N (Set.indicator Eᶜ f))
      (p_bad * ymExpect4D G s β N f)
    have h1 := hbd_ind Eᶜ hE.compl
    have h2 : |p_bad * ymExpect4D G s β N f| ≤ M * p_bad := by
      rw [abs_mul, abs_of_nonneg hp_nn]
      nlinarith [mul_le_mul_of_nonneg_left hbd_full hp_nn]
    nlinarith [mul_nonneg hM hp_nn]
  exact ⟨hp_nn, hPE_ge, hsum1, hbd_full, hbd_cond, hdiff⟩

/-- **`PSUF0` (`ymExpect4D_goodEvent_excision_cov2_and_cumulant4`).**
    For every compact group `G`, continuous `s`, `β`, 4-torus `N`, shift-covariant continuous
    site field `φ` bounded by `|φ x U| ≤ 1`, and measurable good event `E` with complement
    weight `p_bad ≤ 1 / 2`:
    1. `|ymExpect4D (centred φ x₀ * centred φ x₁) - condSiteCovGood4D E φ x₀ x₁| ≤ 24 * p_bad`;
    2. `|connSiteCumulant4 φ σ - condSiteCumulant4Good4D E φ σ| ≤ 768 * p_bad`. -/
theorem ymExpect4D_goodEvent_excision_cov2_and_cumulant4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hφ_cont : ∀ x : Site4D N, Continuous (φ x))
    (hφ_cov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hφ_bd : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ 1)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    (x₀ x₁ : Site4D N) (σ : Fin 4 → Site4D N) :
    let p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)))
    |ymExpect4D G s β N (fun U ↦ centred s β N φ x₀ U * centred s β N φ x₁ U) -
      condSiteCovGood4D G s β N E φ x₀ x₁| ≤ 24 * p_bad ∧
    |connSiteCumulant4 G s β N φ σ - condSiteCumulant4Good4D G s β N E φ σ| ≤ 768 * p_bad := by
  intro p_bad
  have hbase := ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half (hφ_cont 0)
    zero_le_one (hφ_bd 0)
  have hp_nn : 0 ≤ p_bad := hbase.1
  have hmean_eq : ∀ x : Site4D N, ymExpect4D G s β N (φ x) = fieldMean s β N φ := fun x ↦ by
    have hz := ymExpect4D_centred_eq_zero hs β N hφ_cont hφ_cov x
    unfold centred at hz
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hφ_cont x) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N] at hz
    linarith
  let μE : Site4D N → ℝ := fun x ↦ condExpectGood4D G s β N E (φ x)
  let Y : Site4D N → (Link4D N → G) → ℝ := fun x U ↦ φ x U - μE x
  let a : Site4D N → ℝ := fun x ↦ fieldMean s β N φ - μE x
  have hY_cont : ∀ x, Continuous (Y x) := fun x ↦ (hφ_cont x).sub continuous_const
  have hμE_bd : ∀ x, |μE x| ≤ 1 := fun x ↦
    (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half (hφ_cont x) zero_le_one
      (hφ_bd x)).2.2.2.2.1
  have ha_bd : ∀ x, |a x| ≤ 4 * p_bad := fun x ↦ by
    dsimp only [a, μE]
    rw [← hmean_eq x]
    simpa using (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half (hφ_cont x)
      zero_le_one (hφ_bd x)).2.2.2.2.2
  have hY_bd : ∀ x U, |Y x U| ≤ 2 := fun x U ↦ by
    dsimp only [Y]
    calc |φ x U - μE x| ≤ |φ x U| + |μE x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hφ_bd x U) (hμE_bd x)
      _ = 2 := by norm_num
  have hcent_eq : ∀ x U, centred s β N φ x U = Y x U - a x := fun x U ↦ by
    unfold centred; dsimp only [Y, a]; ring
  have hcent_bd : ∀ x U, |centred s β N φ x U| ≤ 2 := fun x U ↦ by
    unfold centred
    have hm := (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half (hφ_cont 0)
      zero_le_one (hφ_bd 0)).2.2.2.1
    calc |φ x U - fieldMean s β N φ| ≤ |φ x U| + |fieldMean s β N φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hφ_bd x U) hm
      _ = 2 := by norm_num
  have csub : ∀ {f g : (Link4D N → G) → ℝ},
      Continuous f → Continuous g → Continuous (fun U ↦ f U - g U) := fun hf hg ↦ hf.sub hg
  have cmul : ∀ {f g : (Link4D N → G) → ℝ},
      Continuous f → Continuous g → Continuous (fun U ↦ f U * g U) := fun hf hg ↦ hf.mul hg
  have hcov_pair : ∀ y₀ y₁ : Site4D N,
      |ymExpect4D G s β N (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U) -
        condSiteCovGood4D G s β N E φ y₀ y₁| ≤ 24 * p_bad := by
    intro y₀ y₁
    have hEY : ∀ y : Site4D N, ymExpect4D G s β N (Y y) = a y := fun y ↦ by
      dsimp only [Y, a]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hφ_cont y) continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N, hmean_eq y]
    have hshift : ymExpect4D G s β N (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U) =
        ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - a y₀ * a y₁ := by
      have hpt : (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U) =
          fun U ↦ (Y y₀ U * Y y₁ U - a y₁ * Y y₀ U) - (a y₀ * Y y₁ U - a y₀ * a y₁) := by
        funext U; rw [hcent_eq y₀ U, hcent_eq y₁ U]; ring
      rw [hpt,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
          (csub (cmul (hY_cont y₀) (hY_cont y₁)) (cmul continuous_const (hY_cont y₀)))
          (csub (cmul continuous_const (hY_cont y₁)) continuous_const),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
          (cmul (hY_cont y₀) (hY_cont y₁)) (cmul continuous_const (hY_cont y₀)),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
          (cmul continuous_const (hY_cont y₁)) continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N _ _,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N _ _,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
        hEY y₀, hEY y₁]
      ring
    have hexc : |ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) -
        condExpectGood4D G s β N E (fun U ↦ Y y₀ U * Y y₁ U)| ≤ 4 * 4 * p_bad :=
      (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half
        (cmul (hY_cont y₀) (hY_cont y₁)) (by norm_num : (0 : ℝ) ≤ 4) (fun U ↦ by
          rw [abs_mul]
          have h := mul_le_mul (hY_bd y₀ U) (hY_bd y₁ U) (abs_nonneg _) (by norm_num)
          linarith)).2.2.2.2.2
    have haa : |a y₀ * a y₁| ≤ 8 * p_bad := by
      rw [abs_mul]
      have h := mul_le_mul (ha_bd y₀) (ha_bd y₁) (abs_nonneg _) (by positivity)
      nlinarith
    rw [hshift]
    have hrew : (ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - a y₀ * a y₁) -
        condSiteCovGood4D G s β N E φ y₀ y₁ =
        (ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - condSiteCovGood4D G s β N E φ y₀ y₁) -
        a y₀ * a y₁ := by ring
    rw [hrew]
    have htri := abs_sub
      (ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - condSiteCovGood4D G s β N E φ y₀ y₁)
      (a y₀ * a y₁)
    change _ ≤ 24 * p_bad
    have hcond_eq : condSiteCovGood4D G s β N E φ y₀ y₁ =
        condExpectGood4D G s β N E (fun U ↦ Y y₀ U * Y y₁ U) := rfl
    rw [hcond_eq] at htri ⊢
    linarith
  have hcov_bd : ∀ y₀ y₁ : Site4D N,
      |ymExpect4D G s β N (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U)| ≤ 4 ∧
      |condSiteCovGood4D G s β N E φ y₀ y₁| ≤ 4 := fun y₀ y₁ ↦
    ⟨(ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half
      (cmul (csub (hφ_cont y₀) continuous_const) (csub (hφ_cont y₁) continuous_const))
      (by norm_num : (0 : ℝ) ≤ 4) (fun U ↦ by
        change |centred s β N φ y₀ U * centred s β N φ y₁ U| ≤ 4
        rw [abs_mul]
        have h := mul_le_mul (hcent_bd y₀ U) (hcent_bd y₁ U) (abs_nonneg _) (by norm_num)
        linarith)).2.2.2.1,
     (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half
      (cmul (hY_cont y₀) (hY_cont y₁)) (by norm_num : (0 : ℝ) ≤ 4) (fun U ↦ by
        rw [abs_mul]
        have h := mul_le_mul (hY_bd y₀ U) (hY_bd y₁ U) (abs_nonneg _) (by norm_num)
        linarith)).2.2.2.2.1⟩
  have h4_diff : |ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
      condExpectGood4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)| ≤ 192 * p_bad := by
    have hprod_c_cont : Continuous (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) :=
      continuous_finsetProd _ fun i _ ↦ (hφ_cont (σ i)).sub continuous_const
    have hprod_Y_cont : Continuous (fun U ↦ ∏ i : Fin 4, Y (σ i) U) :=
      continuous_finsetProd _ fun i _ ↦ hY_cont (σ i)
    have hpt_diff : ∀ U, |(∏ i : Fin 4, centred s β N φ (σ i) U) - (∏ i : Fin 4, Y (σ i) U)| ≤
        128 * p_bad := by
      intro U
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      set c0 := centred s β N φ (σ 0) U; set c1 := centred s β N φ (σ 1) U
      set c2 := centred s β N φ (σ 2) U; set c3 := centred s β N φ (σ 3) U
      set y0 := Y (σ 0) U; set y1 := Y (σ 1) U; set y2 := Y (σ 2) U; set y3 := Y (σ 3) U
      have htele : c0 * c1 * c2 * c3 - y0 * y1 * y2 * y3 =
          (c0 - y0) * (c1 * c2 * c3) + (c1 - y1) * (y0 * c2 * c3) +
          (c2 - y2) * (y0 * y1 * c3) + (c3 - y3) * (y0 * y1 * y2) := by ring
      rw [htele]
      have hd : ∀ r : Fin 4, |centred s β N φ (σ r) U - Y (σ r) U| ≤ 4 * p_bad := fun r ↦ by
        rw [hcent_eq (σ r) U]; simpa using ha_bd (σ r)
      have hb3 : ∀ u v w : ℝ, |u| ≤ 2 → |v| ≤ 2 → |w| ≤ 2 → |u * v * w| ≤ 8 :=
        fun u v w hu hv hw ↦ by
          rw [abs_mul, abs_mul]
          have h1 := mul_le_mul hu hv (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul h1 hw (abs_nonneg _) (by norm_num)
          linarith
      have m0 : |(c0 - y0) * (c1 * c2 * c3)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have h := mul_le_mul (hd 0) (hb3 _ _ _ (hcent_bd (σ 1) U) (hcent_bd (σ 2) U)
          (hcent_bd (σ 3) U)) (abs_nonneg _) (by positivity)
        linarith
      have m1 : |(c1 - y1) * (y0 * c2 * c3)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have h := mul_le_mul (hd 1) (hb3 _ _ _ (hY_bd (σ 0) U) (hcent_bd (σ 2) U)
          (hcent_bd (σ 3) U)) (abs_nonneg _) (by positivity)
        linarith
      have m2 : |(c2 - y2) * (y0 * y1 * c3)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have h := mul_le_mul (hd 2) (hb3 _ _ _ (hY_bd (σ 0) U) (hY_bd (σ 1) U)
          (hcent_bd (σ 3) U)) (abs_nonneg _) (by positivity)
        linarith
      have m3 : |(c3 - y3) * (y0 * y1 * y2)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have h := mul_le_mul (hd 3) (hb3 _ _ _ (hY_bd (σ 0) U) (hY_bd (σ 1) U)
          (hY_bd (σ 2) U)) (abs_nonneg _) (by positivity)
        linarith
      have t1 := abs_add_le ((c0 - y0) * (c1 * c2 * c3) + (c1 - y1) * (y0 * c2 * c3) +
        (c2 - y2) * (y0 * y1 * c3)) ((c3 - y3) * (y0 * y1 * y2))
      have t2 := abs_add_le ((c0 - y0) * (c1 * c2 * c3) + (c1 - y1) * (y0 * c2 * c3))
        ((c2 - y2) * (y0 * y1 * c3))
      have t3 := abs_add_le ((c0 - y0) * (c1 * c2 * c3)) ((c1 - y1) * (y0 * c2 * c3))
      linarith
    have hshift4 : |ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U)| ≤ 128 * p_bad := by
      rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hprod_c_cont hprod_Y_cont]
      exact (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half
        (hprod_c_cont.sub hprod_Y_cont) (by positivity : (0 : ℝ) ≤ 128 * p_bad)
        hpt_diff).2.2.2.1
    have hexc4 : |ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U) -
        condExpectGood4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)| ≤ 64 * p_bad := by
      have hbd16 : ∀ U, |∏ i : Fin 4, Y (σ i) U| ≤ 16 := fun U ↦ by
        rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul (hY_bd (σ 0) U) (hY_bd (σ 1) U) (abs_nonneg _) (by norm_num)
        have h2 := mul_le_mul h1 (hY_bd (σ 2) U) (abs_nonneg _) (by norm_num)
        have h3 := mul_le_mul h2 (hY_bd (σ 3) U) (abs_nonneg _) (by norm_num)
        linarith
      have h := (ymExpect4D_indicator_excision_core_psuf hs β N hE hp_half hprod_Y_cont
        (by norm_num : (0 : ℝ) ≤ 16) hbd16).2.2.2.2.2
      linarith
    have hrew : ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
        condExpectGood4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U) =
        (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
          ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U)) +
        (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U) -
          condExpectGood4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)) := by ring
    rw [hrew]
    have htri := abs_add_le
      (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U))
      (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U) -
        condExpectGood4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U))
    linarith
  have hpair_prod : ∀ r0 r1 r2 r3 : Fin 4,
      |ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r0) U * centred s β N φ (σ r1) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r2) U * centred s β N φ (σ r3) U) -
        condSiteCovGood4D G s β N E φ (σ r0) (σ r1) *
          condSiteCovGood4D G s β N E φ (σ r2) (σ r3)| ≤
        192 * p_bad := by
    intro r0 r1 r2 r3
    set A1 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r0) U * centred s β N φ (σ r1) U)
    set A2 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r2) U * centred s β N φ (σ r3) U)
    set B1 := condSiteCovGood4D G s β N E φ (σ r0) (σ r1)
    set B2 := condSiteCovGood4D G s β N E φ (σ r2) (σ r3)
    have hrew : A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) := by ring
    rw [hrew]
    have htri := abs_add_le ((A1 - B1) * A2) (B1 * (A2 - B2))
    rw [abs_mul, abs_mul] at htri
    have m1 := mul_le_mul (hcov_pair (σ r0) (σ r1)) (hcov_bd (σ r2) (σ r3)).1
      (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (hcov_bd (σ r0) (σ r1)).2 (hcov_pair (σ r2) (σ r3))
      (abs_nonneg _) (by norm_num)
    linarith
  refine ⟨hcov_pair x₀ x₁, ?_⟩
  unfold connSiteCumulant4 condSiteCumulant4Good4D
  set D4 := ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
    condExpectGood4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)
  set P1 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 1) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 2) U * centred s β N φ (σ 3) U) -
    condSiteCovGood4D G s β N E φ (σ 0) (σ 1) * condSiteCovGood4D G s β N E φ (σ 2) (σ 3)
  set P2 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 2) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 3) U) -
    condSiteCovGood4D G s β N E φ (σ 0) (σ 2) * condSiteCovGood4D G s β N E φ (σ 1) (σ 3)
  set P3 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 3) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 2) U) -
    condSiteCovGood4D G s β N E φ (σ 0) (σ 3) * condSiteCovGood4D G s β N E φ (σ 1) (σ 2)
  have hrew : (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 1) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 2) U * centred s β N φ (σ 3) U) -
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 2) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 3) U) -
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 3) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 2) U)) -
    (condExpectGood4D G s β N E
        (fun U ↦ ∏ i : Fin 4, (φ (σ i) U - condExpectGood4D G s β N E (φ (σ i)))) -
      condSiteCovGood4D G s β N E φ (σ 0) (σ 1) * condSiteCovGood4D G s β N E φ (σ 2) (σ 3) -
      condSiteCovGood4D G s β N E φ (σ 0) (σ 2) * condSiteCovGood4D G s β N E φ (σ 1) (σ 3) -
      condSiteCovGood4D G s β N E φ (σ 0) (σ 3) * condSiteCovGood4D G s β N E φ (σ 1) (σ 2)) =
      D4 - P1 - P2 - P3 := by dsimp only [D4, P1, P2, P3, Y, μE]; ring
  rw [hrew]
  have t1 := abs_sub (D4 - P1 - P2) P3
  have t2 := abs_sub (D4 - P1) P2
  have t3 := abs_sub D4 P1
  linarith [h4_diff, hpair_prod 0 1 2 3, hpair_prod 0 2 1 3, hpair_prod 0 3 1 2]

/-! ## Section 1 (PSUF1). Super-polynomial spanning-cut-set excision along any divergent β -/

private lemma faithful_wilsonPlaq_abs_and_one_pos
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1) ∧ 0 < F.wilsonPlaq 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hone : F.wilsonPlaq 1 = (d : ℝ) := by
    have hud : (d : ℝ) - F.wilsonPlaq 1 = unitaryDefect (repToUnitaryHom F.rep 1) := rfl
    rw [map_one] at hud
    have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d) ℂ)
    change unitaryDefect (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 at h0
    rw [sub_self, frobNorm_zero] at h0
    linarith
  refine ⟨fun u ↦ ?_, by linarith⟩
  rw [hone]
  exact abs_charPlaq_le_dim G F.rep u

private lemma kappaBanachUV_pos_psuf : 0 < kappaBanachUV := by
  unfold kappaBanachUV kappaInf
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
  linarith

/-- **`PSUF1` (`spanningCutSet_rescaled_cumulant4_excision_tendsto_zero`).**
    Along any divergent coupling schedule `Tendsto β_sc atTop atTop` (`0 < ℓ_conf`, `0 < ε₀`),
    conditioning on `spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
    (dyadicConfBase M₁ m)` has complement weight eventually `≤ 1 / 2` and `Z_m ^ 4`-rescaled
    4-site cumulant excision error bounded by a deterministic sequence `ε_exc m → 0`. -/
theorem spanningCutSet_rescaled_cumulant4_excision_tendsto_zero
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf ε₀ : ℝ} (hℓ : 0 < ℓ_conf) (hε₀ : 0 < ε₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∃ ε_exc : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_exc m) ∧
      Tendsto ε_exc atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        let N_m := twoLoopTorusSide M₁ K m
        let R_m := dyadicConfBase M₁ m
        let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m R_m
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
            (Set.indicator E_mᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 ∧
        ∀ σ : Fin 4 → Site4D (cube4 N_m),
          Z_m ^ 4 *
            |connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                (plaqCubeCellField F_sc.wilsonPlaq) σ -
              condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
                (plaqCubeCellField F_sc.wilsonPlaq) σ| ≤ ε_exc m := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hκ : 0 < kappaBanachUV := kappaBanachUV_pos_psuf
  set C_lf : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hClf_pos : 0 < C_lf := by
    dsimp only [C_lf]
    have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  let p_tail : ℕ → ℝ := fun m ↦
    C_lf * Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ)))
  let ε_exc : ℕ → ℝ := fun m ↦
    768 * (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 * p_tail m
  have hZ_pos : ∀ m : ℕ, 0 < canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m := by
    intro m
    have ha := (twoLoopSpacing_properties hℓ hM₁).1 m
    unfold canonicalCubeScale
    positivity
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_exc m := fun m ↦ by
    dsimp only [ε_exc, p_tail]
    have hZ := hZ_pos m
    positivity
  have hp_zero : Tendsto p_tail atTop (𝓝 0) := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have harg_top : Tendsto (fun m : ℕ ↦ kappaBanachUV * (dyadicConfBase M₁ m : ℝ))
        atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hκ hM₁R) h2_top
      refine h1.congr fun m ↦ ?_
      unfold dyadicConfBase
      push_cast
      ring
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_top)
    simpa only [p_tail, mul_zero] using hexp0.const_mul C_lf
  have hε_zero : Tendsto ε_exc atTop (𝓝 0) := by
    let C₀ : ℝ := F_sc.c_R⁻¹ * ((M₁ : ℝ) / ℓ_conf) ^ 4
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial 17 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 17
    let A_c : ℝ := 768 * C₀ ^ 4 * C_lf * (Nat.factorial 17 : ℝ) /
      (kappaBanachUV * (M₁ : ℝ)) ^ 17
    have hmaj_zero : Tendsto (fun m : ℕ ↦ A_c * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A_c
    refine squeeze_zero hε_nn (fun m ↦ ?_) hmaj_zero
    have ha_eq : twoLoopSpacing ℓ_conf M₁ m = ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m) := by
      have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 m
      unfold dyadicConfBase at h1
      have hden : (M₁ : ℝ) * (2 : ℝ) ^ m ≠ 0 := by positivity
      push_cast at h1
      field_simp [hden] at h1 ⊢
      linarith
    have hZ_eq : canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m =
        C₀ * ((2 : ℝ) ^ m) ^ 4 := by
      unfold canonicalCubeScale
      rw [ha_eq, inv_div, div_pow, mul_pow]
      dsimp only [C₀]
      field_simp [hℓ.ne']
    have hR_eq : (dyadicConfBase M₁ m : ℝ) = (M₁ : ℝ) * (2 : ℝ) ^ m := by
      unfold dyadicConfBase; push_cast; ring
    have harg_pos : 0 < kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m) := by positivity
    have hexp_ge := Real.pow_div_factorial_le_exp
      (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) harg_pos.le 17
    have hexp_inv : Real.exp (-(kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m))) ≤
        (Nat.factorial 17 : ℝ) / (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) ^ 17 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos harg_pos 17), inv_mul_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith
    dsimp only [ε_exc, p_tail]
    rw [hZ_eq, hR_eq, mul_pow, ← pow_mul]
    calc 768 * (C₀ ^ 4 * ((2 : ℝ) ^ m) ^ 16) *
            (C_lf * Real.exp (-(kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m))))
        ≤ 768 * (C₀ ^ 4 * ((2 : ℝ) ^ m) ^ 16) *
            (C_lf * ((Nat.factorial 17 : ℝ) /
              (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) ^ 17)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_inv hClf_pos.le) (by positivity)
      _ = A_c * (1 / 2 : ℝ) ^ m := by
          dsimp only [A_c]
          have hne16 : ((2 : ℝ) ^ m) ^ 16 ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hneκ : (kappaBanachUV * (M₁ : ℝ)) ^ 17 ≠ 0 := by positivity
          rw [show kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m) =
            (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m by ring,
            mul_pow (kappaBanachUV * (M₁ : ℝ)) ((2 : ℝ) ^ m) 17,
            pow_succ ((2 : ℝ) ^ m) 16, one_div, inv_pow]
          field_simp [hne16, hne2, hneκ]
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos F_sc
  refine ⟨ε_exc, hε_nn, hε_zero, ?_⟩
  filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top,
    hp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hhlf hp_le
  have hR1 : 1 ≤ dyadicConfBase M₁ m := by
    unfold dyadicConfBase
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hM₁
  have hbad_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      ((spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
        (dyadicConfBase M₁ m))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_tail m :=
    hhlf (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m)
      (dyadicConfBase M₁ m) rfl hR1
  have hbad_half : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      ((spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
        (dyadicConfBase M₁ m))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 1 / 2 :=
    hbad_le.trans hp_le
  refine ⟨hbad_half, fun σ ↦ ?_⟩
  have hE_meas : MeasurableSet
      (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m)) :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  have hexc := (ymExpect4D_goodEvent_excision_cov2_and_cumulant4 hs_cont (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m))
    (fun z ↦ continuous_plaqCubeCellField hs_cont z)
    (fun z v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq z v U)
    (fun z U ↦ abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos z U)
    hE_meas hbad_half (σ 0) (σ 1) σ).2
  have hZ4_nn : 0 ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 :=
    pow_nonneg (hZ_pos m).le 4
  calc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 *
          |connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField F_sc.wilsonPlaq) σ -
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (plaqCubeCellField F_sc.wilsonPlaq) σ|
      ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 *
          (768 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            ((spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
              (dyadicConfBase M₁ m))ᶜ.indicator fun _ ↦ (1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexc hZ4_nn
    _ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 * (768 * p_tail m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad_le (by norm_num)) hZ4_nn
    _ = ε_exc m := by dsimp only [ε_exc]; ring

/-! ## Section 2 (PSUF2). Good-event conditional planar-square box weld to UV-window hUrs -/

/-- Spanning-cut-set-conditioned planar-square 4-site cumulant hypothesis at physical octave `s₀`:
    asks only for `1 / 8` approximation on the small-field-conditioned ensemble
    `condSiteCumulant4Good4D` over `spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)`,
    leaving large-field excision entirely to `PSUF1`. -/
def SpanningCutSetCondPlanarSquareBoxHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (s₀ : ℕ) (ε₀ g_floor : ℝ) (g_eff : ℕ → ℝ),
    0 < ε₀ ∧ 0 < g_floor ∧
    ∀ᶠ m : ℕ in atTop,
      let N_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |Z_m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) -
          ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 8 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L_sc)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)

/-- **`PSUF2` (`faithfulUVBoxCumulant4_of_spanningCutSet_condBox`).**
    Along any divergent schedule `Tendsto β_sc atTop atTop`,
    `SpanningCutSetCondPlanarSquareBoxHyp` implies `FaithfulUVBoxCumulant4Hyp` by absorbing the
    super-polynomially vanishing spanning-cut-set excision error (`PSUF1`) into `1/8 + 1/8 = 1/4`.
-/
theorem faithfulUVBoxCumulant4_of_spanningCutSet_condBox
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hcond : SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc) :
    FaithfulUVBoxCumulant4Hyp L_sc F_sc hℓ M₁ K β_sc := by
  obtain ⟨s₀, ε₀, g_floor, g_eff, hε₀, hg_floor, hev_cond⟩ := hcond
  obtain ⟨ε_exc, _, hε_zero, hev_exc⟩ :=
    spanningCutSet_rescaled_cumulant4_excision_tendsto_zero (M₁ := M₁) F_sc hℓ hε₀ K hβ_top
  set r₀ : ℝ := uvOctaveScale ℓ_conf s₀ / 20
  have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
  have hd_pos : 0 < simpleLieDim L_sc :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc)
  have hpu1 := planar_square_48_wick_budget_reconciles_ymFreeUrsell4 hd_pos hr₀
  have hU_pos : 0 < ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) := by
    rw [← hpu1.2.2.2.2.2.1]
    have hdR : (0 : ℝ) < (simpleLieDim L_sc : ℝ) := Nat.cast_pos.mpr hd_pos
    have hbud : (0 : ℝ) < (wickSquare48TotalBudget : ℝ) := by
      rw [hpu1.2.2.2.1]
      norm_num
    positivity
  set η_margin : ℝ :=
    (1 / 8 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * g_floor ^ 4)
  have hη_pos : 0 < η_margin := by dsimp only [η_margin]; positivity
  refine ⟨s₀, g_floor, g_eff, hg_floor, ?_⟩
  filter_upwards [hev_cond, hev_exc, hε_zero.eventually (Iic_mem_nhds hη_pos)]
    with m ⟨hgm, hcond_m⟩ ⟨_, hexc_m⟩ hε_le
  refine ⟨hgm, fun x hx ↦ ?_⟩
  have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
    have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg_floor.le hgm 4
    have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
      calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
        _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (g_eff m) ^ 4 := by ring
    rwa [h2] at h1
  set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
  set N_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
  set σ_x : Fin 4 → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)
  have hdiff_exc :
      |Z_m ^ 4 * connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (plaqCubeCellField F_sc.wilsonPlaq) σ_x -
        Z_m ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) σ_x| ≤ η_margin := by
    have hZ4_nn : 0 ≤ Z_m ^ 4 := by
      have hsq : Z_m ^ 4 = (Z_m ^ 2) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
    rw [← mul_sub, abs_mul, abs_of_nonneg hZ4_nn]
    exact (hexc_m σ_x).trans hε_le
  have hmargin_le : η_margin ≤
      (1 / 8 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
    dsimp only [η_margin]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hg4_ge hU_pos.le) (by norm_num)
  have hcond_x := hcond_m x hx
  have htri := abs_add_le
    (Z_m ^ 4 * connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        (plaqCubeCellField F_sc.wilsonPlaq) σ_x -
      Z_m ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
        (plaqCubeCellField F_sc.wilsonPlaq) σ_x)
    (Z_m ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
        (plaqCubeCellField F_sc.wilsonPlaq) σ_x -
      ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- **`PSUF2` (`hUrs_uvWindow_of_spanningCutSet_condBox`).**
    Discharges the exact `hUrs` clause of `CoverUVWindowGoodEventTwoLoopLayer2AHyp` and
    `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` from `Tendsto β_sc atTop atTop` and
    `SpanningCutSetCondPlanarSquareBoxHyp`. -/
theorem hUrs_uvWindow_of_spanningCutSet_condBox
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hcond : SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  faithful_cover_hUrsell4_lb_of_uv_pointwise_box L_sc F_sc hℓ M₁ K β_sc
    (faithfulUVBoxCumulant4_of_spanningCutSet_condBox L_sc F_sc hℓ M₁ K hβ_top hcond)

/-! ## Section 3 (PSUF3). Multiscale dyadic scale cancellation and non-abelian contrast -/

/-- **`PSUF3` (`dyadic_step_cancels_canonicalCubeScale_pow4`).**
    Across `m - s₀` dyadic RG steps (`s₀ ≤ m`), `((1 / 16) ^ (m - s₀)) ^ 4` cancels the fine-rung
    fourth power `(canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4` onto the `m`-free
    physical-octave prefactor `(canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) s₀) ^ 4`. -/
theorem dyadic_step_cancels_canonicalCubeScale_pow4
    (c_R : ℝ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {s₀ m : ℕ} (hsm : s₀ ≤ m) :
    ((1 / 16 : ℝ) ^ (m - s₀)) ^ 4 *
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 =
      (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) s₀) ^ 4 := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_m : twoLoopSpacing ℓ_conf M₁ m = ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m) := by
    have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 m
    unfold dyadicConfBase at h1
    have hden : (M₁ : ℝ) * (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast at h1
    field_simp [hden] at h1 ⊢
    linarith
  have ha_s : twoLoopSpacing ℓ_conf M₁ s₀ = ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ s₀) := by
    have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 s₀
    unfold dyadicConfBase at h1
    have hden : (M₁ : ℝ) * (2 : ℝ) ^ s₀ ≠ 0 := by positivity
    push_cast at h1
    field_simp [hden] at h1 ⊢
    linarith
  have hexp : (2 : ℝ) ^ (m - s₀) * (2 : ℝ) ^ s₀ = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hsm]
  have h16 : (1 / 16 : ℝ) ^ (m - s₀) = (((2 : ℝ) ^ (m - s₀)) ^ 4)⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul, mul_comm (m - s₀) 4, pow_mul]
    norm_num
  have h1 : (1 / 16 : ℝ) ^ (m - s₀) *
      canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m =
      canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) s₀ := by
    unfold canonicalCubeScale
    rw [ha_m, ha_s, h16, inv_div, inv_div, div_pow, div_pow, ← hexp,
      show (M₁ : ℝ) * ((2 : ℝ) ^ (m - s₀) * (2 : ℝ) ^ s₀) =
        (2 : ℝ) ^ (m - s₀) * ((M₁ : ℝ) * (2 : ℝ) ^ s₀) by ring, mul_pow]
    have hne : ((2 : ℝ) ^ (m - s₀)) ^ 4 ≠ 0 := by positivity
    field_simp [hne, hℓ.ne']
  rw [← mul_pow, h1]

/-- **`PSUF3` (`nonAbelian_physicalOctave_vs_abelian_bare_coupling`).**
    Non-abelian running-octave coupling permanence vs abelian `b₀ = 0` bare-coupling collapse:
    at any fixed physical octave `s₀` with `0 < β_cross`, the `m`-free physical-octave coupling
    fourth power `(1 / (2 * sqrt(F_sc.c_R * (β_cross + s₀ * c₁ * log 2)))) ^ 4` is strictly
    positive, whereas along any divergent bare schedule `Tendsto β_sc atTop atTop` without
    one-loop RG subtraction, `(1 / (2 * sqrt(F_sc.c_R * β_sc m))) ^ 4 → 0`. -/
theorem nonAbelian_physicalOctave_vs_abelian_bare_coupling
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {β_cross : ℝ} (hβc : 0 < β_cross) (s₀ : ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    0 < (1 / (2 * Real.sqrt
        (F_sc.c_R * (β_cross + (s₀ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2))))) ^ 4 ∧
    Tendsto (fun m : ℕ ↦ (1 / (2 * Real.sqrt (F_sc.c_R * β_sc m))) ^ 4) atTop (𝓝 0) := by
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc1_nn : 0 ≤ faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    have hfin : (0 : ℝ) ≤ (Module.finrank ℝ F_sc.lieAlg : ℝ) := Nat.cast_nonneg _
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < F_sc.c_R *
      (β_cross + (s₀ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2)) := by
    have hs_nn : 0 ≤ (s₀ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by positivity
    exact mul_pos hcR (by linarith)
  refine ⟨by positivity, ?_⟩
  have hprod_top : Tendsto (fun m : ℕ ↦ F_sc.c_R * β_sc m) atTop atTop :=
    Tendsto.const_mul_atTop hcR hβ_top
  have hinv_zero : Tendsto (fun m : ℕ ↦ (F_sc.c_R * β_sc m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hprod_top
  have hsq_zero : Tendsto (fun m : ℕ ↦ (1 / 16 : ℝ) * ((F_sc.c_R * β_sc m)⁻¹) ^ 2)
      atTop (𝓝 0) := by
    have h := (hinv_zero.pow 2).const_mul (1 / 16 : ℝ)
    rwa [zero_pow two_ne_zero, mul_zero] at h
  refine hsq_zero.congr' ?_
  filter_upwards [hprod_top.eventually_gt_atTop (0 : ℝ)] with m hm
  have hsq : Real.sqrt (F_sc.c_R * β_sc m) ^ 2 = F_sc.c_R * β_sc m := Real.sq_sqrt hm.le
  have h4 : (2 * Real.sqrt (F_sc.c_R * β_sc m)) ^ 4 = 16 * (F_sc.c_R * β_sc m) ^ 2 := by
    calc (2 * Real.sqrt (F_sc.c_R * β_sc m)) ^ 4
        = 16 * (Real.sqrt (F_sc.c_R * β_sc m) ^ 2) ^ 2 := by ring
      _ = 16 * (F_sc.c_R * β_sc m) ^ 2 := by rw [hsq]
  rw [div_pow, one_pow, h4]
  field_simp [hm.ne']

/-! ## Section 4 (PSUF4). Unit-cube 16-vertex locality and unconditional β = 0 refutation -/

/-- Membership in the 16 vertices `{x μ, x μ + 1}⁴` of the unit hypercube based at `x`. -/
def inUnitCubeVerts4D {N : Fin 4 → ℕ} (x y : Site4D N) : Prop :=
  ∀ μ : Fin 4, y μ = x μ ∨ y μ = x μ + 1

/-- **`PSUF4` (`plaqCubeCellField_congr_unitCubeVerts`).**
    `plaqCubeCellField s x` reads exclusively the 64 links whose base site lies in
    `inUnitCubeVerts4D x`. -/
theorem plaqCubeCellField_congr_unitCubeVerts
    {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, inUnitCubeVerts4D x e.1 → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  have hcs : ∀ ε : Fin 4 → Bool, inUnitCubeVerts4D x (cubeShiftSite x ε) := by
    intro ε μ
    rw [cubeShiftSite_apply]
    cases ε μ <;> simp
  have hsh : ∀ (ε : Fin 4 → Bool) (c : Fin 4), ε c = false →
      inUnitCubeVerts4D x (shiftSite4D (cubeShiftSite x ε) c) := by
    intro ε c hc μ
    unfold shiftSite4D
    by_cases hμ : μ = c
    · subst hμ
      rw [Function.update_self, cubeShiftSite_apply, hc]
      simp
    · rw [Function.update_of_ne hμ]
      exact hcs ε μ
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rcases f with ⟨⟨ε, pq⟩, ha, hb⟩
  simp only [plaquetteHolonomy4D]
  rw [hUV _ (hcs ε), hUV _ (hsh ε pq.1.1 ha), hUV _ (hsh ε pq.1.2 hb), hUV _ (hcs ε)]

/-- **`PSUF4` (`ymExpect4D_zero_disjoint_link_mul_4D`).**
    At `β = 0`, product Haar measure `linkHaar4D G N` factorizes the Wilson expectation of any
    product `A * B` when `A` reads only `P`-links and `B` reads only `(¬ P)`-links. -/
theorem ymExpect4D_zero_disjoint_link_mul_4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (P : Link4D N → Prop) {A B : (Link4D N → G) → ℝ}
    (_hA : Continuous A) (_hB : Continuous B)
    (hA_supp : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → A U = A V)
    (hB_supp : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → B U = B V) :
    ymExpect4D G s 0 N (fun U ↦ A U * B U) =
      ymExpect4D G s 0 N A * ymExpect4D G s 0 N B := by
  classical
  let InT := {e : Link4D N // P e} → G
  let OutT := {e : Link4D N // ¬ P e} → G
  let μ_in : Measure InT := Measure.pi fun _ ↦ probHaar G
  let μ_out : Measure OutT := Measure.pi fun _ ↦ probHaar G
  have hprob_in : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have hprob_out : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  let me : (Link4D N → G) ≃ᵐ InT × OutT :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  let heqv : (Link4D N → G) ≃ₜ InT × OutT :=
    Homeomorph.piEquivPiSubtypeProd P (fun _ : Link4D N ↦ G)
  have _hme_cont : Continuous (fun p : InT × OutT ↦ (me.symm p : Link4D N → G)) :=
    heqv.symm.continuous
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G N) := by
    unfold linkHaar4D μ_in μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D N ↦ probHaar G) P).symm
  let A_in : InT → ℝ := fun u_in ↦ A (me.symm (u_in, fun _ ↦ 1))
  let B_out : OutT → ℝ := fun w_out ↦ B (me.symm (fun _ ↦ 1, w_out))
  have hA_eq : ∀ p : InT × OutT, A (me.symm p) = A_in p.1 := by
    rintro ⟨u_in, w_out⟩
    dsimp only [A_in]
    refine hA_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have hB_eq : ∀ p : InT × OutT, B (me.symm p) = B_out p.2 := by
    rintro ⟨u_in, w_out⟩
    dsimp only [B_out]
    refine hB_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have huniv_in : μ_in.real Set.univ = 1 :=
    @probReal_univ InT _ μ_in hprob_in
  have huniv_out : μ_out.real Set.univ = 1 :=
    @probReal_univ OutT _ μ_out hprob_out
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one, div_one, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map, me.symm.measurableEmbedding.integral_map]
  have hprod_fn : (fun p : InT × OutT ↦ A (me.symm p) * B (me.symm p)) =
      fun p ↦ A_in p.1 * B_out p.2 := by
    funext p; rw [hA_eq p, hB_eq p]
  have hA_fn : (fun p : InT × OutT ↦ A (me.symm p)) = fun p ↦ A_in p.1 * (1 : ℝ) := by
    funext p; rw [hA_eq p, mul_one]
  have hB_fn : (fun p : InT × OutT ↦ B (me.symm p)) = fun p ↦ (1 : ℝ) * B_out p.2 := by
    funext p; rw [hB_eq p, one_mul]
  rw [hprod_fn, hA_fn, hB_fn,
    MeasureTheory.integral_prod_mul A_in B_out,
    MeasureTheory.integral_prod_mul A_in (fun _ : OutT ↦ (1 : ℝ)),
    MeasureTheory.integral_prod_mul (fun _ : InT ↦ (1 : ℝ)) B_out,
    MeasureTheory.integral_const, MeasureTheory.integral_const,
    huniv_out, huniv_in]
  simp only [smul_eq_mul, mul_one, one_mul]

/-- **`PSUF4` (`ymExpect4D_zero_isolated_first_cumulant4_eq_zero`).**
    At `β = 0`, whenever `φ (σ 0)` reads only `P`-links while `φ (σ 1)`, `φ (σ 2)`, `φ (σ 3)` read
    only `(¬ P)`-links, all four terms of `connSiteCumulant4 G s 0 N φ σ` factorize through
    `ymExpect4D G s 0 N (centred s 0 N φ (σ 0)) = 0`, so `connSiteCumulant4 G s 0 N φ σ = 0`. -/
theorem ymExpect4D_zero_isolated_first_cumulant4_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hφ_cont : ∀ x : Site4D N, Continuous (φ x))
    (hφ_cov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (P : Link4D N → Prop) (σ : Fin 4 → Site4D N)
    (h0 : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → φ (σ 0) U = φ (σ 0) V)
    (h1 : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → φ (σ 1) U = φ (σ 1) V)
    (h2 : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → φ (σ 2) U = φ (σ 2) V)
    (h3 : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → φ (σ 3) U = φ (σ 3) V) :
    connSiteCumulant4 G s 0 N φ σ = 0 := by
  let ψ := centred s 0 N φ
  have hψ_cont : ∀ x : Site4D N, Continuous (ψ x) :=
    fun x ↦ (hφ_cont x).sub continuous_const
  have hψ0_mean : ymExpect4D G s 0 N (ψ (σ 0)) = 0 :=
    ymExpect4D_centred_eq_zero hs 0 N hφ_cont hφ_cov (σ 0)
  have h0' : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → ψ (σ 0) U = ψ (σ 0) V :=
    fun U V h ↦ by dsimp only [ψ]; unfold centred; rw [h0 U V h]
  have h1' : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → ψ (σ 1) U = ψ (σ 1) V :=
    fun U V h ↦ by dsimp only [ψ]; unfold centred; rw [h1 U V h]
  have h2' : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → ψ (σ 2) U = ψ (σ 2) V :=
    fun U V h ↦ by dsimp only [ψ]; unfold centred; rw [h2 U V h]
  have h3' : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → ψ (σ 3) U = ψ (σ 3) V :=
    fun U V h ↦ by dsimp only [ψ]; unfold centred; rw [h3 U V h]
  have h4_eq : ymExpect4D G s 0 N (fun U ↦ ∏ i : Fin 4, ψ (σ i) U) = 0 := by
    have hp : (fun U ↦ ∏ i : Fin 4, ψ (σ i) U) =
        fun U ↦ ψ (σ 0) U * (ψ (σ 1) U * ψ (σ 2) U * ψ (σ 3) U) := by
      funext U; simp only [Fin.prod_univ_four]; ring
    rw [hp, ymExpect4D_zero_disjoint_link_mul_4D s P
      (A := ψ (σ 0)) (B := fun U ↦ ψ (σ 1) U * ψ (σ 2) U * ψ (σ 3) U)
      (hψ_cont (σ 0))
      (((hψ_cont (σ 1)).mul (hψ_cont (σ 2))).mul (hψ_cont (σ 3))) h0'
      (fun U V h ↦ by rw [h1' U V h, h2' U V h, h3' U V h]),
      hψ0_mean, zero_mul]
  have h01 : ymExpect4D G s 0 N (fun U ↦ ψ (σ 0) U * ψ (σ 1) U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul_4D s P (hψ_cont (σ 0)) (hψ_cont (σ 1)) h0' h1',
      hψ0_mean, zero_mul]
  have h02 : ymExpect4D G s 0 N (fun U ↦ ψ (σ 0) U * ψ (σ 2) U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul_4D s P (hψ_cont (σ 0)) (hψ_cont (σ 2)) h0' h2',
      hψ0_mean, zero_mul]
  have h03 : ymExpect4D G s 0 N (fun U ↦ ψ (σ 0) U * ψ (σ 3) U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul_4D s P (hψ_cont (σ 0)) (hψ_cont (σ 3)) h0' h3',
      hψ0_mean, zero_mul]
  unfold connSiteCumulant4
  change ymExpect4D G s 0 N (fun U ↦ ∏ i : Fin 4, ψ (σ i) U) -
      ymExpect4D G s 0 N (fun U ↦ ψ (σ 0) U * ψ (σ 1) U) *
        ymExpect4D G s 0 N (fun U ↦ ψ (σ 2) U * ψ (σ 3) U) -
      ymExpect4D G s 0 N (fun U ↦ ψ (σ 0) U * ψ (σ 2) U) *
        ymExpect4D G s 0 N (fun U ↦ ψ (σ 1) U * ψ (σ 3) U) -
      ymExpect4D G s 0 N (fun U ↦ ψ (σ 0) U * ψ (σ 3) U) *
        ymExpect4D G s 0 N (fun U ↦ ψ (σ 1) U * ψ (σ 2) U) = 0
  rw [h4_eq, h01, h02, h03]
  ring

private lemma zmod_ne_zero_one_neg_one_of_abs_window
    {M : ℕ} {d : ℤ} (hlo : 2 ≤ |d|) (hhi : |d| ≤ (M : ℤ) - 2) :
    ((d : ℤ) : ZMod M) ≠ 0 ∧
    ((d - 1 : ℤ) : ZMod M) ≠ 0 ∧
    ((d + 1 : ℤ) : ZMod M) ≠ 0 := by
  have hnodvd : ∀ w : ℤ, 1 ≤ |w| → |w| < (M : ℤ) → ((w : ℤ) : ZMod M) ≠ 0 := by
    intro w hw1 hwM hzero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hdvd_abs : (M : ℤ) ∣ |w| := by
      rcases le_or_gt 0 w with hw | hw
      · rwa [abs_of_nonneg hw]
      · rw [abs_of_neg hw]
        exact dvd_neg.mpr hzero
    have hpos : 0 < |w| := by omega
    have hle := Int.le_of_dvd hpos hdvd_abs
    omega
  have h1 : 1 ≤ |d| ∧ |d| < (M : ℤ) := by omega
  have h2 : 1 ≤ |d - 1| ∧ |d - 1| < (M : ℤ) := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hlo hhi
      rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg hd] at hlo hhi
      rw [abs_of_neg (by omega)]
      omega
  have h3 : 1 ≤ |d + 1| ∧ |d + 1| < (M : ℤ) := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hlo hhi
      rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg hd] at hlo hhi
      rw [abs_of_neg (by omega)]
      omega
  exact ⟨hnodvd d h1.1 h1.2, hnodvd (d - 1) h2.1 h2.2, hnodvd (d + 1) h3.1 h3.2⟩

private lemma disjoint_inUnitCubeVerts4D_of_euclidSep
    {M : ℕ} [NeZero M] {a δ R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 < R)
    (ha_δ : 6 * a ≤ δ) (hR_box : 2 * R + 4 * a < (M : ℝ) * a)
    {u v : Spacetime4} (hu : euclidNormSq4 u ≤ R ^ 2) (hv : euclidNormSq4 v ≤ R ^ 2)
    (hsep : δ ^ 2 ≤ euclidNormSq4 (v - u)) :
    ∀ y : Site4D (cube4 M),
      inUnitCubeVerts4D (idxSite (cube4 M) (fun μ ↦ ⌊u μ / a⌋)) y →
      inUnitCubeVerts4D (idxSite (cube4 M) (fun μ ↦ ⌊v μ / a⌋)) y → False := by
  have hex_μ : ∃ μ : Fin 4, (δ / 2) ^ 2 ≤ (v μ - u μ) ^ 2 := by
    by_contra hno
    have hlt : ∀ μ : Fin 4, (v μ - u μ) ^ 2 < (δ / 2) ^ 2 :=
      fun μ ↦ lt_of_not_ge fun hge ↦ hno ⟨μ, hge⟩
    rw [euclidNormSq4_eq] at hsep
    simp only [Pi.sub_apply] at hsep
    linarith [hlt 0, hlt 1, hlt 2, hlt 3]
  obtain ⟨μ, hμ_sq⟩ := hex_μ
  have hdiff_lo : δ / 2 ≤ |v μ - u μ| := by
    have h1 : |δ / 2| ≤ |v μ - u μ| := sq_le_sq.mp hμ_sq
    rwa [abs_of_pos (half_pos hδ)] at h1
  have hu_abs : |u μ| ≤ R := by
    have h1 : (u μ) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (u ν)) (Finset.mem_univ μ)).trans hu
    have h2 : |u μ| ≤ |R| := sq_le_sq.mp h1
    rwa [abs_of_pos hR] at h2
  have hv_abs : |v μ| ≤ R := by
    have h1 : (v μ) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (v ν)) (Finset.mem_univ μ)).trans hv
    have h2 : |v μ| ≤ |R| := sq_le_sq.mp h1
    rwa [abs_of_pos hR] at h2
  have hdiff_hi : |v μ - u μ| ≤ 2 * R := by
    calc |v μ - u μ| ≤ |v μ| + |u μ| := abs_sub _ _
      _ ≤ R + R := add_le_add hv_abs hu_abs
      _ = 2 * R := by ring
  set ku : ℤ := ⌊u μ / a⌋
  set kv : ℤ := ⌊v μ / a⌋
  set d : ℤ := kv - ku
  have hu_fl : (ku : ℝ) * a ≤ u μ ∧ u μ < ((ku : ℝ) + 1) * a := by
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ ha).mp (Int.floor_le (u μ / a))
    · exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (u μ / a))
  have hv_fl : (kv : ℝ) * a ≤ v μ ∧ v μ < ((kv : ℝ) + 1) * a := by
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ ha).mp (Int.floor_le (v μ / a))
    · exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (v μ / a))
  have hd_cast : (d : ℝ) = (kv : ℝ) - (ku : ℝ) := by dsimp only [d]; push_cast; ring
  have hd_abs_lt : |v μ - u μ| < (|(d : ℝ)| + 1) * a := by
    have h1 : v μ - u μ < ((d : ℝ) + 1) * a := by rw [hd_cast]; nlinarith [hv_fl.2, hu_fl.1]
    have h2 : -(((d : ℝ)) * a) - a < -(v μ - u μ) := by rw [hd_cast]; nlinarith [hv_fl.1, hu_fl.2]
    rcases le_or_gt 0 (v μ - u μ) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      have hle : (d : ℝ) ≤ |(d : ℝ)| := le_abs_self _
      nlinarith
    · rw [abs_of_neg hneg]
      have hle : -(d : ℝ) ≤ |(d : ℝ)| := neg_le_abs _
      nlinarith
  have hd_abs_gt : |(d : ℝ)| * a ≤ |v μ - u μ| + a := by
    have h1 : (d : ℝ) * a - a < v μ - u μ := by rw [hd_cast]; nlinarith [hv_fl.1, hu_fl.2]
    have h2 : -(d : ℝ) * a - a < -(v μ - u μ) := by rw [hd_cast]; nlinarith [hv_fl.2, hu_fl.1]
    rcases le_or_gt 0 (d : ℝ) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      linarith [le_abs_self (v μ - u μ)]
    · rw [abs_of_neg hneg]
      linarith [neg_le_abs (v μ - u μ)]
  have hd_ge2 : 2 ≤ |d| := by
    have hreal : (2 : ℝ) < |(d : ℝ)| := by nlinarith
    rw [← Int.cast_abs] at hreal
    have hlt_int : (1 : ℤ) < |d| := by
      by_contra hle
      have hc : ((|d| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hle
      linarith
    omega
  have hd_leM : |d| ≤ (M : ℤ) - 2 := by
    have hmul : |(d : ℝ)| * a < ((M : ℝ) - 2) * a := by linarith
    have hreal : |(d : ℝ)| < (M : ℝ) - 2 := lt_of_mul_lt_mul_right hmul ha.le
    have hlt_int : |d| < (M : ℤ) - 1 := by
      by_contra hge
      have hc : ((M : ℤ) - 1 : ℝ) ≤ ((|d| : ℤ) : ℝ) := by exact_mod_cast not_lt.mp hge
      rw [Int.cast_abs] at hc
      push_cast at hc
      linarith
    omega
  obtain ⟨hne0, hne1, hnen1⟩ :=
    zmod_ne_zero_one_neg_one_of_abs_window (M := cube4 M μ) hd_ge2 (by simpa [cube4] using hd_leM)
  intro y hyu hyv
  have hu_y := hyu μ
  have hv_y := hyv μ
  dsimp only [idxSite] at hu_y hv_y
  rcases hu_y with h1 | h1 <;> rcases hv_y with h2 | h2
  · apply hne0
    have heq : (kv : ZMod (cube4 M μ)) = (ku : ZMod (cube4 M μ)) := h2.symm.trans h1
    dsimp only [d]; push_cast; rw [heq, sub_self]
  · apply hnen1
    have heq : (kv : ZMod (cube4 M μ)) + 1 = (ku : ZMod (cube4 M μ)) := h2.symm.trans h1
    dsimp only [d]; push_cast
    calc (kv : ZMod (cube4 M μ)) - (ku : ZMod (cube4 M μ)) + 1 =
          ((kv : ZMod (cube4 M μ)) + 1) - (ku : ZMod (cube4 M μ)) := by ring
      _ = 0 := by rw [heq, sub_self]
  · apply hne1
    have heq : (kv : ZMod (cube4 M μ)) = (ku : ZMod (cube4 M μ)) + 1 := h2.symm.trans h1
    dsimp only [d]; push_cast; rw [heq]; ring
  · apply hne0
    have heq : (kv : ZMod (cube4 M μ)) + 1 = (ku : ZMod (cube4 M μ)) + 1 := h2.symm.trans h1
    have heq' : (kv : ZMod (cube4 M μ)) = (ku : ZMod (cube4 M μ)) := add_right_cancel heq
    dsimp only [d]; push_cast; rw [heq', sub_self]

/-- **`PSUF4` (`zero_beta_ursellCumulant4_eventually_zero_all_quadruples`).**
    At zero coupling `β_sc = fun _ ↦ 0` (`0 < ℓ_conf`, `Tendsto K atTop atTop`), for **every**
    `T₀ : SeparatedTestQuadruple4D`, the rescaled 4-point continuum-paired Ursell cumulant
    `ursellCumulant4 (faithfulRescaledCubeFam ... (fun _ ↦ 0) ... m) T₀` vanishes eventually. -/
theorem zero_beta_ursellCumulant4_eventually_zero_all_quadruples
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (T₀ : SeparatedTestQuadruple4D) :
    ∀ᶠ m : ℕ in atTop,
      ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          (fun _ ↦ (0 : ℝ)) (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀ =
        0 := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) := ha_props.2.2.2
  have hbox_top : Tendsto
      (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop atTop := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 * ℓ_conf) * (2 : ℝ) ^ (K m)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK_top)
    refine h2_top.congr fun m ↦ ?_
    have h1 := ha_props.2.1 m
    unfold twoLoopTorusSide
    push_cast
    exact (calc (2 : ℝ) * (2 ^ K m * (dyadicConfBase M₁ m : ℝ)) * twoLoopSpacing ℓ_conf M₁ m
        = (2 : ℝ) * 2 ^ K m * ((dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) := by ring
      _ = (2 : ℝ) * 2 ^ K m * ℓ_conf := by rw [h1]
      _ = (2 * ℓ_conf) * (2 : ℝ) ^ K m := by ring).symm
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hF_sep : IsOffDiagWithSep 4 T₀.δ T₀.R
      (T₀.subProd (Function.Embedding.refl (Fin 4))).1 :=
    schwartzProdOfCpt_isOffDiagWithSep 4 (fun k ↦ T₀.f (Function.Embedding.refl (Fin 4) k))
      T₀.hδ T₀.hR (fun k v hv ↦ T₀.hf_bdd k v hv)
      (fun i j hij u v hu hv ↦ T₀.hf_sep i j hij u v hu hv)
  filter_upwards [ha_zero.eventually (Iic_mem_nhds (div_pos T₀.hδ (by norm_num : (0 : ℝ) < 6))),
    ha_zero.eventually (Iic_mem_nhds one_pos),
    hbox_top.eventually_gt_atTop (2 * T₀.R + 4)] with m ha_leδ ha_le1 hbox_gt
  set N_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
  have ha_pos : 0 < a_m := ha_props.1 m
  have ha6 : 6 * a_m ≤ T₀.δ := by linarith
  have hR_box : 2 * T₀.R + 4 * a_m < (N_m : ℝ) * a_m := by linarith
  change ursellCumulant4
    (latS F_sc.wilsonPlaq 0 (cube4 N_m) a_m
      (aff Z_m (fieldMean F_sc.wilsonPlaq 0 (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq))
        (plaqCubeCellField F_sc.wilsonPlaq))) T₀ = 0
  rw [ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 hs_cont 0 (cube4 N_m)
    a_m Z_m (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y ↦ continuous_plaqCubeCellField hs_cont y)
    (fun y v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq y v U) T₀]
  have hint0 : (∫ x : SpacetimeN 4,
      (T₀.subProd (Function.Embedding.refl (Fin 4))).1 x *
        (connSiteCumulant4 G_sc F_sc.wilsonPlaq 0 (cube4 N_m)
          (plaqCubeCellField F_sc.wilsonPlaq)
          (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) : ℂ)) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hFx : (T₀.subProd (Function.Embedding.refl (Fin 4))).1 x = 0
    · simp [hFx]
    · obtain ⟨hbdd, hoff⟩ := hF_sep.2.2 x hFx
      set σ_x : Fin 4 → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)
      let P : Link4D (cube4 N_m) → Prop := fun e ↦ inUnitCubeVerts4D (σ_x 0) e.1
      have hdisj : ∀ j : Fin 4, j ≠ 0 → ∀ e : Link4D (cube4 N_m),
          inUnitCubeVerts4D (σ_x j) e.1 → ¬ P e := by
        intro j hj e hej he0
        have hsep0j : T₀.δ ^ 2 ≤ euclidNormSq4 (x j - x 0) := hoff j 0 hj
        exact disjoint_inUnitCubeVerts4D_of_euclidSep ha_pos T₀.hδ T₀.hR ha6 hR_box
          (hbdd 0) (hbdd j) hsep0j e.1 he0 hej
      have hcum0 : connSiteCumulant4 G_sc F_sc.wilsonPlaq 0 (cube4 N_m)
          (plaqCubeCellField F_sc.wilsonPlaq) σ_x = 0 :=
        ymExpect4D_zero_isolated_first_cumulant4_eq_zero hs_cont
          (fun y ↦ continuous_plaqCubeCellField hs_cont y)
          (fun y v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq y v U) P σ_x
          (fun U V h ↦ plaqCubeCellField_congr_unitCubeVerts F_sc.wilsonPlaq (σ_x 0) U V h)
          (fun U V h ↦ plaqCubeCellField_congr_unitCubeVerts F_sc.wilsonPlaq (σ_x 1) U V
            fun e he ↦ h e (hdisj 1 (by decide) e he))
          (fun U V h ↦ plaqCubeCellField_congr_unitCubeVerts F_sc.wilsonPlaq (σ_x 2) U V
            fun e he ↦ h e (hdisj 2 (by decide) e he))
          (fun U V h ↦ plaqCubeCellField_congr_unitCubeVerts F_sc.wilsonPlaq (σ_x 3) U V
            fun e he ↦ h e (hdisj 3 (by decide) e he))
      simp [σ_x, hcum0]
  rw [hint0, mul_zero]

/-- **`PSUF4` (`zero_beta_refutes_uvWindow_twoLoopLayer2A`).**
    Unconditional degenerate-instance refutation at `β_sc = fun _ ↦ 0` (`0 < ℓ_conf`,
    `Tendsto K atTop atTop`): because `ursellCumulant4` vanishes eventually for every
    `T₀ : SeparatedTestQuadruple4D`, neither `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`
    nor `CoverUVWindowGoodEventTwoLoopLayer2AHyp` can hold at zero coupling. -/
theorem zero_beta_refutes_uvWindow_twoLoopLayer2A
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    ¬ CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K (fun _ ↦ (0 : ℝ)) ∧
    ¬ CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K (fun _ ↦ (0 : ℝ)) := by
  refine ⟨fun hspan ↦ ?_, fun hgood ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, T₀, δ4,
      _, _, _, _, _, _, _, hδ4, _, _, _, _, _, hUrs⟩ := hspan
    have hzero := zero_beta_ursellCumulant4_eventually_zero_all_quadruples F_sc hℓ M₁ hK_top T₀
    obtain ⟨m, hm_lb, hm_z⟩ := (hUrs.and hzero).exists
    rw [hm_z, norm_zero] at hm_lb
    linarith
  · obtain ⟨_, _, _, _, _, _, _, _, T₀, δ4,
      _, _, _, _, _, _, hδ4, _, _, _, _, _, _, _, hUrs⟩ := hgood
    have hzero := zero_beta_ursellCumulant4_eventually_zero_all_quadruples F_sc hℓ M₁ hK_top T₀
    obtain ⟨m, hm_lb, hm_z⟩ := (hUrs.and hzero).exists
    rw [hm_z, norm_zero] at hm_lb
    linarith

/-- **`PSUF4` (`su2_planarSquare_constants_and_goodEvent_anchor`).**
    Zero-premise `SUNGroup 2` exact constants and `ymExpect4D` good-event excision anchor matching
    PoC-1 (`cAFCube 2 4 3 = 9 / 7744`, `cAFCubeUrsell4Const 2 4 3 = 81 / 239878144`, and exact
    `E = Set.univ` conditional cumulant agreement `connSiteCumulant4 = condSiteCumulant4Good4D`
    at every coupling `β : ℝ` and torus side `N`). -/
theorem su2_planarSquare_constants_and_goodEvent_anchor
    (β : ℝ) (N : ℕ) [NeZero N] (σ : Fin 4 → Site4D (cube4 N)) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    cAFCube 2 4 3 = (9 / 7744 : ℝ) ∧
    cAFCubeUrsell4Const 2 4 3 = (81 / 239878144 : ℝ) ∧
    cAFCubeUrsell4Const 2 4 3 = (1 / 4 : ℝ) * (cAFCube 2 4 3) ^ 2 ∧
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
        (plaqCubeCellField F₂.wilsonPlaq) σ =
      condSiteCumulant4Good4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N) Set.univ
        (plaqCubeCellField F₂.wilsonPlaq) σ := by
  intro F₂
  have hc1 : cAFCube 2 4 3 = (9 / 7744 : ℝ) := by unfold cAFCube; norm_num
  have hc2 : cAFCubeUrsell4Const 2 4 3 = (81 / 239878144 : ℝ) := by
    unfold cAFCubeUrsell4Const; norm_num
  refine ⟨hc1, hc2, by rw [hc1, hc2]; norm_num, ?_⟩
  have hs_cont : Continuous F₂.wilsonPlaq := continuous_charPlaq (SUNGroup 2) F₂.rep
  obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos F₂
  have hbad0 : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
      (Set.indicator (Set.univ : Set (Link4D (cube4 N) → SUNGroup 2))ᶜ
        (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [Set.compl_univ, Set.indicator_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 2) hs_cont β (cube4 N) 0
  have hhalf : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
      (Set.indicator (Set.univ : Set (Link4D (cube4 N) → SUNGroup 2))ᶜ
        (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 := by linarith [hbad0]
  have hexc := (ymExpect4D_goodEvent_excision_cov2_and_cumulant4 hs_cont β (cube4 N)
    (fun z ↦ continuous_plaqCubeCellField hs_cont z)
    (fun z v U ↦ plaqCubeCellField_shift F₂.wilsonPlaq z v U)
    (fun z U ↦ abs_plaqCubeCellField_le F₂.wilsonPlaq habs_s hs1_pos z U)
    MeasurableSet.univ hhalf (σ 0) (σ 1) σ).2
  have hexc' : |connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
      (plaqCubeCellField F₂.wilsonPlaq) σ -
    condSiteCumulant4Good4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N) Set.univ
      (plaqCubeCellField F₂.wilsonPlaq) σ| ≤ 0 := by
    calc _ ≤ 768 * ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
              (Set.indicator (Set.univ : Set (Link4D (cube4 N) → SUNGroup 2))ᶜ
                (fun _ ↦ (1 : ℝ))) := hexc
      _ = 0 := by rw [hbad0, mul_zero]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hexc')

end

end Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
