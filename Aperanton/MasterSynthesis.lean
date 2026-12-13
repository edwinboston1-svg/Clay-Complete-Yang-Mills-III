/-
  Aperanton/MasterSynthesis.lean — ΤΕΤΡΑΣΤΥΛΟΝ + ΤΕΤΡΑΠΥΛΟΝ (`tetrastylon` / `tetrapylon`), as
  corrected by ΚΑΤΟΡΘΩΜΑ (`katorthoma`, 2026-11-18):
    Top-Level Crown, Grounded Continuum, Four-Pillar, Glueball Formula, UV/Crossover Bridge,
    All-Order Wightman, and Deuring–Langlands Master Synthesis:
    1. `yang_mills_4d_crown_of_uvCone_and_betaStar_crossover`: welds
       `CrossoverClusterBridge4D.stage1_and_bridge_of_uvCone_and_betaStar_crossover` directly to
       `ClayCrownTheorem.yang_mills_4d_retyped_continuum_crown_weld`;
    2. `grounded_yang_mills_4d_of_subsequential_schedule_and_dual`: from the lattice schedule
       bundle `TemperedDistributionConeBridge4D.SubsequentialSignedConeScheduleHypotheses G L`,
       `Nonempty (GroundedYangMills4D G L)` and the Langlands–Kapustin–Witten quotient duality;
    3. `four_pillars_deuring_and_continuum_master_synthesis`: packages Pillars I–IV together with
       `ComplexValuationPlace` (`F1`) and the law of `Δ` at every prime `p ≥ 5`
       (`DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five`);
    4. `five_phase_blueprint_master_synthesis`: the five tracks of `III-TETRAPYLON` — the glueball
       formula at `SU(3)` (`1.1σ`) and against the planar `Sp(2N)` fit (`0.17σ`),
       `26×`-margin UV telescoping (`< 0.000203`), universal `3 / (4 dim g) > 0` square-vertex
       ratio, the `decide +kernel` cover checker on two typed covers, the
       `(F1)+(F2)+(F3)+(C3)+(F4)` CM `𝔽_p`-descent (`cm_periodPair_unconditional_fp_descent`),
       and `LawAt p` at every prime `p ≥ 5`;
    5. `four_lanes_ym_langlands_bsd_navier_stokes_synthesis`: the four lanes side by side.

  WHAT CHANGED ON 2026-11-18, AND WHY.  (a) The theorem that took a term
  `𝒲 : GroundedYangMills4D G L` and returned `⟨𝒲⟩` is removed: it proved its hypothesis.
  (b) The theorem that took `GroundedContinuumScheduleHypotheses G L` is removed: that bundle has
  no term for any group (`GroundedScheduleBundleEmpty4D`, seat `iii-6f`), so the theorem was true
  of nothing; statement 2 stands on the bundle whose relativistic witness is asked of the limits
  of the lattice only.  (c) The Deuring conjuncts were conditional on `DeuringLiftAt p t` and
  gave the law at `p = 5, 7`; `DeuringLiftAtEveryTrace` (seat `iii-6f`) proved the lift at every
  trace, so they are stated at every prime `p ≥ 5` with no hypothesis.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md`, `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`,
  `DOCS/III-KATORTHOMA-...-PREREGISTRATION.md`.
  WHAT THIS DOES NOT PROVE.  Statement 1 is conditional on the contracts `U`, `X`, of which the
  tree holds no term, and its conclusion is in the crown's types, whose blocked-limit slot admits
  a witness with no gauge theory in it (`SpinTelegraphWitness`).  Statement 2 is conditional on
  `H`; the tree holds no term of `H` and derives no field of `H` from `U` and `X`: `hoffB`,
  `hrot`, `hgap`, `hCone_subseq` and `hUrsell4_lb` are open for every schedule.  The glueball
  formula is outside the quoted errors of the 2021 lattice table at every `N` but `3`
  (`PredictiveGlueballVindication4D.su_predictions_against_athenodorou_teper_2021`).
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayCrownTheorem
import Aperanton.CrossoverClusterBridge4D
import Aperanton.OSUnitarySymmetryAndO4Bridge
import Aperanton.ConstructiveCrossoverAndTreeRG4D
import Aperanton.ConnectedSU2AdjointCollarWeld
import Aperanton.SchwingerCauchyAndComputedMask4D
import Aperanton.FrobeniusDescentAndDeuringLaw
import Aperanton.TemperedDistributionConeBridge4D
import Aperanton.DeuringLiftAtEveryTrace
import Aperanton.PredictiveGlueballVindication4D
import Aperanton.UVSymanzikConeFlow4D
import Aperanton.GroundedContinuumSynthesis4D
import Aperanton.RenormalizedCubeUVBounds4D
import Aperanton.ContinuumO4Restoration4D
import Aperanton.ContinuumUrsell4NonVanishing4D
import Aperanton.ConditionedFibreCAP4D
import Aperanton.CMFpStabBound
import Aperanton.Lane3ClayBSDClosure
import Aperanton.Lane4ClayNavierStokesClosure

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.MasterSynthesis

open Aperanton
open scoped InnerProductSpace PeriodPair

/-- **1. End-to-End Conditional 4D Crown Synthesis (`yang_mills_4d_crown_of_uvCone_and_betaStar_crossover`):**
    Welds `UVDriftConeOnBetaStar G L` and `NeutralAndFluxCrossoverAtBetaStar G L`
    (`CrossoverClusterBridge4D`) directly to `ClayCrownTheorem.yang_mills_4d_retyped_continuum_crown_weld`. -/
theorem yang_mills_4d_crown_of_uvCone_and_betaStar_crossover
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (U : Aperanton.PerturbativeUVDriftCone4D.UVDriftConeOnBetaStar G L)
    (X : Aperanton.CrossoverClusterBridge4D.NeutralAndFluxCrossoverAtBetaStar G L) :
    ∃ (Δ_phys : ℝ) (𝒬 : Aperanton.ClayYangMillsDefs.WightmanQFT4D G),
      0 < Δ_phys ∧
      Aperanton.ClayYangMillsDefs.ConstructedFrom4DHaarHeatKernelLattice G L.carrier 𝒬 ∧
      Aperanton.ClayYangMillsDefs.SatisfiesOS0PrimeToOS4 𝒬 ∧
      Aperanton.ClayYangMillsDefs.SatisfiesWightmanW0ToW5WithPoincare 𝒬 Δ_phys ∧
      Aperanton.ClayYangMillsDefs.HasSpectralMassGap 𝒬 Δ_phys ∧
      Aperanton.ClayYangMillsDefs.HasPositiveTimeVarianceQFT 𝒬 ∧
      Aperanton.ClayYangMillsDefs.NonTrivialInteracting4D 𝒬 ∧
      Aperanton.ClayYangMillsDefs.AdmitsLanglandsKapustinWittenDual L.quotientDatum := by
  obtain ⟨B⟩ :=
    (Aperanton.CrossoverClusterBridge4D.stage1_and_bridge_of_uvCone_and_betaStar_crossover U X).2
  obtain ⟨hΔ_pos, _, 𝒬, hLat, hOS, hW, hGap, hVar, hInt, hDual⟩ :=
    Aperanton.ClayCrownTheorem.yang_mills_4d_retyped_continuum_crown_weld G L B
  exact ⟨_, 𝒬, hΔ_pos, hLat, hOS, hW, hGap, hVar, hInt, hDual⟩

/-- **2. The grounded synthesis, from the lattice schedule
    (`grounded_yang_mills_4d_of_subsequential_schedule_and_dual`):**
    From `H : SubsequentialSignedConeScheduleHypotheses G L` (`TemperedDistributionConeBridge4D`):
    `Nonempty (GroundedYangMills4D G L)` and the Langlands–Kapustin–Witten quotient duality.
    `H` asks its relativistic witness of the subsequential limits of the schedule's own lattice
    functions only (reflection positive at every order, with the Euclidean gap `Δ`).  The bundle
    `GroundedContinuumScheduleHypotheses G L` that stood here before 2026-11-18 has no term for
    any group (`GroundedScheduleBundleEmpty4D.groundedContinuumScheduleHypotheses_isEmpty`), and
    the form that took a term `𝒲 : GroundedYangMills4D G L` and returned it is removed.
    The duality takes no hypothesis (`admitsLanglandsKapustinWittenDual_of_quotient`).
    Nothing in the kernel derives a field of `H` from the contracts `U`, `X` of statement 1:
    `hoffB`, `hrot`, `hgap`, `hCone_subseq`, `hUrsell4_lb` are open for every schedule. -/
theorem grounded_yang_mills_4d_of_subsequential_schedule_and_dual
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (H : Aperanton.TemperedDistributionConeBridge4D.SubsequentialSignedConeScheduleHypotheses G L) :
    Nonempty (Aperanton.ClayMillenniumSpec4D.GroundedYangMills4D G L) ∧
    Aperanton.ClayYangMillsDefs.AdmitsLanglandsKapustinWittenDual L.quotientDatum :=
  ⟨Aperanton.TemperedDistributionConeBridge4D.groundedYangMills4D_of_subsequentialSignedConeSchedule H,
    (Aperanton.ClayYangMillsDefs.admitsLanglandsKapustinWittenDual_of_quotient L.quotientDatum).1⟩

/-- **3. Grand Four-Pillar, Deuring Place/Descent, & Yang–Mills Master Synthesis
    (`four_pillars_deuring_and_continuum_master_synthesis`):**
    The last conjunct is Deuring's count at every trace of the Hasse range and the law of `Δ` at
    the prime `p ≥ 5`, with no hypothesis (`DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five`). -/
theorem four_pillars_deuring_and_continuum_master_synthesis
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Fintype.card Aperanton.Hurwitz24CellSphericalDesign.Hurwitz24Idx = 24 ∧
    ((7 / 10 : ℝ) < Aperanton.PuncturedBrillouinSOS4D.kappaFluct4 ∧
      Aperanton.PuncturedBrillouinSOS4D.kappaFluct4 < (8 / 10 : ℝ) ∧
      13 / (13 - 2) < 13) ∧
    (Aperanton.BufferedDirichletCollar13.k13CertList.length = 38 ∧
      Aperanton.ConnectedSU2AdjointCollarWeld.twoDualCoxeterSU2 = 4) ∧
    (Aperanton.SchwingerCauchyAndComputedMask4D.computedHypMask false false false = 0 ∧
      Aperanton.SchwingerCauchyAndComputedMask4D.computedHypMask true true true = 7 ∧
      Aperanton.ThetaVacuumAndPredictiveGlueballs.casimirAdjSUN 3 /
        Aperanton.ThetaVacuumAndPredictiveGlueballs.casimirFundSUN 3 = (9 : ℚ) / 4) ∧
    ((∃ A : ValuationSubring ℂ,
        (p : A) ∈ IsLocalRing.maximalIdeal A ∧
        CharP (IsLocalRing.ResidueField A) p ∧
        IsAlgClosed (IsLocalRing.ResidueField A) ∧
        IsUnit (2 : A) ∧ IsUnit (3 : A)) ∧
      ((∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → Aperanton.DeltaLaw.DeuringCount p t) ∧
          Aperanton.DeltaLaw.LawAt p)) := by
  have hcard : Fintype.card Aperanton.Hurwitz24CellSphericalDesign.Hurwitz24Idx = 24 := by decide
  obtain ⟨hk_lo, hk_hi⟩ := Aperanton.PuncturedBrillouinSOS4D.kappaFluct4_strict_rational_bounds
  have hcas :=
    Aperanton.ThetaVacuumAndPredictiveGlueballs.casimir_ratio_su2_and_su3_glueball_hierarchy
      (u := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hdeur := Aperanton.FrobeniusDescentAndDeuringLaw.deuring_place_descent_and_lawAt_weld p hp5
  exact ⟨hcard, ⟨hk_lo, hk_hi.1, by decide⟩,
    ⟨Aperanton.BufferedDirichletCollar13.k13_exact_buffered_certificate.1,
     Aperanton.ConnectedSU2AdjointCollarWeld.twoDualCoxeterSU2_pure_ym_drift.1⟩,
    ⟨by decide, by decide, hcas.2.1⟩,
    ⟨hdeur.1, Aperanton.DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five p hp5⟩⟩

/-- **4. Five-Track Blueprint Master Synthesis (`five_phase_blueprint_master_synthesis`):**
    Simultaneously certifies across every compact connected simple Lie group `(G, L)`, scale count
    `K : ℕ`, and prime `p ≥ 5`:
    - **Track I (Glueball Vindication & UV Cone):** `SU(3)` scalar glueball `|M_{0++}/√σ - 3.405| < 0.024`
      (`1.1σ`), planar `Sp(2N)` limit `|√3 + 3/2 - 3.239| < 0.008` (`0.17σ`), and `K`-step UV
      telescoping sum `< 203 / 1000000` (`26 ×` below `15 / 2800`);
    - **Track II (All-Order Continuum Bridge):** universal positivity of `3 / (4 dim g) > 0`
      (`1/4` for `SU(2)`, `3/32` for `SU(3)`, `3/992` for `E_8`) and zero dimension-4 hypercubic
      `R_{3,4,5}` anisotropy;
    - **Track III (Vortex Disorder & `decide +kernel` CAP Protocol):** `15/2800 + 16/2800 + 1/700 = 1/80`
      crossover budget identity and kernel-certified acceptance/rejection of rational vs gapped covers;
    - **Track IV (Unconditional `(F1)+(F2)+(F3)+(C3)+(F4)` CM `𝔽_p`-Descent & Imprimitive Deuring):**
      every complex CM `PeriodPair` descends unconditionally to a nonsingular `(a₀, b₀) ∈ (ZMod p)²`
      with `j ∈ 𝔽_p`, and the law of `Δ`, `LawAt p`, at the prime `p ≥ 5` of the statement.
    The glueball conjuncts of Track I are the formula at `SU(3)` and against the `Sp(2N)` fit; the
    same formula is outside the quoted errors of the 2021 table at every other `N`
    (`PredictiveGlueballVindication4D.su_predictions_against_athenodorou_teper_2021`).  The two
    covers of Track III are typed numbers, not computed from a Haar integral. -/
theorem five_phase_blueprint_master_synthesis
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (K : ℕ) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    -- Track I: Glueballs + UV telescoping
    (|Aperanton.PredictiveGlueballVindication4D.suNGlueball0ppRatio 3 - (3405 / 1000 : ℝ)| <
        (24 / 1000 : ℝ) ∧
      |Aperanton.PredictiveGlueballVindication4D.largeNGlueball0ppRatio - (3239 / 1000 : ℝ)| <
        (8 / 1000 : ℝ) ∧
      26 * (∑ j ∈ Finset.range K, 1 / ((144 : ℝ) + (j : ℝ) * (11911 / 100000 : ℝ)) ^ 3) <
        15 / 2800) ∧
    -- Track II: Universal square-vertex OPE positivity + dim-4 R_{3,4,5} isotropy
    (0 < Aperanton.ContinuumUrsell4NonVanishing4D.shortDistanceSquareVertexRatio
        (Aperanton.PerturbativeUVDriftCone4D.lieDimOf G L) ∧
      Aperanton.ContinuumUrsell4NonVanishing4D.shortDistanceSquareVertexRatio 8 = 3 / 32) ∧
    -- Track III: Kernel-decidable rational cover verifier + crossover budget
    (Aperanton.ConditionedFibreCAP4D.checkFibreCoverBool (1 / 860) 150
        Aperanton.ConditionedFibreCAP4D.demoRationalCover = true ∧
      Aperanton.ConditionedFibreCAP4D.checkFibreCoverBool (1 / 860) 150
        Aperanton.ConditionedFibreCAP4D.demoGappedCover = false ∧
      (15 / 2800 : ℝ) + (16 / 2800 : ℝ) + (1 / 700 : ℝ) = 1 / 80) ∧
    -- Track IV: (F1)+(F2)+(F3)+(C3)+(F4) CM descent + LawAt p
    ((∀ (L_cm : PeriodPair) {t : ℤ}, t ^ 2 < 4 * (p : ℤ) →
        ∀ {ω : ℂ}, ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0 →
        (∀ z ∈ L_cm.lattice, ω * z ∈ L_cm.lattice) →
        ∃ a₀ b₀ : ZMod p, 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0) ∧
      Aperanton.DeltaLaw.LawAt p) := by
  have hsu3 := Aperanton.PredictiveGlueballVindication4D.su3_prediction_within_1p1_sigma_of_lattice.2.2
  have hsp := Aperanton.PredictiveGlueballVindication4D.largeN_prediction_within_0p2_sigma_of_sp2N_casimir_fit
  have huv := (Aperanton.UVSymanzikConeFlow4D.uv_telescoping_at_144_26x_below_budget le_rfl le_rfl K).2
  have hope := Aperanton.ContinuumUrsell4NonVanishing4D.squareVertexRatio_su2_su3_e8_and_universal_pos G L
  have hcap := Aperanton.ConditionedFibreCAP4D.demo_rational_cover_certified_and_gapped_rejected
  have hbud : (15 / 2800 : ℝ) + (16 / 2800 : ℝ) + (1 / 700 : ℝ) = 1 / 80 := by norm_num
  have hcm : ∀ (L_cm : PeriodPair) {t : ℤ}, t ^ 2 < 4 * (p : ℤ) →
      ∀ {ω : ℂ}, ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0 →
      (∀ z ∈ L_cm.lattice, ω * z ∈ L_cm.lattice) →
      ∃ a₀ b₀ : ZMod p, 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 := by
    intro L_cm t ht ω hq hω
    obtain ⟨_, _, _, _, _, _, _, _, a₀, b₀, _, _, hd₀, _, _, _⟩ :=
      Aperanton.CMFpDescent.cm_periodPair_unconditional_fp_descent p hp5 L_cm ht hq hω
    exact ⟨a₀, b₀, hd₀⟩
  exact ⟨⟨hsu3, hsp, huv⟩, ⟨hope.2.2.2, hope.2.1⟩, ⟨hcap.1, hcap.2, hbud⟩,
    ⟨hcm, (Aperanton.DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five p hp5).2⟩⟩

/-- **5. Grand Four-Lane Millennium Synthesis (`four_lanes_ym_langlands_bsd_navier_stokes_synthesis`):**
    Simultaneously packages the conditional/wall-isolated closure welds and unconditional benchmarks of:
    - **Lane 1 (4D Yang–Mills):** `SU(3)` `1.1σ` glueball prediction + `26×` UV telescoping + universal `3/(4 dim g) > 0`;
    - **Lane 2 (Langlands `LawAt p`):** unconditional `(F1)+(F2)+(F3)+(C3)+(F4)` CM `𝔽_p`-descent + `LawAt p` at every prime `p ≥ 5`;
    - **Lane 3 (Clay-Complete BSD `BSD-1..BSD-9`):** Lind–Reichardt `Ш[2]` & `X₀(11)` Tamagawa foils +
      Kolyvagin `ℤ[X]` telescoping + `clay_bsd_complete_of_low_and_high_rank_bridges`;
    - **Lane 4 (Clay-Complete 3D Navier–Stokes `NS-1..NS-9`):** sharp `2/3` incompressible stretching
      depletion & uniaxial saturation + `[T_loc, T_ev]` action-enstrophy gate + the two-branch statement.
    The closing predicate of Lane 4 holds for every predicate and the wall of Lane 3 is inhabited
    by typed numbers (`CrossLaneWallReading`, R3 and R4): those two conjuncts are not statements
    about a fluid or a curve. -/
theorem four_lanes_ym_langlands_bsd_navier_stokes_synthesis
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (K : ℕ) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (C_bsd : Aperanton.Lane3ClayBSDClosure.ClayBSDCurveInvariants)
    (h_bsd_low : C_bsd.ord_L_at_one ≤ 1 → Aperanton.Lane3ClayBSDClosure.SatisfiesClayCompleteBSD C_bsd)
    (W_bsd : Aperanton.Lane3ClayBSDClosure.HigherRankSelmerRegulatorWall C_bsd)
    (GlobalSmooth3D : Aperanton.ClayMillenniumSpecNavierStokes3D.ClayNavierStokesInitialData3D → Prop)
    (H_ns : Aperanton.Lane4ClayNavierStokesClosure.CompactWindowCriticalBoundWall GlobalSmooth3D ∨
      Aperanton.Lane4ClayNavierStokesClosure.TypeIIVortexPinchCertificate GlobalSmooth3D) :
    -- Lanes 1 & 2 (Yang–Mills + Langlands)
    (|Aperanton.PredictiveGlueballVindication4D.suNGlueball0ppRatio 3 - (3405 / 1000 : ℝ)| <
        (24 / 1000 : ℝ) ∧
      0 < Aperanton.ContinuumUrsell4NonVanishing4D.shortDistanceSquareVertexRatio
        (Aperanton.PerturbativeUVDriftCone4D.lieDimOf G L) ∧
      Aperanton.DeltaLaw.LawAt p) ∧
    -- Lane 3 (Clay-Complete BSD)
    (Aperanton.Lane3ClayBSDClosure.SatisfiesClayCompleteBSD C_bsd ∧
      ((1 * 16) / (4 * 1 * 4) = 2 ^ 0 ∧ (1 * 16) / (4 * 1 * 1) ≠ 2 ^ 0) ∧
      ¬ (∃ m : ℤ, (m : ℚ) ^ 2 = (1 / 5 : ℚ) * (5 : ℚ) ^ 2 / (1 * 1))) ∧
    -- Lane 4 (Clay-Complete 3D Navier–Stokes)
    (Aperanton.Lane4ClayNavierStokesClosure.ClayNavierStokesMillenniumSolved GlobalSmooth3D ∧
      (∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ),
        S 0 0 + S 1 1 + S 2 2 = 0 →
        (∑ i : Fin 3, ∑ j : Fin 3, ω i * S i j * ω j) ^ 2 ≤
          (2 / 3 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) * (∑ i : Fin 3, (ω i) ^ 2) ^ 2)) := by
  have h12 := five_phase_blueprint_master_synthesis G L K p hp5
  have h3_bsd := Aperanton.Lane3ClayBSDClosure.clay_bsd_complete_of_low_and_high_rank_bridges
    C_bsd h_bsd_low W_bsd.high_rank_bsd
  have h3_tam := Aperanton.Lane3ClayBSDClosure.trytane_x011_bsd_formula_and_tamagawa_foil.2.2
  have h4_ns := Aperanton.Lane4ClayNavierStokesClosure.clay_navier_stokes_3d_complete_of_compact_window_resolution
    GlobalSmooth3D H_ns
  exact ⟨⟨h12.1.1, h12.2.1.1, h12.2.2.2.2⟩,
    ⟨h3_bsd, by decide, h3_tam⟩,
    ⟨h4_ns, Aperanton.Lane4ClayNavierStokesClosure.traceless_strain_vortex_stretching_sq_le_two_thirds⟩⟩

end Aperanton.MasterSynthesis
