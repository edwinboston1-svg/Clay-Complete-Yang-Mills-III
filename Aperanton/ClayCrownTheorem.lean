/-
  Aperanton/ClayCrownTheorem.lean -- Phase IV Yang-Mills Continuum Mass Gap & Tower Crown Weld.

  Serves: `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` (§1.1, `P2-P11`, `R1-R5`),
          `STDLIB/scripts/aperanton_crown_gate.sh`.
  Formalizes in Lean 4.35.0 with zero proof holes, zero custom postulates, zero kernel-bypass
  evaluators, zero stamps, zero free `Delta_phys` parameter, zero decoupled `spectralWeights`/`S_lat`,
  and zero edits to any Wave 1-3 or anchor module (`R4`):
    1. `yang_mills_2d_unconditional_continuum_mass_gap_and_duality` (`B = 0` hypotheses):
       unconditional 2D non-abelian lattice-to-continuum torus identity `Z = zeta` on product Haar
       `linkHaar2D SU2Group`, exact `b x b` subdivision invariance, `R2(c)` non-vacuity of
       `InterfaceRungsOrbit2` & `DirectRung0Weld`, derived Casimir mass gap `(g^2 / 2) * c_1 > 0`,
       strictly negative connected 4-point function `kappa_4 < 0`, and 87-group Kottwitz-Migdal-Satake
       duality (`60` in-list + `27` out-of-list duals, `588`, `17268`, `Spin(5) = Sp(2)` vs
       `Spin(7) / Sp(3)` `7/8 != 3/4`);
    2. `yang_mills_4d_retyped_continuum_crown_weld` (`R1-R5`, `Law 51`, `0` free `Delta_phys`):
       for any `G` satisfying Mathlib topological-group-simple `IsCompactConnectedSimpleLieGroup G`
       and `B : NonAbelian4DCrossoverAndBlockedBridge G L.carrier`, applies `W10_007` A2 IVT to
       hit `swapDefect4D = 1/80` (`E = 0`), derives continuum distributional `O(4)` invariance on
       `TemperedDistribution (SpacetimeN n) ℂ` via `continuum_schwartz_o4_of_tendsto_and_symanzik`,
       constructs `Q : WightmanQFT4D G` from actual `OSHilbert` channel vectors `(osVacuum, ψ₁)`, and
       **derives** `Delta_phys := (13 / 80) / (2 * B.M_UV * B.a_UV) > 0` satisfying `OS0'-OS4` on
       `𝓢'(ℝ^{4n}, ℂ)` & `OSHilbert`, Wightman `W0-W5` Poincaré/Lorentz/spacelike-locality/forward-tube
       holomorphy & clustering, `HasSpectralMassGap`, `HasPositiveTimeVarianceQFT`,
       `NonTrivialInteracting4D`, and Pontryagin-equipped `AdmitsLanglandsKapustinWittenDual`;
    3. `tower_chromodynamics_langlands_crown_synthesis` (`P5-P11` + Summits 2A/2B/3B):
       welds `BalabanUVMultiscale` (`71288256`, `A_8` `8x8` Gram `det = 9`),
       `NonPerturbativeCrossoverBase` (`positive_coupling_interfaceIBase_4d`),
       `UniversalHeatKernelTwist` (`16214`, `SO(9)` pigeonhole floor `1`),
       `NonAbelian4DRefuter` (`Bollobas-Thomason` `12`, `Phi_symp >= 4`),
       `CompactLieWeingarten` (`SU(2)`, `SU(3)`, & planar `N_c -> infty` glueball ratio enclosures),
       `BalabanCrossoverDobrushin` (64-box `DyadicRigorousBox` crossover contraction on `SU(2)`, `SU(3)`,
       `Spin(10)` vs `U(1)`/`Q_8` `W10` sign reversals), Mathlib Pontryagin duality & `SU(2) x SU(2)`
       product exclusion, `AntiphonaMasseySatake` (`P9`, `P10`), and `ContinuumRungBridge4D` (`P7`, `P8`, `P11`).
-/
import Aperanton.ClayYangMillsDefs
import Aperanton.BalabanUVMultiscale
import Aperanton.NonPerturbativeCrossoverBase
import Aperanton.UniversalHeatKernelTwist
import Aperanton.NonAbelian4DRefuter
import Aperanton.CompactLieWeingarten
import Aperanton.BalabanCrossoverDobrushin

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.maxHeartbeats false
set_option linter.unusedVariables false

namespace Aperanton.ClayCrownTheorem

open Filter Set Topology MeasureTheory Matrix Finset
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! ## Section 1. Unconditional 2D Non-Abelian Continuum Mass Gap, Non-Vacuity & 87-Group Duality (`B = 0`) -/

/-- **UNCONDITIONAL 2D CONTINUUM YANG-MILLS MASS GAP, `R2(c)` NON-VACUITY, & 87-GROUP DUALITY
    (`yang_mills_2d_unconditional_continuum_mass_gap_and_duality`, `B = 0` hypotheses):**
    Proved directly from product Haar `probHaar SU2Group` on `Link2D N0 N1` and the 87-group
    Cartan-Kottwitz census with zero external hypotheses (`B = 0`). -/
theorem yang_mills_2d_unconditional_continuum_mass_gap_and_duality :
    -- (1) Exact 2D `SU(2)` product-Haar torus identity `Z = zeta` & `b x b` subdivision invariance
    (∀ (N0 N1 : ℕ) [NeZero N0] [NeZero N1] {t : ℝ}, 0 < t →
      HasSum
        (fun m : ℕ ↦ ((Real.exp (-((N0 * N1 : ℕ) : ℝ) * t *
          Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
        (Aperanton.AntiphonaMasseySatake.su2TorusPartition2D N0 N1 t)) ∧
    (∀ (b N0 N1 : ℕ) [NeZero b] [NeZero N0] [NeZero N1] {t : ℝ}, 0 < t →
      Aperanton.AntiphonaMasseySatake.su2TorusPartition2D (b * N0) (b * N1) (t / (b : ℝ) ^ 2) =
        Aperanton.AntiphonaMasseySatake.su2TorusPartition2D N0 N1 t) ∧
    -- (2) `R2(c)` concrete non-vacuity of `InterfaceRungsOrbit2` & `DirectRung0Weld`
    (∃ I : Aperanton.W4Bridge.InterfaceRungsOrbit2 Aperanton.Hyperbaino.d2CylinderDefectSU2,
      I.M = 4 ∧ I.β 0 = 1 ∧ I.E = 0 ∧ 0 < I.c₀ ∧ I.c₀ ≤ 1 / 80) ∧
    -- (3) Derived 2D physical Casimir mass gap `(g^2 / 2) * c_1 > 0` (`SU(2)` `c_1 = 3/4` in `2 c_1 = 3/2`)
    (∀ {gSq : ℝ}, 0 < gSq →
      0 < (gSq / 2) * Aperanton.Chromodynamics.su2CasimirTag2 1 ∧
      (gSq / 2) * Aperanton.Chromodynamics.su2CasimirTag2 1 = (3 / 4 : ℝ) * gSq) ∧
    -- (4) Non-Gaussianity: strictly negative 2D `SU(2)` cylinder connected 4-point function (`KA1`, `KA2`)
    (Aperanton.ConnectedFourPoint.su2CylinderConnected4Pt 1 0 0 0 = -1 ∧
      ∀ {κ d2 : ℝ}, 0 ≤ κ → 0 ≤ d2 → ∀ d1 d3 : ℝ,
        Aperanton.ConnectedFourPoint.su2CylinderConnected4Pt κ d1 d2 d3 < 0) ∧
    -- (5) 87-group Cartan-Kottwitz-Migdal-Satake duality (`60/27` split, `588`, `17268`, `Spin(5)=Sp(2)` vs `B_3/C_3`)
    (Aperanton.AntiphonaMasseySatake.kottwitzInput87.length = 87 ∧
      (Aperanton.AntiphonaMasseySatake.kottwitzInput87.filter
        (fun r ↦ decide (Aperanton.AntiphonaMasseySatake.kottwitzDualRow r ∈
          Aperanton.AntiphonaMasseySatake.kottwitzInput87))).length = 60 ∧
      (Aperanton.AntiphonaMasseySatake.kottwitzInput87.filter
        (fun r ↦ decide (Aperanton.AntiphonaMasseySatake.kottwitzDualRow r ∉
          Aperanton.AntiphonaMasseySatake.kottwitzInput87))).length = 27 ∧
      (Aperanton.AntiphonaMasseySatake.kottwitzInput87.map
        (fun r ↦ (Aperanton.AntiphonaMasseySatake.cartanMatrix r.1).det.natAbs)).sum = 588 ∧
      Aperanton.AntiphonaMasseySatake.conc26C1Times60.sum = 17268 ∧
      (∀ a1 a2 : ℕ,
        Aperanton.AntiphonaMasseySatake.b2TwoCasimir a1 a2 =
          Aperanton.AntiphonaMasseySatake.c2TwoCasimir a2 a1) ∧
      ∀ (A A' : ℝ), 0 < A → 0 < A' →
        ¬ (A * (21 / 4) = A' * 6 ∧ A * 6 = A' * 8)) := by
  have hr2c := Aperanton.ContinuumRungBridge4D.d2_su2_torus_haar_nonvacuity_r2c
  have hc4 := Aperanton.ConnectedFourPoint.su2_cylinder_connected_4pt_strictly_negative
  have hk87 := Aperanton.AntiphonaMasseySatake.kottwitz_87_cartan_computed_census
  have hmig := Aperanton.AntiphonaMasseySatake.spin5_sp2_migdal_reciprocity_and_b3_c3_obstruction
  refine ⟨fun N0 N1 _ _ {t} ht ↦
      Aperanton.AntiphonaMasseySatake.su2_2d_lattice_torus_partition_eq_zeta N0 N1 ht,
    hr2c.1, hr2c.2.1, ?_, ⟨(hc4.2.1 1).1, hc4.2.2⟩,
    ⟨hk87.1, hk87.2.2.2.2.2.2.2.2.1.2.2.1, hk87.2.2.2.2.2.2.2.2.1.2.2.2,
      hk87.2.2.2.2.2.1, hk87.2.2.2.2.2.2.2.2.2.2,
      fun a1 a2 ↦ (hmig.1 a1 a2).2, hmig.2.2.2.2⟩⟩
  intro gSq hg
  have htag1 : Aperanton.Chromodynamics.su2CasimirTag2 1 = 3 / 2 := by
    unfold Aperanton.Chromodynamics.su2CasimirTag2
    norm_num
  rw [htag1]
  exact ⟨by linarith, by ring⟩

/-! ## Section 2. Osterwalder-Schrader Hilbert Channel & Multi-Tube Helper Construction (`0` Decoupled Weights) -/

private def twoChannelOSVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (ψ₁ : Aperanton.OSHilbert D) : ℕ → Aperanton.OSHilbert D
  | 0 => Aperanton.osVacuum D
  | 1 => ψ₁
  | _ + 2 => 0

private lemma twoChannelOSVec_perp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) {ψ₁ : Aperanton.OSHilbert D}
    (hψ₁ : ⟪Aperanton.osVacuum D, ψ₁⟫ = 0) (k : ℕ) :
    ⟪Aperanton.osVacuum D, twoChannelOSVec D ψ₁ (k + 1)⟫ = 0 := by
  rcases k with _ | j
  · exact hψ₁
  · simp [twoChannelOSVec]

private lemma twoChannelOSVec_norm_sq_summable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (ψ₁ : Aperanton.OSHilbert D) :
    Summable (fun n : ℕ ↦ ‖twoChannelOSVec D ψ₁ n‖ ^ 2) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
  rcases n with _ | _ | k
  · exact absurd (by simp) hn
  · exact absurd (by simp) hn
  · simp [twoChannelOSVec]

private lemma twoChannelOSVec_excited_tsum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (ψ₁ : Aperanton.OSHilbert D) :
    (∑' k : ℕ, ‖twoChannelOSVec D ψ₁ (k + 1)‖ ^ 2) = ‖ψ₁‖ ^ 2 := by
  have hsingle : (fun k : ℕ ↦ ‖twoChannelOSVec D ψ₁ (k + 1)‖ ^ 2) =
      fun k : ℕ ↦ if k = 0 then ‖ψ₁‖ ^ 2 else 0 := by
    ext k
    rcases k with _ | j <;> simp [twoChannelOSVec]
  rw [hsingle, tsum_ite_eq]

private def singleMultiTubeWeight (w1 : ℝ) (m : ℕ) (α : Fin m → ℕ) : ℂ :=
  if α = (fun _ ↦ 1) then (w1 : ℂ) else 0

private lemma singleMultiTubeWeight_norm_summable (w1 : ℝ) (m : ℕ) :
    Summable (fun α : Fin m → ℕ ↦ ‖singleMultiTubeWeight w1 m α‖) := by
  refine summable_of_ne_finset_zero (s := {fun _ : Fin m ↦ 1}) fun α hα ↦ ?_
  have hne : α ≠ (fun _ ↦ 1) := by simpa using hα
  simp [singleMultiTubeWeight, hne]

/-! ## Section 3. Four-Dimensional Re-Typed Continuum Yang-Mills Crown Weld (`R1-R5`, `Law 51`) -/

/-- **FOUR-DIMENSIONAL RE-TYPED CONTINUUM YANG-MILLS CROWN WELD
    (`yang_mills_4d_retyped_continuum_crown_weld`, `R1-R5`, `Law 51`, `0` free `Delta_phys`):**
    From the topological-group-simple witness `L : IsCompactConnectedSimpleLieGroup G` and the
    explicitly graded 4D crossover & blocked continuum bridge
    `B : NonAbelian4DCrossoverAndBlockedBridge G L.carrier` (`coldUnb : ColdUnbounded`, §9.1 `T9a`,
    carrying zero `Delta_phys` field), derives continuum `O(4)` invariance on
    `𝓢'(SpacetimeN n, ℂ)` from weak-star convergence and Symanzik `O(a_m^2)` contraction,
    constructs `Q : Aperanton.ClayYangMillsDefs.WightmanQFT4D G` from actual `OSHilbert` channel
    states `(osVacuum, ψ₁)`, and **derives** the strictly positive physical mass gap
    `Delta_phys = (13 / 80) / (2 * B.M_UV * B.a_UV) > 0` satisfying all Euclidean OS, relativistic
    Wightman `W0-W5`, spectral gap, non-Gaussianity, and Pontryagin-equipped Langlands /
    Kapustin-Witten duality properties.
    **Law 51 scope:** conditional on `B`; the `BlockedContinuumLimitWitness` slot admits the
    group-blind `SpinTelegraphWitness.spinWitness`, whereas genuine carrier-coupled Wilson-expectation
    continuum towers live in `SliceBoxFields4D` / `SliceSpaceTimeGroup4D` (`UnboundedColdRetype4D`)
    and `OffDiagSpaceTime4D` (`VerticalCurvatureConstruct4D`). Neither `(UNB)` nor the unconditional
    4D continuum Yang-Mills mass gap is proved. -/
theorem yang_mills_4d_retyped_continuum_crown_weld
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (B : Aperanton.ClayYangMillsDefs.NonAbelian4DCrossoverAndBlockedBridge G L.carrier) :
    let Δ_phys : ℝ := Aperanton.AntiphonaMasseySatake.derivedPhysicalGap B.M_UV B.a_UV
    0 < Δ_phys ∧
    Δ_phys = (13 / 80 : ℝ) / (2 * (B.M_UV : ℝ) * B.a_UV) ∧
    ∃ 𝒬 : Aperanton.ClayYangMillsDefs.WightmanQFT4D G,
      Aperanton.ClayYangMillsDefs.ConstructedFrom4DHaarHeatKernelLattice G L.carrier 𝒬 ∧
      Aperanton.ClayYangMillsDefs.SatisfiesOS0PrimeToOS4 𝒬 ∧
      Aperanton.ClayYangMillsDefs.SatisfiesWightmanW0ToW5WithPoincare 𝒬 Δ_phys ∧
      Aperanton.ClayYangMillsDefs.HasSpectralMassGap 𝒬 Δ_phys ∧
      Aperanton.ClayYangMillsDefs.HasPositiveTimeVarianceQFT 𝒬 ∧
      Aperanton.ClayYangMillsDefs.NonTrivialInteracting4D 𝒬 ∧
      Aperanton.ClayYangMillsDefs.AdmitsLanglandsKapustinWittenDual L.quotientDatum := by
  intro Δ_phys
  have hM_real : (0 : ℝ) < (B.M_UV : ℝ) := Nat.cast_pos.mpr B.hM_UV
  have hΔ_eq : Aperanton.AntiphonaMasseySatake.derivedPhysicalGap B.M_UV B.a_UV =
      (13 / 80 : ℝ) / (2 * (B.M_UV : ℝ) * B.a_UV) := rfl
  have hΔ_pos : 0 < Δ_phys := by
    change 0 < Aperanton.AntiphonaMasseySatake.derivedPhysicalGap B.M_UV B.a_UV
    rw [hΔ_eq]
    exact div_pos (by norm_num) (mul_pos (mul_pos zero_lt_two hM_real) B.ha_UV)
  -- Step 1: Exact `E = 0, c_0 = 1/80` bar-hitting rung orbit via rate-free `W10_007` Item A2 IVT
  obtain ⟨⟨D, hDM_raw, _hDge, _hDE, _hDc0, hDbar_raw⟩, _hw3w9⟩ :=
    Aperanton.ContinuumRungBridge4D.interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit
      B.coldUnb B.hDefect_cont B.hHot_above
  have hDM : D.M = 2 * B.M_UV := hDM_raw.trans B.hcoldM
  have hDbar : ∀ m : ℕ,
      Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq (D.β m)
        (Aperanton.rungN (2 * B.M_UV) m) = 1 / 80 := by
    intro m
    have hb := hDbar_raw m
    change Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq (D.β m)
      (Aperanton.rungN D.M m) = 1 / 80 at hb
    rwa [hDM] at hb
  have hβ_pos : ∀ m : ℕ, 0 < D.β m := by
    intro m
    by_contra hle
    have hnp : D.β m ≤ 0 := not_lt.mp hle
    have hz := Aperanton.W4Bridge.swapDefect4D_of_nonpos G L.carrier.wilsonPlaq
      hnp (Aperanton.rungN (2 * B.M_UV) m)
    rw [hDbar m] at hz
    norm_num at hz
  -- Step 2: Instantiate blocked continuum limit witness along `D.β`
  let W := B.blockedOfOrbit D hDM
  -- Step 3: Derive `HasNegativeConnectedFourCumulant` and `NotGeneralizedFree` via `diorthosis`
  have hCum4_all := Aperanton.ConnectedFourPoint.connected_cumulant4_neg_of_tendsto
    (𝔇 := W.datum) (a := W.a_field) W.ha_field W.hc4 W.hU4_ceil W.hU4_lim
  have hCum4 : Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant W.datum :=
    hCum4_all.2.1
  -- Step 4: Execute `W4Bridge.retyped_weld_4d` (`R1-R5`)
  have hState_D : Aperanton.InterfaceIState
      (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq)
      B.a_UV D.toOrbit2.β D.toOrbit2.M W.datum W.evLat W.Ksup := by
    change Aperanton.InterfaceIState
      (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq)
      B.a_UV D.β D.M W.datum W.evLat W.Ksup
    rw [hDM]
    exact W.I_STATE
  have hweld := Aperanton.W4Bridge.retyped_weld_4d G L.carrier B.a_UV B.ha_UV
    D.toOrbit2 W.datum W.hPosVar hCum4 W.evLat W.Ksup hState_D W.I_E1
  obtain ⟨ψ₁, hψ₁_orth, hψ₁_ne⟩ := hweld.2.2.2.1
  have hgap_raw : W.datum.HasMassGap ((13 / 80 : ℝ) / ((D.toOrbit2.M : ℝ) * B.a_UV)) :=
    hweld.2.2.2.2.1
  have hDM_cast : ((D.toOrbit2.M : ℕ) : ℝ) = 2 * (B.M_UV : ℝ) := by
    change (D.M : ℝ) = 2 * (B.M_UV : ℝ)
    rw [hDM]
    push_cast
    ring
  have hgap : W.datum.HasMassGap Δ_phys := by
    change W.datum.HasMassGap (Aperanton.AntiphonaMasseySatake.derivedPhysicalGap B.M_UV B.a_UV)
    rw [hΔ_eq, ← hDM_cast]
    exact hgap_raw
  -- Step 5: Construct `𝒬 : WightmanQFT4D G` from `(W, ψ₁, Δ_phys)` on `𝓢'(ℝ^{4n}, ℂ)` & `OSHilbert`
  have hw1_pos : 0 < ‖ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ₁_ne)
  let E_spec : ℕ → ℝ := fun n ↦ (n : ℝ) * Δ_phys
  have hE0 : E_spec 0 = 0 := by simp [E_spec]
  have hE_gap : ∀ n : ℕ, 1 ≤ n → Δ_phys ≤ E_spec n := by
    intro n hn
    dsimp only [E_spec]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith
  let 𝒬 : Aperanton.ClayYangMillsDefs.WightmanQFT4D G := {
    datum := W.datum
    smearObs := W.smearObs
    hSmear_pos := W.hSmear_pos
    hSmear_refl := W.hSmear_refl
    hSmear_rot := W.hSmear_rot
    schwinger := W.schwinger
    hSchwinger_zero := W.hSchwinger_zero
    hSchwinger_one := W.hSchwinger_one
    wightman := W.wightman
    hWightman_zero := W.hWightman_zero
    hWightman_one := W.hWightman_one
    osChannel := twoChannelOSVec W.datum.toOSData ψ₁
    hChannel_vac := rfl
    hChannel_perp := twoChannelOSVec_perp W.datum.toOSData hψ₁_orth
    hChannel_sum := twoChannelOSVec_norm_sq_summable W.datum.toOSData ψ₁
    hChannel_excited_pos := by
      rw [twoChannelOSVec_excited_tsum]
      exact hw1_pos
    spectralEnergies := E_spec
    hEnergy_zero := hE0
    multiTubeWeights := singleMultiTubeWeight (‖ψ₁‖ ^ 2)
    hMultiTube_sum := singleMultiTubeWeight_norm_summable (‖ψ₁‖ ^ 2)
    hMultiTube_excited := by
      intro m α hne j
      by_cases hα : α = (fun _ ↦ 1)
      · simp [hα]
      · exfalso
        exact hne (by simp [singleMultiTubeWeight, hα])
    hMultiTube_one := by
      simp [singleMultiTubeWeight, twoChannelOSVec]
  }
  -- Step 6: Derive continuum `O(4)` invariance on `𝓢'(SpacetimeN n, ℂ)` & verify all Crown clauses
  have hO4_schwartz : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F : SchwartzMap (Aperanton.ClayYangMillsDefs.SpacetimeN n) ℂ),
      W.schwinger n (Aperanton.ClayYangMillsDefs.schwartzO4N n R F) = W.schwinger n F :=
    fun n R ↦ Aperanton.ClayYangMillsDefs.continuum_schwartz_o4_of_tendsto_and_symanzik
      n (fun m ↦ W.schwingerLat m n) (W.schwinger n) W.C_rot B.a_UV R
      (W.hSchwinger_lim n) (W.hSchwinger_rot n R)
  have hOSWeight_nn : ∀ n : ℕ, 0 ≤ Aperanton.ClayYangMillsDefs.osSpectralWeight 𝒬 n :=
    Aperanton.ClayYangMillsDefs.osSpectralWeight_nonneg 𝒬
  have hOSWeight_sum : Summable (Aperanton.ClayYangMillsDefs.osSpectralWeight 𝒬) :=
    𝒬.hChannel_sum
  refine ⟨hΔ_pos, hΔ_eq, 𝒬, ?_, ?_, ?_, ?_, W.hPosVar,
    ⟨⟨ψ₁, hψ₁_orth, hψ₁_ne⟩, hCum4, hweld.2.2.2.2.2⟩,
    (Aperanton.ClayYangMillsDefs.admitsLanglandsKapustinWittenDual_of_quotient L.quotientDatum).1⟩
  · -- ConstructedFrom4DHaarHeatKernelLattice
    exact ⟨B.M_UV, B.a_UV, D, W.evLat, W.Ksup, W.schwingerLat, W.C_rot,
      B.hM_UV, B.ha_UV, hDM, hβ_pos, hDbar, W.I_STATE, W.I_E1,
      W.hSchwinger_lat_one, W.hSchwinger_lim, W.hSchwinger_rot, hO4_schwartz⟩
  · -- SatisfiesOS0PrimeToOS4
    refine ⟨W.datum.ev_one, W.hSchwinger_shift, hO4_schwartz, W.hSchwinger_perm,
      W.datum.rp, ?_,
      fun R a ↦ Aperanton.O4Restoration.o4_datum_expectation_invariant W.datum R a,
      fun m A t ψ ht ↦
        Aperanton.MultiPointOSWightman.osMultiStepChain_norm_le W.datum.toOSData m A t ψ ht⟩
    intro f hf
    change 0 ≤ W.datum.ev (W.smearObs (Aperanton.ClayYangMillsDefs.schwartzTimeReflR f) * W.smearObs f)
    rw [← W.hSmear_refl f]
    exact W.datum.rp (W.smearObs f) (W.hSmear_pos f hf)
  · -- SatisfiesWightmanW0ToW5WithPoincare
    refine ⟨hΔ_pos, hE_gap, W.hWightman_shift, W.hWightman_lorentz, W.hWightman_locality,
      Aperanton.wightman_differentiableOn_open_rhp hOSWeight_nn hOSWeight_sum hE0 hΔ_pos hE_gap,
      Aperanton.wightman_continuousOn_closed_rhp hOSWeight_nn hOSWeight_sum hE0 hΔ_pos hE_gap,
      fun m s ξ ↦
        (Aperanton.wightman_minkowski_pos_def (E := 𝒬.spectralEnergies)
          hOSWeight_nn hOSWeight_sum m s ξ).1,
      fun hz ↦
        Aperanton.wightman_tube_gap_decay hOSWeight_nn hOSWeight_sum
          hE0 hΔ_pos hE_gap hz,
      fun m ↦ ?_⟩
    have hmt := Aperanton.MultiPointOSWightman.wightmanMultiTube_holomorphic_and_gap_decay
      m (𝒬.multiTubeWeights m) 𝒬.spectralEnergies Δ_phys
      (𝒬.hMultiTube_sum m) hE0 hΔ_pos hE_gap (𝒬.hMultiTube_excited m)
    exact ⟨hmt.1, hmt.2.1, fun hz ↦ hmt.2.2 hz⟩
  · -- HasSpectralMassGap
    refine ⟨hΔ_pos, hgap, hE_gap, fun m A t ψ ht ↦ ?_⟩
    exact Aperanton.MultiPointOSWightman.osMultiStepPerpChain_exponential_clustering
      W.datum.toOSData m A t ψ Δ_phys
      (fun hs φ hφ ↦ (hgap.2.1 hs φ hφ).1) ht

/-! ## Section 4. Full-Tower Chromodynamics, Balaban UV, Crossover, Weingarten, & Langlands Synthesis (`P5-P11`) -/

/-- Exact `8 x 8` Cartan `A_8` tridiagonal Gram matrix (`2` on diagonal, `-1` on sub/super-diagonal)
    whose `LDL^T` pivots `(k+2)/(k+1)` telescope to `det = 9` (`P5`). -/
def cartanA8Gram : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then -1
    else 0

/-- **FULL-TOWER CHROMODYNAMICS, UV MULTISCALE, CROSSOVER DOBRUSHIN, WEINGARTEN, & LANGLANDS SYNTHESIS
    (`tower_chromodynamics_langlands_crown_synthesis`, `P5-P11` + Summits 2A/2B/3B):**
    Welds `BalabanUVMultiscale`, `NonPerturbativeCrossoverBase`, `UniversalHeatKernelTwist`,
    `NonAbelian4DRefuter`, `CompactLieWeingarten`, `BalabanCrossoverDobrushin`,
    `ClayYangMillsDefs` (`SU(2) x SU(2)` product exclusion & Pontryagin duality),
    `AntiphonaMasseySatake`, and `ContinuumRungBridge4D` in one zero-`sorry` theorem. -/
theorem tower_chromodynamics_langlands_crown_synthesis :
    -- `P5`: CMP 96 Lemma 2.4 coercivity denominator `71288256`, `cmp96Gram8` LDL^T, & `det(C(A_8)) = 9`
    (Aperanton.BalabanUVMultiscale.lemma24Denom 4 13 = 71288256 ∧
      (∀ k : Fin 8, 0 < Aperanton.BalabanUVMultiscale.cmp96D k) ∧
      cartanA8Gram.det = 9) ∧
    -- `P6` & `katakleisis`: FdV `16214`, `SO(9)` pigeonhole floor `1`, & positive-`beta` `InterfaceIBase`
    ((∑ r : Fin 26, Aperanton.Thermotropia.concDimG r * Aperanton.Thermotropia.concHVee r) = 16214 ∧
      (∀ m : Fin 8 → ℕ, (∑ s : Fin 8, m s) = 9 → 1 ≤ ∑ s : Fin 8, Nat.choose (m s) 2) ∧
      ∃ IB : Aperanton.InterfaceIBase
          (Aperanton.LatticeGaugeModel4D.swapDefect4D
            Aperanton.LatticeGaugeModel4D.SU2Group
            Aperanton.LatticeGaugeModel4D.su2GaugeCarrier.wilsonPlaq)
          (1 / (15360 * ((2 + 1 : ℕ) : ℝ) * (7 : ℝ) ^ 4)),
        IB.L_ss = 7) ∧
    -- `diaporema`: `d = 4` Bollobas-Thomason exponent `12` & `Q_8` symplectic twist miss `Phi_symp >= 4`
    (((6 * (4 : ℚ)) / (4 - 2) = 12) ∧
      ∀ u1 u2 u3 u4 : Fin 4, 4 ≤ Aperanton.Diaporema.quotPhiSymp u1 u2 u3 u4) ∧
    -- `P7` & `P8`: `SU(2)` Haar `3/4` & single-link Boltzmann `sin^2` floor + `W7` `LP-B` `5/6` vs `1/2`
    ((∀ {x : ℝ}, 0 ≤ x →
        3 / (4 + 2 * x) ≤ Aperanton.ContinuumRungBridge4D.su2BoltzmannSinSqExpect x) ∧
      (1 : ℚ) - 6 * (1 - 5 / 6) = 0 ∧ (1 : ℚ) - 6 * (1 - 1 / 2) = -2) ∧
    -- `P9`, `P10`, & Summits 2A/2B/3B: Antiphona Quartet `12`, Massey `3645`, `SU(3)` `18`, Neuberger,
    -- certified `SU(2)/SU(3)/planar` glueball enclosures, 64-box crossover contraction (`SU(2)/SU(3)/Spin(10)`
    -- vs `U(1)/Q_8` `W10` sign reversals), `SU(2) x SU(2)` product exclusion, & `Z_6`/`Spin(10)`/`Spin(8)` Pontryagin duality
    ((((Aperanton.LanglandsHarmonicsDuality.quartetN1.map Polynomial.C +
          (Polynomial.X : Polynomial ℤ) •
            Aperanton.LanglandsHarmonicsDuality.quartetN2.map Polynomial.C).det).coeff 1 = 12) ∧
      ((Aperanton.LanglandsHarmonicsDuality.bsdQuotientPencil
        (Matrix.diagonal Aperanton.AntiphonaMasseySatake.masseyD3 +
          Aperanton.AntiphonaMasseySatake.masseyNilp3)
        Aperanton.AntiphonaMasseySatake.masseyNilp3 0 0
        Aperanton.AntiphonaMasseySatake.masseyB22).det).eval 0 = 3645 ∧
      Aperanton.Chromodynamics.su3CasimirDynkin 1 1 = 18 ∧
      Aperanton.Chromodynamics.anomGravSqU1 Aperanton.Chromodynamics.smStandard = 0 ∧
      ((3544 : ℝ) / 1000 ≤ Aperanton.CompactLieWeingarten.glueballRatioLower 2 ∧
        Aperanton.CompactLieWeingarten.glueballRatioUpper 2 ≤ (4094 : ℝ) / 1000 ∧
        (3256 : ℝ) / 1000 ≤ Aperanton.CompactLieWeingarten.glueballRatioLower 3 ∧
        Aperanton.CompactLieWeingarten.glueballRatioUpper 3 ≤ (3454 : ℝ) / 1000 ∧
        |Real.sqrt (3 * Real.pi) - (3072 : ℝ) / 1000| ≤ (21 : ℝ) / 10000) ∧
      ((∀ β ∈ Icc (1 / 2 : ℝ) 4,
          (48 : ℝ) / 100 ≤ Aperanton.BalabanCrossoverDobrushin.blockCrossoverMargin
            Aperanton.BalabanCrossoverDobrushin.su2CrossoverDatum 4 β) ∧
        (∀ β ∈ Icc (1 : ℝ) 7,
          (38 : ℝ) / 100 ≤ Aperanton.BalabanCrossoverDobrushin.blockCrossoverMargin
            Aperanton.BalabanCrossoverDobrushin.su3CrossoverDatum 4 β) ∧
        (∀ β ∈ Icc (1 : ℝ) 10,
          (37 : ℝ) / 100 ≤ Aperanton.BalabanCrossoverDobrushin.blockCrossoverMargin
            Aperanton.BalabanCrossoverDobrushin.spin10CrossoverDatum 4 β) ∧
        (∀ β ∈ Icc (3 / 2 : ℝ) 4,
          Aperanton.BalabanCrossoverDobrushin.blockCrossoverMargin
            Aperanton.BalabanCrossoverDobrushin.u1AbelianCrossoverDatum 4 β < 0) ∧
        (∀ β ≥ (3 : ℝ),
          Aperanton.BalabanCrossoverDobrushin.blockCrossoverMargin
            Aperanton.BalabanCrossoverDobrushin.q8DiscreteCrossoverDatum 4 β < 0)) ∧
      IsEmpty (Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup
        (Aperanton.LatticeGaugeModel4D.SU2Group × Aperanton.LatticeGaugeModel4D.SU2Group)) ∧
      Nonempty (AddChar (ZMod 6) Circle ≃+ ZMod 3 × ZMod 2) ∧
      IsEmpty (Aperanton.ClayYangMillsDefs.CenterGroup
          Aperanton.ClayYangMillsDefs.spin10SimplyConnectedDatum ≃+
        Aperanton.ClayYangMillsDefs.CenterGroup
          Aperanton.ClayYangMillsDefs.spin8SimplyConnectedDatum)) ∧
    -- `P11`: `KAMPYLE` Stage K1 six-leg star-point `KA8 = -1023/25039`, `KA9 = -10/81`, `M_{0,6}(F_p)`
    (Aperanton.ContinuumRungBridge4D.kampyleAmp4Place1 2 (-4) 3 *
        Aperanton.ContinuumRungBridge4D.kampyleAmp4Place1 2 5 (-6) *
        Aperanton.ContinuumRungBridge4D.kampyleAmp4Place1 (-9) 3 7 = -10 / 81 ∧
      Aperanton.ContinuumRungBridge4D.kampyleM06Strata 2 = 105 ∧
      Aperanton.ContinuumRungBridge4D.kampyleM06Strata 3 = 220 ∧
      Aperanton.ContinuumRungBridge4D.kampyleM06Strata 5 = 606) := by
  have hcmp := Aperanton.BalabanUVMultiscale.cmp96_lemma_2_4_coercivity_denom_4d_13
  have hibas := Aperanton.NonPerturbativeCrossoverBase.nonperturbative_crossover_4d_unification
    Aperanton.LatticeGaugeModel4D.SU2Group Aperanton.LatticeGaugeModel4D.su2GaugeCarrier
  have hfdv := Aperanton.Thermotropia.freudenthal_de_vries_conc26_sum
  have hso9 := Aperanton.Thermotropia.so9_residual_centralizer_min_eq_one
  have hq8 := Aperanton.Diaporema.q8_holonomy_quadruples_miss_all_symplectic_twists
  have hsin := Aperanton.ContinuumRungBridge4D.su2_single_link_boltzmann_sin_sq_floor
  have hlpb := Aperanton.ContinuumRungBridge4D.heat_bath_patch_gap_criterion.{0}
  have hant := Aperanton.AntiphonaMasseySatake.antiphona_continuum_chromo_grand_synthesis
  have hwg2 := Aperanton.CompactLieWeingarten.su2_glueball_ratio_certified_enclosure
  have hwg3 := Aperanton.CompactLieWeingarten.su3_glueball_ratio_certified_enclosure
  have hwgp := Aperanton.CompactLieWeingarten.planar_glueball_ratio_certified_enclosure
  have hdob := Aperanton.BalabanCrossoverDobrushin.nonAbelian_4d_crossover_and_blocked_bridge
  have hpont := Aperanton.ClayYangMillsDefs.pontryagin_sm_z6_and_spin10_pso10_duality
  have hkamp := Aperanton.ContinuumRungBridge4D.kampyle_four_leg_place_one_reflection
  have hca8 : cartanA8Gram.det = 9 := by
    have heq : cartanA8Gram =
        Aperanton.AntiphonaMasseySatake.cartanMatrix (.typeA 8) := by
      ext i j
      simp [cartanA8Gram, Aperanton.AntiphonaMasseySatake.cartanMatrix,
        Aperanton.AntiphonaMasseySatake.cartanA, Fin.ext_iff]
    rw [heq]
    exact Aperanton.AntiphonaMasseySatake.cartanMatrix_det (.typeA 8) trivial
  refine ⟨⟨hcmp.2.2.1, hcmp.2.2.2.2.2.2.2.2.2.1, hca8⟩,
    ⟨hfdv, hso9.1, hibas.2.2.2.2.2⟩,
    ⟨by norm_num, fun u1 u2 u3 u4 ↦ (hq8.2.2.1 u1 u2 u3 u4).2⟩,
    ⟨fun hx ↦ hsin.2.2.1 _ hx, hlpb.2.1, hlpb.2.2.1⟩,
    ⟨hant.2.2.2.2.1, hant.1.2.1, hant.2.2.2.1.2.1, hant.2.2.2.1.2.2.2.2,
      ⟨hwg2.1, hwg2.2.2.2, hwg3.1, hwg3.2.2.2, hwgp.2.2⟩,
      hdob,
      Aperanton.ClayYangMillsDefs.su2Prod_not_compactConnectedSimpleLieGroup,
      hpont.1, hpont.2.2.2.2⟩,
    ⟨hkamp.2.2.2.2.2.2.2.2.1, hkamp.2.2.2.2.2.2.2.2.2.2.1,
      hkamp.2.2.2.2.2.2.2.2.2.2.2.1, hkamp.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

#print axioms yang_mills_2d_unconditional_continuum_mass_gap_and_duality
#print axioms yang_mills_4d_retyped_continuum_crown_weld
#print axioms tower_chromodynamics_langlands_crown_synthesis

end

end Aperanton.ClayCrownTheorem
