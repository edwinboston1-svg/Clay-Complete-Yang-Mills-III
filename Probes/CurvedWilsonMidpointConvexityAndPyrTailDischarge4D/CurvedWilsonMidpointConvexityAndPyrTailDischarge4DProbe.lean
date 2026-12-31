/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

/-!
# Positive Probe for `Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D`

Exercises `CWMP1`–`CWMP4` (`negLog_haarExpJacobian_midpoint_convex`,
`forestBall_poincare_and_curved_wilson_cube_midpoint_convex`,
`dirichlet_ball_smallField_subgamma_mgf_unconditional`,
`all20_dirichlet_ball_smallField_subgamma_mgf`,
`nonForest_translatedCube_gaugeFixed_subgamma_mgf`,
`pyr_collar_freeSeam_and_stopping_hoffB_master_weld`,
`all20_cwmp_pyr_and_freeSeam_hoffB_weld`,
`sameCollar_twoLayer_riccati_locality_and_cascade`, and
`su2_su3_cwmp_concrete_and_largeAngle_cosine_foil`), including **compiled unbent copies of
all four `Forged` controls** and a concrete `SU(2)` whole-row `hoffB` instantiation, with
zero `: True` theorems and zero proof holes (`Law 51`: `(UNB)` is not proved; `hoffB` is
not proved; `hseq` and `hmgf` (`hmgf_shell`) are not proved; `CLAY_STATEMENT_4D` remains
`OPEN`; the four-dimensional continuum Yang–Mills mass gap is not proved).
-/

set_option autoImplicit false

namespace Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.LieExpHaarJacobian4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVOctaveScales4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

noncomputable section

/-- Unbent copy of `Forged1`: `CWMP1a` (`negLog_haarExpJacobian_midpoint_convex`) with the
    genuine chart radius bound `‖x‖ ≤ r_jac`
    (`Forged1` bends `‖x‖ ≤ r_jac` to `‖x‖ ≤ 7`). -/
theorem probe_unbent_control1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_jac : ℝ, 0 < r_jac ∧
      r_jac ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      ∀ x y : EuclideanSpace ℝ
          (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
        ‖x‖ ≤ r_jac → ‖y‖ ≤ r_jac →
        -Real.log (haarExpJacobian
            (chartToLie (carrierRange L) (isClosed_carrierRange L)
              ((1 / 2 : ℝ) • (x + y)))) ≤
          (-Real.log (haarExpJacobian
              (chartToLie (carrierRange L) (isClosed_carrierRange L) x)) +
            -Real.log (haarExpJacobian
              (chartToLie (carrierRange L) (isClosed_carrierRange L) y))) / 2 -
            (killingRatio L / 384) * ‖x - y‖ ^ 2 := by
  obtain ⟨r_jac, hr_pos, hr_le, hconv⟩ := negLog_haarExpJacobian_midpoint_convex L
  refine ⟨r_jac, hr_pos, hr_le, ?_⟩
  intro x y hx hy
  exact hconv x y hx hy

/-- Unbent copy of `Forged2`: `CWMP1b` weak-coupling midpoint convexity with `β_0 ≤ β`
    (`Forged2` bends `β_0 ≤ β` to `0 ≤ β`). -/
theorem probe_unbent_control2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (R : ℕ) {c_0 : ℝ} (hc_0 : 0 < c_0) :
    ∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
        {β : ℝ} (W_ext : Link4D (cube4 M) → carrierRange L),
        β_0 ≤ β →
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e →
          frobNorm ((W_ext e).1.1 - 1) ≤ 2 * (c_0 / Real.sqrt β)) →
        ∀ x y : Fin (dynBallLinkCount M R z *
            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
          (∀ i, y i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
          curvedBallCubeNegLogDensity L β M R z W_ext (fun i ↦ (x i + y i) / 2) ≤
            (curvedBallCubeNegLogDensity L β M R z W_ext x +
              curvedBallCubeNegLogDensity L β M R z W_ext y) / 2 -
              (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y) := by
  obtain ⟨_, _, _, _, _, _, _, hweak⟩ :=
    forestBall_poincare_and_curved_wilson_cube_midpoint_convex L
  obtain ⟨β_0, hβ0, hmid⟩ := hweak R hc_0
  refine ⟨β_0, hβ0, ?_⟩
  intro M _ hM z β W_ext hβ_ge hW_ext x y hx hy
  exact hmid (M := M) hM z (β := β) W_ext hβ_ge hW_ext x y hx hy

/-- Unbent copy of `Forged3`: `CWMP2a` upper Bernstein MGF bound with the genuine pole
    bound `t * lam₁ < 1` (`Forged3` bends `< 1` to `≤ 2`). -/
theorem probe_unbent_control3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (r : ℕ) {c_0 : ℝ} (hc_0 : 0 < c_0) :
    ∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 2 * (2 * r) + 2 < M →
      ∀ {β : ℝ} (W_ext : Link4D (cube4 M) → G),
        β_0 ≤ β →
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e →
          frobNorm ((carrierOnto L (W_ext e)).1.1 - 1) ≤ 2 * (c_0 / Real.sqrt β)) →
        ∀ (z₀ : Site4D (cube4 M)) {t : ℝ}, 0 ≤ t →
          t * ((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) < 1 →
          (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
              (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                (fun u_in ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchBallLinks M (2 * r) 0 u_in W_ext) *
                  Real.exp (t * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                      (patchBallLinks M (2 * r) 0 u_in W_ext)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M (2 * r) 0 *
                        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                      (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity L β M (2 * r) 0
                        (fun e ↦ carrierOnto L (W_ext e)))
                      (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                        (cubeVecToGroupField L M (2 * r) 0
                          (fun e ↦ carrierOnto L (W_ext e)) x))))) u_in
              ∂(ballLinkHaar G M (2 * r) 0)) /
            ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
          Real.exp (t ^ 2 *
            (((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) *
              cubeBoltzmannExpect
                (dynBallLinkCount M (2 * r) 0 *
                  lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                (curvedBallCubeNegLogDensity L β M (2 * r) 0
                  (fun e ↦ carrierOnto L (W_ext e)))
                (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                  (cubeVecToGroupField L M (2 * r) 0
                    (fun e ↦ carrierOnto L (W_ext e)) x))) /
            (1 - t * ((256 * ballForestPoincareConst (2 * r)) /
              ((L.repDim : ℝ) * β)))) := by
  obtain ⟨β_0, hβ_0_pos, hcwmp2⟩ :=
    (dirichlet_ball_smallField_subgamma_mgf_unconditional L).2 r hc_0
  refine ⟨β_0, hβ_0_pos, ?_⟩
  intro M _ hM β W_ext hβ hW_ext z₀ t ht ht_pole
  have hup := (hcwmp2 (M := M) hM (β := β) W_ext hβ hW_ext).2.2.2.2.1
  exact hup z₀ (t := t) ht ht_pole

/-- Unbent copy of `Forged4` instantiated on `SU2Group` (`fssdSU2FaithfulCarrier`), keeping
    the **whole `hoffB`-ending conclusion** with `0 < η₀` (`Forged4` bends `0 < η₀` to
    `0 ≤ η₀`). -/
theorem probe_unbent_control4_su2_hoffB
    {ℓ_conf c_0 : ℝ} (hℓ : 0 < ℓ_conf) (hc_0 : 0 < c_0)
    {M₁ : ℕ} [NeZero M₁] {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀)
    {η₀ M_pyr : ℝ} (aSeq : ℕ → ℕ → ℝ) (hη₀ : 0 < η₀) (hM_pyr : 0 ≤ M_pyr)
    (hpyr : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      ∀ y : Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))),
        ∃ E_col : Set ((Link4D (cube4 (uvCoarseSide M₁ K s m)) → SU2Group) ×
            (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → SU2Group)),
          MeasurableSet E_col ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → SU2Group) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → SU2Group),
              E_col.indicator (fun p ↦
                iterTrajBoltzmann SU2Group fssdSU2FaithfulCarrier.wilsonPlaq (aSeq m)
                    (β_sc m) (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  Real.exp ((η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4) *
                    |pyrCondExpect SU2Group fssdSU2FaithfulCarrier.wilsonPlaq (aSeq m)
                      (β_sc m) (uvCoarseSide M₁ K s m) (m - s) R₀
                      (coarseProjSite (m - s) y)
                      (fun U ↦ faithfulRescaledCubeField fssdSU2FaithfulCarrier
                        (canonicalCubeScale fssdSU2FaithfulCarrier.c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (β_sc m)
                        (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                      p.1 p.2|)) p
              ∂((linkHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤ M_pyr ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → SU2Group) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → SU2Group),
              E_colᶜ.indicator (fun p ↦
                iterTrajBoltzmann SU2Group fssdSU2FaithfulCarrier.wilsonPlaq (aSeq m)
                    (β_sc m) (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  |pyrCondExpect SU2Group fssdSU2FaithfulCarrier.wilsonPlaq (aSeq m)
                    (β_sc m) (uvCoarseSide M₁ K s m) (m - s) R₀
                    (coarseProjSite (m - s) y)
                    (fun U ↦ faithfulRescaledCubeField fssdSU2FaithfulCarrier
                      (canonicalCubeScale fssdSU2FaithfulCarrier.c_R
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (β_sc m)
                      (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                    p.1 p.2| ^ k) p
              ∂((linkHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤
            (η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) *
              twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr fssdSU2FaithfulCarrier.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField fssdSU2FaithfulCarrier
                (canonicalCubeScale fssdSU2FaithfulCarrier.c_R
                  (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
          |siteCorr fssdSU2FaithfulCarrier.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField fssdSU2FaithfulCarrier
                (canonicalCubeScale fssdSU2FaithfulCarrier.c_R
                  (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  obtain ⟨_, _, hweld⟩ :=
    pyr_collar_freeSeam_and_stopping_hoffB_master_weld
      su2IsCompactConnectedSimpleLieGroup fssdSU2FaithfulCarrier
      hℓ hc_0 (M₁ := M₁) hβ_top hK_top hR₀
  exact hweld (η₀ := η₀) (M_pyr := M_pyr) aSeq hη₀ hM_pyr hpyr

private lemma probe_nf_r2_at_one_ext
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 9 ≤ M → ∀ {β s : ℝ}, β_0 ≤ β → 0 ≤ s →
        (∫ u_dyn : {e : Subtype (ballLinkPred M 2 0) //
              ¬ ballAxis0ForestPred M 2 0 e.1} → G,
            (translatedNonForestExpCubeEvent L M 2 0 1 (1 / Real.sqrt β)).indicator
              (fun u_dyn ↦
                wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchNonForestBallLinks M 2 0 u_dyn 1) *
                Real.exp ((-s) *
                  ((1 - plaqCubeCellField L.carrier.wilsonPlaq 0
                      (patchNonForestBallLinks M 2 0 u_dyn 1)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M 2 0 *
                        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                      (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity L β M 2 0 1)
                      (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) 0
                        (cubeVecToGroupField L M 2 0 1 x))))) u_dyn
            ∂(Measure.pi fun _ ↦ probHaar G)) /
          (∫ u_dyn : {e : Subtype (ballLinkPred M 2 0) //
                ¬ ballAxis0ForestPred M 2 0 e.1} → G,
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchNonForestBallLinks M 2 0 u_dyn 1)
            ∂(Measure.pi fun _ ↦ probHaar G)) ≤
        Real.exp (s ^ 2 *
          (((256 * ballForestPoincareConst 2) / ((L.repDim : ℝ) * β)) *
            cubeBoltzmannExpect
              (dynBallLinkCount M 2 0 *
                lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
              (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
              (curvedBallCubeNegLogDensity L β M 2 0 1)
              (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) 0
                (cubeVecToGroupField L M 2 0 1 x)))) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, _, _, _, hnf1⟩ := nonForest_translatedCube_gaugeFixed_subgamma_mgf L
  obtain ⟨β_0, hβ_0_pos, hm⟩ := hnf1 2 zero_lt_one
  refine ⟨β_0, hβ_0_pos, fun {M} _ hM9 {β s} hβ hs0 ↦ ?_⟩
  have h1_ext : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M 2 0 e →
      frobNorm ((carrierOnto L ((1 : Link4D (cube4 M) → G) e)).1.1 - 1) ≤
        2 * (1 / Real.sqrt β) := fun _ _ ↦ by
    change frobNorm ((carrierOnto L 1).1.1 - 1) ≤ _
    rw [map_one]
    have h0 : ((1 : carrierRange L).1.1 - 1) = 0 := sub_self 1
    rw [h0, frobNorm_zero]; positivity
  have h1_onto : (fun e : Link4D (cube4 M) ↦
      carrierOnto L ((1 : Link4D (cube4 M) → G) e)) = 1 := by
    funext _; exact map_one _
  have hb := hm (M := M) (by omega) 0 (β := β) 1 hβ h1_ext 0 (s := s) hs0
  simpa only [h1_onto] using hb

/-- Exercises `CWMP2b`, `CWMP2c`, `CWMP3b`, and `CWMP3c` on `SU2Group` and `.e8`
    (`translatedNonForestExpCubeEvent` non-comb gauge-fixed MGF and `8`-face `{2r+1, 2r+2}`
    same-collar Riccati cascade across all `9 ≤ M`). -/
theorem probe_cwmp2c_cwmp3c_nonForest_and_sameCollar_su2 :
    (∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 9 ≤ M → ∀ {β s : ℝ}, β_0 ≤ β → 0 ≤ s →
        (∫ u_dyn : {e : Subtype (ballLinkPred M 2 0) //
              ¬ ballAxis0ForestPred M 2 0 e.1} → SU2Group,
            (translatedNonForestExpCubeEvent su2IsCompactConnectedSimpleLieGroup
              M 2 0 1 (1 / Real.sqrt β)).indicator
              (fun u_dyn ↦
                wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (patchNonForestBallLinks M 2 0 u_dyn 1) *
                Real.exp ((-s) *
                  ((1 - plaqCubeCellField
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
                      (patchNonForestBallLinks M 2 0 u_dyn 1)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M 2 0 *
                        lieDimSubgroup (carrierRange su2IsCompactConnectedSimpleLieGroup)
                          (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
                      (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity su2IsCompactConnectedSimpleLieGroup
                        β M 2 0 1)
                      (fun x ↦ 1 - plaqCubeCellField
                        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0
                        (cubeVecToGroupField su2IsCompactConnectedSimpleLieGroup
                          M 2 0 1 x))))) u_dyn
            ∂(Measure.pi fun _ ↦ probHaar SU2Group)) /
          (∫ u_dyn : {e : Subtype (ballLinkPred M 2 0) //
                ¬ ballAxis0ForestPred M 2 0 e.1} → SU2Group,
            wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (patchNonForestBallLinks M 2 0 u_dyn 1)
            ∂(Measure.pi fun _ ↦ probHaar SU2Group)) ≤
        Real.exp (s ^ 2 *
          (((256 * ballForestPoincareConst 2) /
            ((su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β)) *
            cubeBoltzmannExpect
              (dynBallLinkCount M 2 0 *
                lieDimSubgroup (carrierRange su2IsCompactConnectedSimpleLieGroup)
                  (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
              (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
              (curvedBallCubeNegLogDensity su2IsCompactConnectedSimpleLieGroup β M 2 0 1)
              (fun x ↦ 1 - plaqCubeCellField
                (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0
                (cubeVecToGroupField su2IsCompactConnectedSimpleLieGroup M 2 0 1 x))))) ∧
    (∀ {M : ℕ} [NeZero M], 9 ≤ M →
      8 ≤ (twoLayerCollarPlaqs M 2 0).card ∧
      ∀ W : Link4D (cube4 M) → SU2Group,
        sameCollarRiccatiPot4D fssdSU2FaithfulCarrier.wilsonPlaq 16 M 2 4 0 W =
          1 * twoLayerCollarDeficit4D fssdSU2FaithfulCarrier.wilsonPlaq M 4 0 W ∧
        sameCollarRiccatiPot4D fssdSU2FaithfulCarrier.wilsonPlaq 16 M 2 4 0
          (patchBallLinks M 8 0 1 W) = 0) ∧
    (∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F)
        (_ : IsTopologicalGroup G_F) (_ : CompactSpace G_F) (_ : T2Space G_F)
        (_ : SecondCountableTopology G_F) (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (_FC_F : FaithfulGaugeCarrier G_F (CompactSimpleGaugeFamily.e8).faithfulRepDim),
      L_F.quotientDatum = (CompactSimpleGaugeFamily.e8).toCentralQuotientDatum ∧
      0 < killingRatio L_F / 384) := by
  refine ⟨probe_nf_r2_at_one_ext su2IsCompactConnectedSimpleLieGroup, ?_, ?_⟩
  · intro M _ hM9
    have hs_c : Continuous fssdSU2FaithfulCarrier.wilsonPlaq :=
      continuous_charPlaq SU2Group fssdSU2FaithfulCarrier.rep
    have hs_conj : ∀ g h : SU2Group,
        fssdSU2FaithfulCarrier.wilsonPlaq (g * h * g⁻¹) =
          fssdSU2FaithfulCarrier.wilsonPlaq h :=
      fun g h ↦ charPlaq_conj SU2Group fssdSU2FaithfulCarrier.rep g h
    have hsc := sameCollar_twoLayer_riccati_locality_and_cascade SU2Group hs_c hs_conj
      10 16 1 (M := M) (R := 2) (R_cut := 4) (by omega) 0
    have hcard8 := (hsc.1 (m := 2) (by omega) (by omega)).2
    refine ⟨hcard8, fun W ↦ ?_⟩
    have hp1 := hsc.2.1.1 W
    have h16 : (16 / 16 : ℝ) = 1 := by norm_num
    rw [h16] at hp1
    have hp2 := (hsc.2.2.1 (r := 4) (by omega)).2 W
    exact ⟨hp1, hp2⟩
  · obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq, hk, _⟩ :=
      all20_cwmp_pyr_and_freeSeam_hoffB_weld .e8
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq, hk⟩

/-- Exercises `CWMP4` (`su2_su3_cwmp_concrete_and_largeAngle_cosine_foil`), binding
    `ymExpect4D` on `SU2Group` and `SUNGroup 3` at `m = 2, R = 1, β = 48, c_tilt = 1`,
    together with concrete separation countermodels for all four staked forged controls! -/
theorem probe_cwmp4_ymExpect4D_su2_su3_and_forged_countermodels :
    ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq 48 (cube4 (2 * 2))
      (fun W ↦ Real.exp (1 * eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * 2) 1 W)) ≤
      Real.exp 50 ∧
    ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
      48 (cube4 (2 * 2))
      (fun W ↦ Real.exp (1 * eightFaceExtFlux4D
        (sunFaithfulGaugeCarrier 3 (by decide)) (2 * 2) 1 W)) ≤ Real.exp 225 ∧
    (-Real.log 0 = 0 ∧
      -(killingRatio su2IsCompactConnectedSimpleLieGroup / 384) * (4 : ℝ) < 0) ∧
    ((-Real.cos (2 * Real.pi / 3)) + (-Real.cos Real.pi)) / 2 <
      -Real.cos ((2 * Real.pi / 3 + Real.pi) / 2) ∧
    (Real.exp ((2 : ℝ) ^ 2 * 1 / (1 - (2 : ℝ) * 1)) < 1) ∧
    (Real.exp (((0 : ℝ) * (twoLoopSpacing 1 1 1) ^ 4) * 1) = 1 ∧
      ((0 : ℝ)⁻¹ * ((twoLoopSpacing 1 1 1)⁻¹) ^ 4) ^ 2 * (Nat.factorial 2 : ℝ) = 0) := by
  have hc := su2_su3_cwmp_concrete_and_largeAngle_cosine_foil
  have hym := hc.2.2.2.2.1 (m := 2) (R := 1) (by omega)
    (by norm_num : (0 : ℝ) < 48) zero_le_one (by norm_num)
  have hk_neg :
      -(killingRatio su2IsCompactConnectedSimpleLieGroup / 384) * (4 : ℝ) < 0 := by
    nlinarith [hc.1]
  have hpole : Real.exp ((2 : ℝ) ^ 2 * 1 / (1 - (2 : ℝ) * 1)) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  refine ⟨hym.1, hym.2, ⟨by simp, hk_neg⟩, hc.2.2.2.2.2.2.2, hpole, ⟨by simp, by simp⟩⟩

end

end Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DProbe
