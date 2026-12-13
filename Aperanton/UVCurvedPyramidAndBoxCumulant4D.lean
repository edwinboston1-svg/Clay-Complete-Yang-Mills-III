/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D
import Aperanton.PlanarSquareUrsellAndX3Exclusion4D
import Aperanton.IntraBlockHessianDecay4D

/-!
# Event-Split `L^4` / `L^8` Single-Pyramid Cumulant Localization, `N_g`-Color Multi-Channel
# `16`-Cycle Gaussian Cumulant, and First-Principles `cAFCubeUrsell4Const` Derivation
# (`Aperanton.UVCurvedPyramidAndBoxCumulant4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 16,
rows `UCPB1`–`UCPB5` (staked strictly prior to placing this file in `LEAN/`, commit `39b66b3c91`).

`W = 0` on Fubini product expectations, `L^4` / `L^8` Hölder and Cauchy–Schwarz inequalities,
Duhamel fundamental-theorem-of-calculus boundary-collar interpolation, finite-dimensional
multi-channel Gaussian Wick cumulants, and 1-loop / Caswell–Jones 2-loop asymptotic-freedom
scaling. Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **`UCPB1` (`JointTrajCfg`, `jointTrajHaar4D`, `jointTrajExpect`, `jointTrajCumulant4`,
  `jointTrajExpect_fubini_laws`, `connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect`,
  `jointTrajExpect_mul_sq_le`, `abs_jointTrajExpect_mul4_le`,
  `jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le`):**
  Constructs the joint coarse-plus-trajectory Gibbs measure on `(V, ω)`, proves exact zero-error
  Fubini pullbacks to `ymExpect4D`, `iterCoarseExpect`, and `iterCoarseCumulant4`, establishes
  that whenever `2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j))`
  (`1 ≤ R`), `Z ^ 4 * connSiteCumulant4` equals `jointTrajCumulant4` of the four single-pyramid
  conditional expectations `pyrCondExpect` **identically with zero error across all `r : ℕ`**,
  and proves the `L^∞`-free, `16^m`-free `L^4` / `L^8` measurable small-field event split
  `E[(g_i - ψ_i)^4] ≤ ε_good ^ 4 + 16 * M_8 ^ 4 * √p_bad` and `|jointTrajCumulant4 g -
  jointTrajCumulant4 ψ| ≤ 16 * B ^ 3 * ε`.
* **`UCPB2` (`interChanCovMat`, `blockDiagColorMat`, `gaussColorMultiChanQuad`, `gaussFullExpect`,
  `gaussFullCumulant4`, `multidim_gauss_multiChan_quad_four_conn_eq`,
  `multidim_gauss_color_multiChan_quad_four_conn_eq`, `freeGluonCurvMat`,
  `freeOrderedCurvSqFourPoint`, `cAFCubeUrsell4Const`, `cubeFieldFreeUrsell4_1Loop`,
  `cubeFieldFreeUrsell4_2Loop`, `freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen`,
  `cAFCubeUrsell4Const_1loop_and_2loop_derivation`):**
  Proves the exact `N_g`-color, `|J|`-channel Gaussian quadratic connected 4-point cumulant
  identity `16 * N_g * (Tr(M_{01} M_{12} M_{23} M_{30}) + Tr(M_{01} M_{13} M_{32} M_{20}) +
  Tr(M_{02} M_{21} M_{13} M_{30}))` on `(Fin N_g × I) → ℝ`, proves that on `J = Fin 6`
  (`planePair4D`) `freeOrderedCurvSqFourPoint N_g x = (1 / 16) * ymFreeUrsell4 N_g x` for every
  pairwise-distinct 4-tuple `x` (`108 * N_g / (π⁸ r¹⁶)` on `squareConfig4D r`, `0` on
  `tetraConfig4D r`), and derives the `π⁸`-free constant
  `cAFCubeUrsell4Const d c_R N_g = 1728 * N_g / (14641 * d⁴ * c_R⁸) =
  shortDistanceSquareVertexRatio N_g * (cAFCube d c_R N_g)²` (`81 / 239878144` on `SU(2)`
  fundamental) with exact `(d, c_R, Λ, r)`-independent kurtosis ratio `3 / (4 * N_g)` under both
  1-loop and Caswell–Jones `51 / 121` 2-loop running.
* **`UCPB3` (`pertDomExpect`, `pertDomCumulant4`,
  `smallDomain_perturbed_expect_and_cumulant4_diff_le`,
  `plaqCubeCellField_rescaled_bch_curv_quad_approx_le`):**
  Proves the `L^∞`-free small-domain perturbed-vs-Gaussian expectation and 4-point cumulant
  comparison purely in terms of `(δ_anh, ε_tail)` and Gaussian `L¹` moments, and decomposes the
  rescaled 24-face `plaqCubeCellField` observable into `latCurv4D` (`O(a)` remainder) and purely
  quadratic `linCurv4D` (`O(M₀² (M₁ + 3 M₀²))` commutator remainder).
* **`UCPB4` (`pyrIntBoltzmann`, `pyrCollarAction`, `pyrInterpExpect`, `pyrDuhamelCollarCov`,
  `pyrCondExpect_sub_eq_intervalIntegral_collarCov`,
  `faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box`):**
  Proves by `HasDerivAt` + FTC on `[0, 1]` that `pyrCondExpect ... V ω₁ - pyrCondExpect ... V ω₀ =
  ∫ t in 0..1, pyrDuhamelCollarCov ... t` isolating boundary-collar (`R ≤ torusInfDist ≤ R + 2`)
  couplings, and welds `UCPB1b,c` with `UPSW3` to upgrade `UCFC3a` from global `L^∞` over `(V, ω)`
  (impossible on antipodal coarse vortices) to the `16^m`-free `L^4` / `L^8` measurable
  small-field event weld on `(L_sc, F_sc)`.
* **`UCPB5` (`color_scaling_and_rare_spike_L4_vs_Linf_foils`,
  `stage3_curved_pyramid_and_box_cumulant_home_exports`):**
  Proves `SU(2)` / `SU(3)` benchmarks (`9 / 7744`, `81 / 239878144`, `3 / 32 < 1 / 4`,
  `4 < 44 / π²`) and the rare-spike `16^m` global `L^∞` divergence vs `(16^m)⁻¹ → 0` `L^4` decay
  witnessing why `UCPB4b`'s `L^4` / `L^8` split resolves the antipodal-vortex obstruction.

## What this file does not prove

* `faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box` (`UCPB4b`) takes the Jacobian drift bound
  `hε_jac`, single-pyramid `L^8` moment envelope `(hg8_le, hψ8_le)`, measurable small-field event
  localization `(G_good m x, p_bad m, ε_good m)`, and coarse-octave `s₁` cumulant approximation
  `hcoarse_s1` as explicit hypotheses; those non-perturbative curved Wilson-measure estimates are
  not proved unconditionally here.
* `UCPB2` and `UCPB3a` establish the exact multi-channel Gaussian `16 * N_g` cumulant, continuum
  1-loop / 2-loop `cAFCubeUrsell4Const` limits, and `L^∞`-free perturbed small-domain cumulant
  comparison on finite-dimensional Lebesgue spaces; they do not by themselves prove that the
  coarse stapled Wilson measure at octave `s₁` satisfies the small-domain hypothesis `w / W₀ ∈
  [e^{-δ}, e^{δ}]` with `p_bad → 0`.
* `(UNB)` is not proved. Unconditional `(2B)` `hUrsell4_lb` without the named `L^8` good-event and
  coarse-octave hypotheses is not proved. The four-dimensional continuum Yang-Mills mass gap is
  not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedPyramidAndBoxCumulant4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D Aperanton.DressedBlockedTheory4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D

noncomputable section

/-! ## Part 1 (`UCPB1a`): Joint `(V, ω)` Trajectory Gibbs Measure & Exact Fubini Equivalences -/

/-- Type of joint coarse-plus-trajectory configurations `(V, ω)` across `r` dyadic doublings. -/
abbrev JointTrajCfg (G : Type*) (Nc : Fin 4 → ℕ) (r : ℕ) : Type _ :=
  (Link4D Nc → G) × (TrajLink4D Nc r → G)

/-- Product Haar probability measure `(linkHaar4D G Nc).prod (trajHaar4D G Nc r)` on
    `JointTrajCfg G Nc r`. -/
def jointTrajHaar4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Measure (JointTrajCfg G Nc r) :=
  (linkHaar4D G Nc).prod (trajHaar4D G Nc r)

instance instIsProbabilityMeasureJointTrajHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    IsProbabilityMeasure (jointTrajHaar4D G Nc r) := by
  have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  unfold jointTrajHaar4D
  infer_instance

/-- Joint `(V, ω)` Gibbs expectation normalized by `wilsonPartition4D G s β₀ (scaleBox4D r Nc)`. -/
def jointTrajExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Ψ : JointTrajCfg G Nc r → ℝ) : ℝ :=
  (∫ p : JointTrajCfg G Nc r,
      iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * Ψ p ∂(jointTrajHaar4D G Nc r)) /
    wilsonPartition4D G s β₀ (scaleBox4D r Nc)

/-- Connected 4-point cumulant (zero-mean / centered form matching `iterCoarseCumulant4` and
    `connSiteCumulant4`) on `JointTrajCfg G Nc r`. -/
def jointTrajCumulant4 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (g : Fin 4 → JointTrajCfg G Nc r → ℝ) : ℝ :=
  jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, g i p) -
    jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 1 p) *
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 2 p * g 3 p) -
    jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 2 p) *
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 1 p * g 3 p) -
    jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 3 p) *
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 1 p * g 2 p)

lemma continuous_joint_trajLevelConfig (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ r),
      Continuous (fun p : JointTrajCfg G Nc r ↦ trajLevelConfig p.1 p.2 k hk)
  | 0, _ => continuous_fst
  | k + 1, hk =>
    continuous_pi fun e ↦
      (continuous_apply (⟨⟨k, hk⟩, e⟩ : TrajLink4D Nc r)).comp continuous_snd

lemma continuous_joint_trajTopConfig (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} :
    Continuous (fun p : JointTrajCfg G Nc r ↦ trajTopConfig p.1 p.2) :=
  continuous_joint_trajLevelConfig G r le_rfl

private lemma continuous_trajLevelConfig_fixedV (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} (V : Link4D Nc → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      Continuous (fun ω : TrajLink4D Nc r → G ↦ trajLevelConfig V ω k hk)
  | 0, _ => continuous_const
  | k + 1, hk => continuous_pi fun e ↦ continuous_apply (⟨⟨k, hk⟩, e⟩ : TrajLink4D Nc r)

lemma continuous_joint_iterTrajBoltzmann
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (fun p : JointTrajCfg G Nc r ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2) := by
  unfold iterTrajBoltzmann
  refine ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_joint_trajTopConfig G)).mul ?_
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  exact (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
    (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc) hs (aSeq j.1)).comp
    ((continuous_joint_trajLevelConfig G (j.1 + 1) j.isLt).prodMk
      (continuous_joint_trajLevelConfig G j.1 j.isLt.le))

lemma continuous_joint_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) :
    Continuous (fun p : JointTrajCfg G (cube4 M) r ↦
      pyrCondExpect G s aSeq β₀ M r R z F p.1 p.2) := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  let P_joint : (JointTrajCfg G (cube4 M) r × (Subtype (pyrLinkPred M r R z) → G)) →
      JointTrajCfg G (cube4 M) r :=
    fun q ↦ (q.1.1, patchPyrTraj M r R z q.2 q.1.2)
  have hP_cont : Continuous P_joint :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hB : Continuous (fun q : JointTrajCfg G (cube4 M) r ×
      (Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (P_joint q).1 (P_joint q).2) :=
    (continuous_joint_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r).comp hP_cont
  have hF_q : Continuous (fun q : JointTrajCfg G (cube4 M) r ×
      (Subtype (pyrLinkPred M r R z) → G) ↦
      F (trajTopConfig (P_joint q).1 (P_joint q).2)) :=
    (hF.comp (continuous_joint_trajTopConfig G)).comp hP_cont
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (p : JointTrajCfg G (cube4 M) r) (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r p.1 (patchPyrTraj M r R z u_in p.2))
    hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (p : JointTrajCfg G (cube4 M) r) (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r p.1 (patchPyrTraj M r R z u_in p.2) *
        F (trajTopConfig p.1 (patchPyrTraj M r R z u_in p.2)))
    (hB.mul hF_q) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hpart_s fun p ↦ (pyrCondPartition_pos G hs aSeq β₀ M r R z p.1 p.2).ne'

/-- Exact Fubini tower law
    `jointTrajExpect ... Ψ = iterCoarseExpect ... (fun V ↦ iterTrajExpect ... V (fun ω ↦ Ψ (V, ω)))`
    for continuous `Ψ`, together with `jointTrajExpect ... 1 = 1`, `ymExpect4D` top-level pullback,
    and `iterCoarseExpect` / `iterCoarseCumulant4` coarse pullback. -/
theorem jointTrajExpect_fubini_laws
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    (∀ {Ψ : JointTrajCfg G Nc r → ℝ}, Continuous Ψ →
      jointTrajExpect G s aSeq β₀ Nc r Ψ =
        iterCoarseExpect G s aSeq β₀ Nc r
          (fun V ↦ iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ (V, ω)))) ∧
    jointTrajExpect G s aSeq β₀ Nc r (fun _ ↦ 1) = 1 ∧
    (∀ {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous F →
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ F (trajTopConfig p.1 p.2)) =
        ymExpect4D G s β₀ (scaleBox4D r Nc) F) ∧
    (∀ {Φ : (Link4D Nc → G) → ℝ}, Continuous Φ →
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ Φ p.1) =
        iterCoarseExpect G s aSeq β₀ Nc r Φ) ∧
    (∀ (Φ : Fin 4 → (Link4D Nc → G) → ℝ), (∀ i, Continuous (Φ i)) →
      jointTrajCumulant4 G s aSeq β₀ Nc r (fun i p ↦ Φ i p.1) =
        iterCoarseCumulant4 G s aSeq β₀ Nc r Φ) := by
  have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hB_joint := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
  have hfub : ∀ {Ψ : JointTrajCfg G Nc r → ℝ}, Continuous Ψ →
      jointTrajExpect G s aSeq β₀ Nc r Ψ =
        iterCoarseExpect G s aSeq β₀ Nc r
          (fun V ↦ iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ (V, ω))) := by
    intro Ψ hΨ
    unfold jointTrajExpect iterCoarseExpect jointTrajHaar4D
    congr 1
    have hint : Integrable (fun p : JointTrajCfg G Nc r ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * Ψ p)
        ((linkHaar4D G Nc).prod (trajHaar4D G Nc r)) :=
      (hB_joint.mul hΨ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    dsimp only
    have hpart_eq := iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V
    have hZ_pos : 0 < iterTrajPartition G s aSeq β₀ Nc r V :=
      iterTrajExpect_pos_den G hs aSeq β₀ Nc r V
    unfold iterTrajExpect
    rw [← hpart_eq, mul_div_cancel₀ _ hZ_pos.ne']
  have hone : jointTrajExpect G s aSeq β₀ Nc r (fun _ ↦ 1) = 1 := by
    rw [hfub (Ψ := fun _ ↦ 1) continuous_const]
    have h1 : (fun V ↦ iterTrajExpect G s aSeq β₀ Nc r V (fun _ ↦ (1 : ℝ))) = fun _ ↦ 1 := by
      funext V
      exact iterTrajExpect_const G hs aSeq β₀ Nc r V 1
    rw [h1]
    unfold iterCoarseExpect
    simp only [mul_one]
    rw [iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    exact div_self (wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)).ne'
  have htop : ∀ {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous F →
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ F (trajTopConfig p.1 p.2)) =
        ymExpect4D G s β₀ (scaleBox4D r Nc) F := by
    intro F hF
    rw [hfub (Ψ := fun p ↦ F (trajTopConfig p.1 p.2))
      (hF.comp (continuous_joint_trajTopConfig G))]
    have hcond : (fun V ↦ iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ F (trajTopConfig V ω))) =
        iterCondExpect G s aSeq β₀ Nc r F :=
      funext fun V ↦ iterTrajExpect_top_eq_iterCondExpect G hs aSeq β₀ Nc r hF V
    rw [hcond, ymExpect4D_eq_iterStapled_expect G hs aSeq β₀ Nc r hF,
      iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    rfl
  have hcoarse : ∀ {Φ : (Link4D Nc → G) → ℝ}, Continuous Φ →
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ Φ p.1) =
        iterCoarseExpect G s aSeq β₀ Nc r Φ := by
    intro Φ hΦ
    rw [hfub (Ψ := fun p ↦ Φ p.1) (hΦ.comp continuous_fst)]
    congr 1
    funext V
    have hZ : 0 < iterTrajPartition G s aSeq β₀ Nc r V :=
      iterTrajExpect_pos_den G hs aSeq β₀ Nc r V
    unfold iterTrajExpect
    dsimp only
    rw [integral_mul_const]
    change (iterTrajPartition G s aSeq β₀ Nc r V * Φ V) /
      iterTrajPartition G s aSeq β₀ Nc r V = Φ V
    exact mul_div_cancel_left₀ (Φ V) hZ.ne'
  refine ⟨hfub, hone, htop, hcoarse, fun Φ hΦ ↦ ?_⟩
  unfold jointTrajCumulant4 iterCoarseCumulant4
  have hc4 : Continuous (fun V : Link4D Nc → G ↦ ∏ i : Fin 4, Φ i V) :=
    continuous_finsetProd Finset.univ fun i _ ↦ hΦ i
  have h4 := hcoarse (Φ := fun V ↦ ∏ i : Fin 4, Φ i V) hc4
  have h01 := hcoarse (Φ := fun V ↦ Φ 0 V * Φ 1 V) ((hΦ 0).mul (hΦ 1))
  have h23 := hcoarse (Φ := fun V ↦ Φ 2 V * Φ 3 V) ((hΦ 2).mul (hΦ 3))
  have h02 := hcoarse (Φ := fun V ↦ Φ 0 V * Φ 2 V) ((hΦ 0).mul (hΦ 2))
  have h13 := hcoarse (Φ := fun V ↦ Φ 1 V * Φ 3 V) ((hΦ 1).mul (hΦ 3))
  have h03 := hcoarse (Φ := fun V ↦ Φ 0 V * Φ 3 V) ((hΦ 0).mul (hΦ 3))
  have h12 := hcoarse (Φ := fun V ↦ Φ 1 V * Φ 2 V) ((hΦ 1).mul (hΦ 2))
  rw [h4, h01, h23, h02, h13, h03, h12]

/-! ## Part 2 (`UCPB1b`): Exact Zero-Error Single-Pyramid Representation of `connSiteCumulant4` -/

/-- **UCPB1b (`connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect`):**
    Whenever four `1`-local observables `φ : Site4D (scaleBox4D r (cube4 M)) → ... → ℝ` sit at
    sites `σ : Fin 4 → Site4D (scaleBox4D r (cube4 M))` whose coarse projections
    `z i := coarseProjSite r (σ i)` satisfy `2 * R + 3 ≤ torusInfDist M (z i) (z j)` (`1 ≤ R`),
    the rescaled fine 4-point connected cumulant `Z ^ 4 * connSiteCumulant4` equals **with zero
    approximation error** the joint `(V, ω)` 4-point cumulant `jointTrajCumulant4` of the four
    single-pyramid conditional expectations `pyrCondExpect ... (Z * centred φ (σ i))`! -/
theorem connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ Z : ℝ)
    {M r R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {φ : Site4D (scaleBox4D r (cube4 M)) → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hφ_cont : ∀ x, Continuous (φ x))
    (hφ_loc1 : ∀ (x : Site4D (scaleBox4D r (cube4 M)))
      (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        SiteNear4D (scaleBox4D r (cube4 M)) 1 x e.1 → U₁ e = U₂ e) → φ x U₁ = φ x U₂)
    (σ : Fin 4 → Site4D (scaleBox4D r (cube4 M)))
    (hsep : ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j))) :
    let F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ :=
      fun i U ↦ Z * centred s β₀ (scaleBox4D r (cube4 M)) φ (σ i) U
    let g : Fin 4 → JointTrajCfg G (cube4 M) r → ℝ :=
      fun i p ↦ pyrCondExpect G s aSeq β₀ M r R (coarseProjSite r (σ i)) (F i) p.1 p.2
    Z ^ 4 * connSiteCumulant4 G s β₀ (scaleBox4D r (cube4 M)) φ σ =
      jointTrajCumulant4 G s aSeq β₀ (cube4 M) r g ∧
    ∀ i : Fin 4, jointTrajExpect G s aSeq β₀ (cube4 M) r (g i) =
      ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (F i) := by
  intro F g
  let z : Fin 4 → Site4D (cube4 M) := fun i ↦ coarseProjSite r (σ i)
  have hF_cont : ∀ i : Fin 4, Continuous (F i) := fun i ↦
    continuous_const.mul ((hφ_cont (σ i)).sub continuous_const)
  have hg_cont : ∀ i : Fin 4, Continuous (g i) := fun i ↦
    continuous_joint_pyrCondExpect G hs aSeq β₀ M r R (z i) (hF_cont i)
  have hF_pyr_loc : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F i U₁ = F i U₂ := by
    intro i U₁ U₂ hU
    dsimp only [F]
    unfold centred
    rw [hφ_loc1 (σ i) U₁ U₂ fun e he ↦ hU e ?_]
    have hd1 : siteInfDist (σ i) e.1 ≤ 1 := siteNear4D_imp_siteInfDist_le he
    have hd2 : torusInfDist M (z i) (coarseProjSite r e.1) ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact (siteInfDist_coarseProjSite_le r (σ i) e.1).trans hd1
    omega
  have hlaws := jointTrajExpect_fubini_laws G hs aSeq β₀ (cube4 M) r
  have htower_eq : ∀ {H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}, Continuous H →
      ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) H =
        iterCoarseExpect G s aSeq β₀ (cube4 M) r
          (iterCondExpect G s aSeq β₀ (cube4 M) r H) := by
    intro H hH
    rw [ymExpect4D_eq_iterStapled_expect G hs aSeq β₀ (cube4 M) r hH,
      iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ (cube4 M) r]
    rfl
  -- 1. 4-point product equality:
  have h4_eq : ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ ∏ i : Fin 4, F i U) =
      jointTrajExpect G s aSeq β₀ (cube4 M) r (fun p ↦ ∏ i : Fin 4, g i p) := by
    rw [htower_eq (H := fun U ↦ ∏ i : Fin 4, F i U)
        (continuous_finsetProd Finset.univ fun i _ ↦ hF_cont i),
      hlaws.1 (Ψ := fun p ↦ ∏ i : Fin 4, g i p)
        (continuous_finsetProd Finset.univ fun i _ ↦ hg_cont i)]
    congr 1
    funext V
    exact iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ z (fun _ ↦ R)
      (fun i j hij ↦ by dsimp only [z]; have := hsep i j hij; omega) F hF_cont hF_pyr_loc V
  -- 2. Pair product equality for any `i ≠ j`:
  have h2_eq : ∀ (i j : Fin 4), i ≠ j →
      ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ F i U * F j U) =
        jointTrajExpect G s aSeq β₀ (cube4 M) r (fun p ↦ g i p * g j p) := by
    intro i j hij
    rw [htower_eq (H := fun U ↦ F i U * F j U) ((hF_cont i).mul (hF_cont j)),
      hlaws.1 (Ψ := fun p ↦ g i p * g j p) ((hg_cont i).mul (hg_cont j))]
    congr 1
    funext V
    let z2 : Fin 2 → Site4D (cube4 M) := ![z i, z j]
    let F2 : Fin 2 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ := ![F i, F j]
    have hsep2 : ∀ a b : Fin 2, a ≠ b → R + R + 3 ≤ torusInfDist M (z2 a) (z2 b) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · dsimp [z2, z]; have := hsep i j hij; omega
      · dsimp [z2, z]; have := hsep j i hij.symm; omega
      · exact absurd rfl hab
    have hc2 : ∀ a : Fin 2, Continuous (F2 a) := fun a ↦ by
      fin_cases a <;> simp [F2, hF_cont]
    have hl2 : ∀ (a : Fin 2) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
        (∀ e : Link4D (scaleBox4D r (cube4 M)),
          torusInfDist M (z2 a) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
        F2 a U₁ = F2 a U₂ := fun a ↦ by
      fin_cases a
      · exact hF_pyr_loc i
      · exact hF_pyr_loc j
    have hfac := iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ z2 (fun _ ↦ R)
      hsep2 F2 hc2 hl2 V
    simpa only [Fin.prod_univ_two, z2, F2, Matrix.cons_val_zero, Matrix.cons_val_one] using hfac
  -- 3. Single-site mean equality:
  have h1_eq : ∀ i : Fin 4,
      jointTrajExpect G s aSeq β₀ (cube4 M) r (g i) =
        ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (F i) := by
    intro i
    rw [htower_eq (hF_cont i), hlaws.1 (Ψ := g i) (hg_cont i)]
    congr 1
    funext V
    have hfac := iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ (k := 1)
      (fun _ ↦ z i) (fun _ ↦ R) (fun a b hab ↦ absurd (Subsingleton.elim a b) hab)
      (fun _ ↦ F i) (fun _ ↦ hF_cont i) (fun _ ↦ hF_pyr_loc i) V
    simpa only [Fin.prod_univ_one] using hfac.symm
  refine ⟨?_, h1_eq⟩
  -- Pull `Z^4` into `F i = Z * centred ...` across `connSiteCumulant4`:
  have hZ4 : (fun U ↦ ∏ i : Fin 4, F i U) =
      fun U ↦ Z ^ 4 * ∏ i : Fin 4, centred s β₀ (scaleBox4D r (cube4 M)) φ (σ i) U := by
    funext U
    dsimp only [F]
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    ring
  have hZ2 : ∀ i j : Fin 4,
      (fun U ↦ F i U * F j U) =
        fun U ↦ Z ^ 2 * (centred s β₀ (scaleBox4D r (cube4 M)) φ (σ i) U *
          centred s β₀ (scaleBox4D r (cube4 M)) φ (σ j) U) := by
    intro i j; funext U; dsimp only [F]; ring
  have hlin : ∀ (c : ℝ) (H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ),
      ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ c * H U) =
        c * ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) H := by
    intro c H
    unfold ymExpect4D
    have hpt : (fun U ↦ wilsonBoltzmann4D s β₀ U * (c * H U)) =
        fun U ↦ c * (wilsonBoltzmann4D s β₀ U * H U) := funext fun _ ↦ by ring
    rw [hpt, integral_const_mul, mul_div_assoc]
  unfold jointTrajCumulant4 connSiteCumulant4
  rw [← h4_eq, ← h2_eq 0 1 (by decide), ← h2_eq 2 3 (by decide),
    ← h2_eq 0 2 (by decide), ← h2_eq 1 3 (by decide),
    ← h2_eq 0 3 (by decide), ← h2_eq 1 2 (by decide),
    hZ4, hZ2 0 1, hZ2 2 3, hZ2 0 2, hZ2 1 3, hZ2 0 3, hZ2 1 2,
    hlin, hlin, hlin, hlin, hlin, hlin, hlin]
  ring

/-! ## Part 3 (`UCPB1c`): `L^4` Cauchy–Schwarz Cumulant Transfer & `16^m`-Free `L^8` Event Split -/

private lemma integrable_joint_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ : JointTrajCfg G Nc r → ℝ} (hΨ_meas : AEStronglyMeasurable Ψ (jointTrajHaar4D G Nc r))
    {C : ℝ} (hΨ_bdd : ∀ p, |Ψ p| ≤ C) :
    Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * Ψ p)
      (jointTrajHaar4D G Nc r) := by
  have hB := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
  have hC_nn : 0 ≤ max C 0 := le_max_right C 0
  have hdom : Integrable
      (fun p : JointTrajCfg G Nc r ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * max C 0)
      (jointTrajHaar4D G Nc r) :=
    (hB.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hdom.mono' (hB.aestronglyMeasurable.mul hΨ_meas) (Eventually.of_forall fun p ↦ ?_)
  have hw_pos := iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
  exact mul_le_mul_of_nonneg_left ((hΨ_bdd p).trans (le_max_left C 0)) hw_pos.le

private lemma jointTrajExpect_nonneg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ : JointTrajCfg G Nc r → ℝ} (hnn : ∀ p, 0 ≤ Ψ p) :
    0 ≤ jointTrajExpect G s aSeq β₀ Nc r Ψ := by
  unfold jointTrajExpect
  refine div_nonneg (integral_nonneg fun p ↦ ?_) (wilsonPartition4D_pos G hs β₀ _).le
  exact mul_nonneg (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2).le (hnn p)

private lemma jointTrajExpect_mono_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ₁ Ψ₂ : JointTrajCfg G Nc r → ℝ}
    (h₁_meas : AEStronglyMeasurable Ψ₁ (jointTrajHaar4D G Nc r))
    (h₂_meas : AEStronglyMeasurable Ψ₂ (jointTrajHaar4D G Nc r))
    {C₁ C₂ : ℝ} (h₁_bdd : ∀ p, |Ψ₁ p| ≤ C₁) (h₂_bdd : ∀ p, |Ψ₂ p| ≤ C₂)
    (hle : ∀ p, Ψ₁ p ≤ Ψ₂ p) :
    jointTrajExpect G s aSeq β₀ Nc r Ψ₁ ≤ jointTrajExpect G s aSeq β₀ Nc r Ψ₂ := by
  unfold jointTrajExpect
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β₀ _).le
  exact integral_mono (integrable_joint_of_bdd G hs aSeq β₀ Nc r h₁_meas h₁_bdd)
    (integrable_joint_of_bdd G hs aSeq β₀ Nc r h₂_meas h₂_bdd)
    fun p ↦ mul_le_mul_of_nonneg_left (hle p) (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2).le

/-- Elementary Gibbs Cauchy–Schwarz inequality on `jointTrajExpect` for bounded measurable
    functions `f, h`. -/
lemma jointTrajExpect_mul_sq_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {f h : JointTrajCfg G Nc r → ℝ}
    (hf_meas : AEStronglyMeasurable f (jointTrajHaar4D G Nc r))
    (hh_meas : AEStronglyMeasurable h (jointTrajHaar4D G Nc r))
    {Cf Ch : ℝ} (hf_bdd : ∀ p, |f p| ≤ Cf) (hh_bdd : ∀ p, |h p| ≤ Ch) :
    (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ f p * h p)) ^ 2 ≤
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f p) ^ 2) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (h p) ^ 2) := by
  have hCf_nn : 0 ≤ max Cf 0 := le_max_right Cf 0
  have hCh_nn : 0 ≤ max Ch 0 := le_max_right Ch 0
  have i_f2 := integrable_joint_of_bdd G hs aSeq β₀ Nc r (Ψ := fun p ↦ (f p) ^ 2)
    (hf_meas.pow 2) (C := (max Cf 0) ^ 2) fun p ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hf_bdd p).trans (le_max_left Cf 0)) 2
  have i_h2 := integrable_joint_of_bdd G hs aSeq β₀ Nc r (Ψ := fun p ↦ (h p) ^ 2)
    (hh_meas.pow 2) (C := (max Ch 0) ^ 2) fun p ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hh_bdd p).trans (le_max_left Ch 0)) 2
  have i_fh := integrable_joint_of_bdd G hs aSeq β₀ Nc r (Ψ := fun p ↦ f p * h p)
    (hf_meas.mul hh_meas) (C := max Cf 0 * max Ch 0) fun p ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hf_bdd p).trans (le_max_left Cf 0))
        ((hh_bdd p).trans (le_max_left Ch 0)) (abs_nonneg _) hCf_nn
  set Ef2 := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f p) ^ 2)
  set Eh2 := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (h p) ^ 2)
  set Efh := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ f p * h p)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Ef2 - 2 * t * Efh + Eh2 := by
    intro t
    have hnn : 0 ≤ jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (t * f p - h p) ^ 2) :=
      jointTrajExpect_nonneg G hs aSeq β₀ Nc r fun _ ↦ sq_nonneg _
    have hexp : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (t * f p - h p) ^ 2) =
        t ^ 2 * Ef2 - 2 * t * Efh + Eh2 := by
      unfold jointTrajExpect
      have hZ_ne := (wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)).ne'
      let g1 : JointTrajCfg G Nc r → ℝ :=
        fun p ↦ t ^ 2 * (iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (f p) ^ 2)
      let g2 : JointTrajCfg G Nc r → ℝ :=
        fun p ↦ (2 * t) * (iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (f p * h p))
      let g3 : JointTrajCfg G Nc r → ℝ :=
        fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (h p) ^ 2
      have ig1 : Integrable g1 (jointTrajHaar4D G Nc r) := i_f2.const_mul (t ^ 2)
      have ig2 : Integrable g2 (jointTrajHaar4D G Nc r) := i_fh.const_mul (2 * t)
      have ig12 : Integrable (fun p ↦ g1 p - g2 p) (jointTrajHaar4D G Nc r) := ig1.sub ig2
      have hpt : (fun p : JointTrajCfg G Nc r ↦
            iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (t * f p - h p) ^ 2) =
          fun p ↦ (g1 p - g2 p) + g3 p := by
        funext p; dsimp only [g1, g2, g3]; ring
      rw [hpt, integral_add (f := fun p ↦ g1 p - g2 p) (g := g3) ig12 i_h2,
        integral_sub (f := g1) (g := g2) ig1 ig2]
      dsimp only [g1, g2, g3]
      rw [integral_const_mul, integral_const_mul]
      dsimp only [Ef2, Eh2, Efh]
      unfold jointTrajExpect
      field_simp [hZ_ne]
    rwa [hexp] at hnn
  have hEf2_nn : 0 ≤ Ef2 := jointTrajExpect_nonneg G hs aSeq β₀ Nc r fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hEf2_nn with h0 | hpos
  · rw [← h0, zero_mul]
    by_cases hfh0 : Efh = 0
    · rw [hfh0]; norm_num
    · have ht := hquad ((Eh2 + 1) / (2 * Efh))
      rw [← h0, mul_zero, zero_sub] at ht
      have hmul : 2 * ((Eh2 + 1) / (2 * Efh)) * Efh = Eh2 + 1 := by
        field_simp [hfh0]
      linarith
  · have ht := hquad (Efh / Ef2)
    have hmul := mul_le_mul_of_nonneg_left ht hpos.le
    have hsimp : Ef2 * ((Efh / Ef2) ^ 2 * Ef2 - 2 * (Efh / Ef2) * Efh + Eh2) =
        Ef2 * Eh2 - Efh ^ 2 := by
      field_simp [hpos.ne']
      ring
    linarith

/-- 4-factor `L^4` Hölder inequality on `jointTrajExpect` for continuous functions. -/
lemma abs_jointTrajExpect_mul4_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {f₀ f₁ f₂ f₃ : JointTrajCfg G Nc r → ℝ}
    (hc₀ : Continuous f₀) (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃)
    {B₀ B₁ B₂ B₃ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hm₀ : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₀ p) ^ 4) ≤ B₀ ^ 4)
    (hm₁ : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₁ p) ^ 4) ≤ B₁ ^ 4)
    (hm₂ : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₂ p) ^ 4) ≤ B₂ ^ 4)
    (hm₃ : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₃ p) ^ 4) ≤ B₃ ^ 4) :
    |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ f₀ p * f₁ p * f₂ p * f₃ p)| ≤
      B₀ * B₁ * B₂ * B₃ := by
  have bdd_of_cont : ∀ {u : JointTrajCfg G Nc r → ℝ}, Continuous u → ∃ C, ∀ p, |u p| ≤ C := by
    intro u hu
    obtain ⟨C, hC⟩ := (isCompact_range hu.abs).bddAbove
    exact ⟨C, fun p ↦ hC (Set.mem_range_self p)⟩
  obtain ⟨C₀, hC₀⟩ := bdd_of_cont hc₀
  obtain ⟨C₁, hC₁⟩ := bdd_of_cont hc₁
  obtain ⟨C₂, hC₂⟩ := bdd_of_cont hc₂
  obtain ⟨C₃, hC₃⟩ := bdd_of_cont hc₃
  obtain ⟨C₀₁, hC₀₁⟩ := bdd_of_cont (hc₀.mul hc₁)
  obtain ⟨C₂₃, hC₂₃⟩ := bdd_of_cont (hc₂.mul hc₃)
  obtain ⟨C₀sq, hC₀sq⟩ := bdd_of_cont (hc₀.pow 2)
  obtain ⟨C₁sq, hC₁sq⟩ := bdd_of_cont (hc₁.pow 2)
  obtain ⟨C₂sq, hC₂sq⟩ := bdd_of_cont (hc₂.pow 2)
  obtain ⟨C₃sq, hC₃sq⟩ := bdd_of_cont (hc₃.pow 2)
  have hcs_top := jointTrajExpect_mul_sq_le G hs aSeq β₀ Nc r
    (f := fun p ↦ f₀ p * f₁ p) (h := fun p ↦ f₂ p * f₃ p)
    (hc₀.mul hc₁).aestronglyMeasurable (hc₂.mul hc₃).aestronglyMeasurable hC₀₁ hC₂₃
  have hcs_01 := jointTrajExpect_mul_sq_le G hs aSeq β₀ Nc r
    (f := fun p ↦ (f₀ p) ^ 2) (h := fun p ↦ (f₁ p) ^ 2)
    (hc₀.pow 2).aestronglyMeasurable (hc₁.pow 2).aestronglyMeasurable hC₀sq hC₁sq
  have hcs_23 := jointTrajExpect_mul_sq_le G hs aSeq β₀ Nc r
    (f := fun p ↦ (f₂ p) ^ 2) (h := fun p ↦ (f₃ p) ^ 2)
    (hc₂.pow 2).aestronglyMeasurable (hc₃.pow 2).aestronglyMeasurable hC₂sq hC₃sq
  have hp4 : ∀ {u : JointTrajCfg G Nc r → ℝ},
      (fun p ↦ ((u p) ^ 2) ^ 2) = fun p ↦ (u p) ^ 4 := fun {u} ↦ funext fun _ ↦ by ring
  have hp2 : ∀ {u v : JointTrajCfg G Nc r → ℝ},
      (fun p ↦ (u p * v p) ^ 2) = fun p ↦ (u p) ^ 2 * (v p) ^ 2 :=
    fun {u v} ↦ funext fun _ ↦ by ring
  rw [hp4, hp4] at hcs_01 hcs_23
  rw [hp2, hp2] at hcs_top
  have h01_nn := jointTrajExpect_nonneg G hs aSeq β₀ Nc r
    (Ψ := fun p ↦ (f₀ p) ^ 2 * (f₁ p) ^ 2) fun _ ↦ by positivity
  have h23_nn := jointTrajExpect_nonneg G hs aSeq β₀ Nc r
    (Ψ := fun p ↦ (f₂ p) ^ 2 * (f₃ p) ^ 2) fun _ ↦ by positivity
  have h01_sq : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₀ p) ^ 2 * (f₁ p) ^ 2)) ^ 2 ≤
      (B₀ ^ 2 * B₁ ^ 2) ^ 2 := by
    calc (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₀ p) ^ 2 * (f₁ p) ^ 2)) ^ 2
        ≤ jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₀ p) ^ 4) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₁ p) ^ 4) := hcs_01
      _ ≤ B₀ ^ 4 * B₁ ^ 4 :=
          mul_le_mul hm₀ hm₁
            (jointTrajExpect_nonneg G hs aSeq β₀ Nc r fun _ ↦ by positivity) (by positivity)
      _ = (B₀ ^ 2 * B₁ ^ 2) ^ 2 := by ring
  have h01_le : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₀ p) ^ 2 * (f₁ p) ^ 2) ≤
      B₀ ^ 2 * B₁ ^ 2 := by
    nlinarith [sq_nonneg (B₀ ^ 2 * B₁ ^ 2),
      show 0 ≤ B₀ ^ 2 * B₁ ^ 2 by positivity]
  have h23_sq : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₂ p) ^ 2 * (f₃ p) ^ 2)) ^ 2 ≤
      (B₂ ^ 2 * B₃ ^ 2) ^ 2 := by
    calc (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₂ p) ^ 2 * (f₃ p) ^ 2)) ^ 2
        ≤ jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₂ p) ^ 4) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₃ p) ^ 4) := hcs_23
      _ ≤ B₂ ^ 4 * B₃ ^ 4 :=
          mul_le_mul hm₂ hm₃
            (jointTrajExpect_nonneg G hs aSeq β₀ Nc r fun _ ↦ by positivity) (by positivity)
      _ = (B₂ ^ 2 * B₃ ^ 2) ^ 2 := by ring
  have h23_le : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₂ p) ^ 2 * (f₃ p) ^ 2) ≤
      B₂ ^ 2 * B₃ ^ 2 := by
    nlinarith [show 0 ≤ B₂ ^ 2 * B₃ ^ 2 by positivity]
  have hassoc : (fun p : JointTrajCfg G Nc r ↦ f₀ p * f₁ p * (f₂ p * f₃ p)) =
      fun p ↦ f₀ p * f₁ p * f₂ p * f₃ p := funext fun _ ↦ by ring
  rw [hassoc] at hcs_top
  have hsq_all : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ f₀ p * f₁ p * f₂ p * f₃ p)) ^ 2 ≤
      (B₀ * B₁ * B₂ * B₃) ^ 2 := by
    calc (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ f₀ p * f₁ p * f₂ p * f₃ p)) ^ 2
        ≤ jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₀ p) ^ 2 * (f₁ p) ^ 2) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (f₂ p) ^ 2 * (f₃ p) ^ 2) := hcs_top
      _ ≤ (B₀ ^ 2 * B₁ ^ 2) * (B₂ ^ 2 * B₃ ^ 2) :=
          mul_le_mul h01_le h23_le h23_nn (by positivity)
      _ = (B₀ * B₁ * B₂ * B₃) ^ 2 := by ring
  have hprod_nn : 0 ≤ B₀ * B₁ * B₂ * B₃ := by positivity
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_all hprod_nn)

private lemma sub_pow_eight_le_128 (a b : ℝ) :
    (a - b) ^ 8 ≤ 128 * (a ^ 8 + b ^ 8) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : ((a - b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h4 : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by nlinarith
  have h5 : ((a - b) ^ 4) ^ 2 ≤ (8 * (a ^ 4 + b ^ 4)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  have h6 : (a ^ 4 + b ^ 4) ^ 2 ≤ 2 * (a ^ 8 + b ^ 8) := by
    nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
  nlinarith

/-- **UCPB1c (`jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le`):**
    1. **Sharp `L^4` Cumulant Transfer (`≤ 16 * B^3 * ε`):** If `E[(g i)^4] ≤ B^4`,
       `E[(ψ i)^4] ≤ B^4`, and `E[(g i - ψ i)^4] ≤ ε^4` (`0 ≤ B`, `0 ≤ ε`), then
       `|jointTrajCumulant4 ... g - jointTrajCumulant4 ... ψ| ≤ 16 * B ^ 3 * ε` with **zero `L^∞`
       hypothesis** on `g` or `ψ`!
    2. **`16^m`-Free `L^8` Small-Field Event Split:** If `G_good` is measurable,
       `|g i p - ψ i p| ≤ ε_good` on `G_good`, `E[(g i)^8] ≤ M_8^8`, `E[(ψ i)^8] ≤ M_8^8`, and
       `E[G_goodᶜ.indicator 1] ≤ p_bad`, then `E[(g i)^4] ≤ M_8^4`, `E[(ψ i)^4] ≤ M_8^4`, and
       `E[(g i - ψ i)^4] ≤ ε_good ^ 4 + 16 * M_8 ^ 4 * Real.sqrt p_bad`! -/
theorem jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {g ψ : Fin 4 → JointTrajCfg G Nc r → ℝ}
    (hg_cont : ∀ i, Continuous (g i)) (hψ_cont : ∀ i, Continuous (ψ i)) :
    (∀ {B ε : ℝ}, 0 ≤ B → 0 ≤ ε →
      (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 4) ≤ B ^ 4) →
      (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ i p) ^ 4) ≤ B ^ 4) →
      (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p - ψ i p) ^ 4) ≤ ε ^ 4) →
      |jointTrajCumulant4 G s aSeq β₀ Nc r g - jointTrajCumulant4 G s aSeq β₀ Nc r ψ| ≤
        16 * B ^ 3 * ε) ∧
    (∀ (G_good : Set (JointTrajCfg G Nc r)), MeasurableSet G_good →
      ∀ {M_8 ε_good p_bad : ℝ}, 0 ≤ M_8 → 0 ≤ ε_good → 0 ≤ p_bad →
        (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 8) ≤ M_8 ^ 8) →
        (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ i p) ^ 8) ≤ M_8 ^ 8) →
        (∀ (i : Fin 4) (p : JointTrajCfg G Nc r), p ∈ G_good → |g i p - ψ i p| ≤ ε_good) →
        jointTrajExpect G s aSeq β₀ Nc r (G_goodᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad →
        (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 4) ≤ M_8 ^ 4) ∧
        (∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ i p) ^ 4) ≤ M_8 ^ 4) ∧
        (∀ i : Fin 4,
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p - ψ i p) ^ 4) ≤
            ε_good ^ 4 + 16 * M_8 ^ 4 * Real.sqrt p_bad)) := by
  have : IsProbabilityMeasure (jointTrajHaar4D G Nc r) := by
    unfold jointTrajHaar4D linkHaar4D trajHaar4D; infer_instance
  have hone := (jointTrajExpect_fubini_laws G hs aSeq β₀ Nc r).2.1
  have h1_4 : jointTrajExpect G s aSeq β₀ Nc r (fun _ ↦ (1 : ℝ) ^ 4) ≤ (1 : ℝ) ^ 4 := by
    norm_num [hone]
  have hlin_sub : ∀ {u v : JointTrajCfg G Nc r → ℝ}, Continuous u → Continuous v →
      jointTrajExpect G s aSeq β₀ Nc r u - jointTrajExpect G s aSeq β₀ Nc r v =
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ u p - v p) := by
    intro u v hu hv
    have hB := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
    have iu : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * u p)
        (jointTrajHaar4D G Nc r) :=
      (hB.mul hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have iv : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * v p)
        (jointTrajHaar4D G Nc r) :=
      (hB.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold jointTrajExpect
    rw [← sub_div, ← integral_sub iu iv]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp only [mul_sub])
  have hlin_add : ∀ {u v : JointTrajCfg G Nc r → ℝ}, Continuous u → Continuous v →
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ u p + v p) =
        jointTrajExpect G s aSeq β₀ Nc r u + jointTrajExpect G s aSeq β₀ Nc r v := by
    intro u v hu hv
    have hB := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
    have iu : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * u p)
        (jointTrajHaar4D G Nc r) :=
      (hB.mul hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have iv : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * v p)
        (jointTrajHaar4D G Nc r) :=
      (hB.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold jointTrajExpect
    rw [← add_div, ← integral_add iu iv]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp only [mul_add])
  refine ⟨?_, ?_⟩
  · intro B ε hB hε hg4 hψ4 hd4
    let d : Fin 4 → JointTrajCfg G Nc r → ℝ := fun i p ↦ g i p - ψ i p
    have hd_cont : ∀ i, Continuous (d i) := fun i ↦ (hg_cont i).sub (hψ_cont i)
    -- 1. 4-point difference `≤ 4 * B^3 * ε`:
    have h4_diff : |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, g i p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, ψ i p)| ≤
        4 * B ^ 3 * ε := by
      rw [hlin_sub (continuous_finsetProd Finset.univ fun i _ ↦ hg_cont i)
        (continuous_finsetProd Finset.univ fun i _ ↦ hψ_cont i)]
      let t₀ : JointTrajCfg G Nc r → ℝ := fun p ↦ d 0 p * g 1 p * g 2 p * g 3 p
      let t₁ : JointTrajCfg G Nc r → ℝ := fun p ↦ ψ 0 p * d 1 p * g 2 p * g 3 p
      let t₂ : JointTrajCfg G Nc r → ℝ := fun p ↦ ψ 0 p * ψ 1 p * d 2 p * g 3 p
      let t₃ : JointTrajCfg G Nc r → ℝ := fun p ↦ ψ 0 p * ψ 1 p * ψ 2 p * d 3 p
      have hc_t₀ : Continuous t₀ := (((hd_cont 0).mul (hg_cont 1)).mul (hg_cont 2)).mul (hg_cont 3)
      have hc_t₁ : Continuous t₁ := (((hψ_cont 0).mul (hd_cont 1)).mul (hg_cont 2)).mul (hg_cont 3)
      have hc_t₂ : Continuous t₂ := (((hψ_cont 0).mul (hψ_cont 1)).mul (hd_cont 2)).mul (hg_cont 3)
      have hc_t₃ : Continuous t₃ := (((hψ_cont 0).mul (hψ_cont 1)).mul (hψ_cont 2)).mul (hd_cont 3)
      have htel : (fun p : JointTrajCfg G Nc r ↦ (∏ i : Fin 4, g i p) - ∏ i : Fin 4, ψ i p) =
          fun p ↦ ((t₀ p + t₁ p) + t₂ p) + t₃ p := by
        funext p
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        dsimp only [t₀, t₁, t₂, t₃, d]
        ring
      rw [htel,
        hlin_add (u := fun p ↦ (t₀ p + t₁ p) + t₂ p) (v := t₃)
          ((hc_t₀.add hc_t₁).add hc_t₂) hc_t₃,
        hlin_add (u := fun p ↦ t₀ p + t₁ p) (v := t₂) (hc_t₀.add hc_t₁) hc_t₂,
        hlin_add (u := t₀) (v := t₁) hc_t₀ hc_t₁]
      have b₀ := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
        (hd_cont 0) (hg_cont 1) (hg_cont 2) (hg_cont 3) hε hB hB hB (hd4 0) (hg4 1) (hg4 2) (hg4 3)
      have b₁ := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
        (hψ_cont 0) (hd_cont 1) (hg_cont 2) (hg_cont 3) hB hε hB hB (hψ4 0) (hd4 1) (hg4 2) (hg4 3)
      have b₂ := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
        (hψ_cont 0) (hψ_cont 1) (hd_cont 2) (hg_cont 3) hB hB hε hB (hψ4 0) (hψ4 1) (hd4 2) (hg4 3)
      have b₃ := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
        (hψ_cont 0) (hψ_cont 1) (hψ_cont 2) (hd_cont 3) hB hB hB hε (hψ4 0) (hψ4 1) (hψ4 2) (hd4 3)
      have htri : |((jointTrajExpect G s aSeq β₀ Nc r t₀ +
              jointTrajExpect G s aSeq β₀ Nc r t₁) +
            jointTrajExpect G s aSeq β₀ Nc r t₂) +
          jointTrajExpect G s aSeq β₀ Nc r t₃| ≤
          |jointTrajExpect G s aSeq β₀ Nc r t₀| + |jointTrajExpect G s aSeq β₀ Nc r t₁| +
            |jointTrajExpect G s aSeq β₀ Nc r t₂| + |jointTrajExpect G s aSeq β₀ Nc r t₃| := by
        have a1 := abs_add_le ((jointTrajExpect G s aSeq β₀ Nc r t₀ +
          jointTrajExpect G s aSeq β₀ Nc r t₁) + jointTrajExpect G s aSeq β₀ Nc r t₂)
          (jointTrajExpect G s aSeq β₀ Nc r t₃)
        have a2 := abs_add_le (jointTrajExpect G s aSeq β₀ Nc r t₀ +
          jointTrajExpect G s aSeq β₀ Nc r t₁) (jointTrajExpect G s aSeq β₀ Nc r t₂)
        have a3 := abs_add_le (jointTrajExpect G s aSeq β₀ Nc r t₀)
          (jointTrajExpect G s aSeq β₀ Nc r t₁)
        linarith
      calc _ ≤ |jointTrajExpect G s aSeq β₀ Nc r t₀| + |jointTrajExpect G s aSeq β₀ Nc r t₁| +
                |jointTrajExpect G s aSeq β₀ Nc r t₂| +
                |jointTrajExpect G s aSeq β₀ Nc r t₃| := htri
        _ ≤ (ε * B * B * B) + (B * ε * B * B) + (B * B * ε * B) + (B * B * B * ε) := by
            linarith [b₀, b₁, b₂, b₃]
        _ = 4 * B ^ 3 * ε := by ring
    -- 2. Pair bounds `|E[g_i g_j]| ≤ B^2`, `|E[ψ_i ψ_j]| ≤ B^2`, and `≤ 2 B ε`:
    have hg2_le : ∀ i j : Fin 4,
        |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g i p * g j p)| ≤ B ^ 2 := by
      intro i j
      have hb := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
        (hg_cont i) (hg_cont j) continuous_const continuous_const
        hB hB zero_le_one zero_le_one (hg4 i) (hg4 j) h1_4 h1_4
      simpa [mul_one, sq] using hb
    have hψ2_le : ∀ i j : Fin 4,
        |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ i p * ψ j p)| ≤ B ^ 2 := by
      intro i j
      have hb := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
        (hψ_cont i) (hψ_cont j) continuous_const continuous_const
        hB hB zero_le_one zero_le_one (hψ4 i) (hψ4 j) h1_4 h1_4
      simpa [mul_one, sq] using hb
    have hp_diff : ∀ i j k l : Fin 4,
        |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g i p * g j p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g k p * g l p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ i p * ψ j p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ k p * ψ l p)| ≤
          4 * B ^ 3 * ε := by
      intro i j k l
      have hd2 : ∀ a b : Fin 4,
          |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g a p * g b p) -
              jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ a p * ψ b p)| ≤ 2 * B * ε := by
        intro a b
        rw [hlin_sub (u := fun p ↦ g a p * g b p) (v := fun p ↦ ψ a p * ψ b p)
          ((hg_cont a).mul (hg_cont b)) ((hψ_cont a).mul (hψ_cont b))]
        have htel2 : (fun p : JointTrajCfg G Nc r ↦ g a p * g b p - ψ a p * ψ b p) =
            fun p ↦ (d a p * g b p * 1 * 1) + (ψ a p * d b p * 1 * 1) := by
          funext p; dsimp only [d]; ring
        rw [htel2, hlin_add
          (u := fun p ↦ d a p * g b p * 1 * 1)
          (v := fun p ↦ ψ a p * d b p * 1 * 1)
          ((((hd_cont a).mul (hg_cont b)).mul continuous_const).mul continuous_const)
          ((((hψ_cont a).mul (hd_cont b)).mul continuous_const).mul continuous_const)]
        have s1 := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
          (hd_cont a) (hg_cont b) continuous_const continuous_const
          hε hB zero_le_one zero_le_one (hd4 a) (hg4 b) h1_4 h1_4
        have s2 := abs_jointTrajExpect_mul4_le G hs aSeq β₀ Nc r
          (hψ_cont a) (hd_cont b) continuous_const continuous_const
          hB hε zero_le_one zero_le_one (hψ4 a) (hd4 b) h1_4 h1_4
        calc _ ≤ |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ d a p * g b p * 1 * 1)| +
                  |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ a p * d b p * 1 * 1)| :=
              abs_add_le _ _
          _ ≤ (ε * B * 1 * 1) + (B * ε * 1 * 1) := add_le_add s1 s2
          _ = 2 * B * ε := by ring
      set A₁ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g i p * g j p)
      set A₂ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g k p * g l p)
      set C₁ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ i p * ψ j p)
      set C₂ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ k p * ψ l p)
      calc |A₁ * A₂ - C₁ * C₂|
          = |(A₁ - C₁) * A₂ + C₁ * (A₂ - C₂)| := congrArg abs (by ring)
        _ ≤ |(A₁ - C₁) * A₂| + |C₁ * (A₂ - C₂)| := abs_add_le _ _
        _ = |A₁ - C₁| * |A₂| + |C₁| * |A₂ - C₂| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * B * ε) * B ^ 2 + B ^ 2 * (2 * B * ε) :=
            add_le_add
              (mul_le_mul (hd2 i j) (hg2_le k l) (abs_nonneg _) (by positivity))
              (mul_le_mul (hψ2_le i j) (hd2 k l) (abs_nonneg _) (by positivity))
        _ = 4 * B ^ 3 * ε := by ring
    unfold jointTrajCumulant4
    set X₄ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, g i p) -
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, ψ i p)
    set P₁ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 1 p) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 2 p * g 3 p) -
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 1 p) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 2 p * ψ 3 p)
    set P₂ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 2 p) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 1 p * g 3 p) -
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 2 p) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 1 p * ψ 3 p)
    set P₃ := jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 3 p) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 1 p * g 2 p) -
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 3 p) *
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 1 p * ψ 2 p)
    have hcomb : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, g i p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 1 p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 2 p * g 3 p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 2 p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 1 p * g 3 p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 3 p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 1 p * g 2 p)) -
        (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ∏ i : Fin 4, ψ i p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 1 p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 2 p * ψ 3 p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 2 p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 1 p * ψ 3 p) -
          jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 3 p) *
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 1 p * ψ 2 p)) =
        ((X₄ - P₁) - P₂) - P₃ := by
      dsimp only [X₄, P₁, P₂, P₃]; ring
    rw [hcomb]
    have t1 := abs_sub ((X₄ - P₁) - P₂) P₃
    have t2 := abs_sub (X₄ - P₁) P₂
    have t3 := abs_sub X₄ P₁
    linarith [h4_diff, hp_diff 0 1 2 3, hp_diff 0 2 1 3, hp_diff 0 3 1 2]
  · intro G_good hG_meas M_8 ε_good p_bad hM_nn hε_nn hp_nn hg8 hψ8 hgood hp_le
    have h4_of_8 : ∀ {u : JointTrajCfg G Nc r → ℝ}, Continuous u →
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (u p) ^ 8) ≤ M_8 ^ 8 →
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (u p) ^ 4) ≤ M_8 ^ 4 := by
      intro u hu hu8
      obtain ⟨Cu, hCu⟩ := (isCompact_range (hu.pow 4).abs).bddAbove
      have hcs := jointTrajExpect_mul_sq_le G hs aSeq β₀ Nc r
        (f := fun p ↦ (u p) ^ 4) (h := fun _ ↦ 1)
        (hu.pow 4).aestronglyMeasurable continuous_const.aestronglyMeasurable
        (fun p ↦ hCu (Set.mem_range_self p)) (fun _ ↦ le_rfl)
      have hsq1 : (fun p : JointTrajCfg G Nc r ↦ ((u p) ^ 4) ^ 2) = fun p ↦ (u p) ^ 8 :=
        funext fun _ ↦ by ring
      have h1sq : (fun _ : JointTrajCfg G Nc r ↦ (1 : ℝ) ^ 2) = fun _ ↦ 1 :=
        funext fun _ ↦ one_pow 2
      simp only [mul_one, hsq1, h1sq, hone] at hcs
      have hsq_le : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (u p) ^ 4)) ^ 2 ≤
          (M_8 ^ 4) ^ 2 := by
        calc (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (u p) ^ 4)) ^ 2
            ≤ M_8 ^ 8 := hcs.trans hu8
          _ = (M_8 ^ 4) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    refine ⟨fun i ↦ h4_of_8 (hg_cont i) (hg8 i), fun i ↦ h4_of_8 (hψ_cont i) (hψ8 i),
      fun i ↦ ?_⟩
    let d := fun p : JointTrajCfg G Nc r ↦ g i p - ψ i p
    have hd_cont : Continuous d := (hg_cont i).sub (hψ_cont i)
    -- Bound `E[d^8] ≤ 256 * M_8^8 = (16 * M_8^4)^2`:
    obtain ⟨Cd8, hCd8⟩ := (isCompact_range (hd_cont.pow 8).abs).bddAbove
    obtain ⟨Cg8, hCg8⟩ := (isCompact_range ((hg_cont i).pow 8).abs).bddAbove
    obtain ⟨Cψ8, hCψ8⟩ := (isCompact_range ((hψ_cont i).pow 8).abs).bddAbove
    have hd8_le : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 8) ≤ (16 * M_8 ^ 4) ^ 2 := by
      let maj := fun p : JointTrajCfg G Nc r ↦ 128 * ((g i p) ^ 8 + (ψ i p) ^ 8)
      have hmaj_cont : Continuous maj :=
        continuous_const.mul (((hg_cont i).pow 8).add ((hψ_cont i).pow 8))
      obtain ⟨Cm, hCm⟩ := (isCompact_range hmaj_cont.abs).bddAbove
      have hmono := jointTrajExpect_mono_bdd G hs aSeq β₀ Nc r
        (Ψ₁ := fun p ↦ (d p) ^ 8) (Ψ₂ := maj)
        (hd_cont.pow 8).aestronglyMeasurable hmaj_cont.aestronglyMeasurable
        (fun p ↦ hCd8 (Set.mem_range_self p)) (fun p ↦ hCm (Set.mem_range_self p))
        (fun p ↦ sub_pow_eight_le_128 (g i p) (ψ i p))
      have hmaj_eq : jointTrajExpect G s aSeq β₀ Nc r maj =
          128 * (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 8) +
            jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ i p) ^ 8)) := by
        have hlin_c : jointTrajExpect G s aSeq β₀ Nc r maj =
            128 * jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 8 + (ψ i p) ^ 8) := by
          unfold jointTrajExpect
          dsimp only [maj]
          have hpt : (fun p : JointTrajCfg G Nc r ↦
              iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (128 * ((g i p) ^ 8 + (ψ i p) ^ 8))) =
              fun p ↦ 128 *
                (iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * ((g i p) ^ 8 + (ψ i p) ^ 8)) :=
            funext fun _ ↦ by ring
          rw [hpt, integral_const_mul, mul_div_assoc]
        rw [hlin_c, hlin_add (u := fun p ↦ (g i p) ^ 8) (v := fun p ↦ (ψ i p) ^ 8)
          ((hg_cont i).pow 8) ((hψ_cont i).pow 8)]
      calc jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 8)
          ≤ jointTrajExpect G s aSeq β₀ Nc r maj := hmono
        _ ≤ 128 * (M_8 ^ 8 + M_8 ^ 8) := by rw [hmaj_eq]; linarith [hg8 i, hψ8 i]
        _ = (16 * M_8 ^ 4) ^ 2 := by ring
    -- Split `d^4 ≤ ε_good^4 + d^4 * G_goodᶜ.indicator 1`:
    let ind_c : JointTrajCfg G Nc r → ℝ := G_goodᶜ.indicator fun _ ↦ 1
    have hind_meas : AEStronglyMeasurable ind_c (jointTrajHaar4D G Nc r) :=
      aestronglyMeasurable_const.indicator hG_meas.compl
    have hind_bdd : ∀ p, |ind_c p| ≤ 1 := fun p ↦ by
      by_cases hp : p ∈ G_goodᶜ <;> simp [ind_c, hp]
    obtain ⟨Cd4, hCd4⟩ := (isCompact_range (hd_cont.pow 4).abs).bddAbove
    have hCd4_nn : 0 ≤ max Cd4 0 := le_max_right Cd4 0
    have hpt_split : ∀ p : JointTrajCfg G Nc r,
        (d p) ^ 4 ≤ ε_good ^ 4 + (d p) ^ 4 * ind_c p := by
      intro p
      by_cases hp : p ∈ G_good
      · have hnot : p ∉ G_goodᶜ := not_not.mpr hp
        simp only [ind_c, Set.indicator_of_notMem hnot, mul_zero, add_zero]
        have habs : |d p| ≤ ε_good := hgood i p hp
        have habs4 : (d p) ^ 4 = |d p| ^ 4 := by
          calc (d p) ^ 4 = ((d p) ^ 2) ^ 2 := by ring
            _ = (|d p| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |d p| ^ 4 := by ring
        calc (d p) ^ 4 = |d p| ^ 4 := habs4
          _ ≤ ε_good ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
      · have hmem : p ∈ G_goodᶜ := hp
        simp only [ind_c, Set.indicator_of_mem hmem, mul_one]
        linarith [pow_nonneg hε_nn 4]
    have hmaj4_meas : AEStronglyMeasurable
        (fun p ↦ ε_good ^ 4 + (d p) ^ 4 * ind_c p) (jointTrajHaar4D G Nc r) :=
      aestronglyMeasurable_const.add ((hd_cont.pow 4).aestronglyMeasurable.mul hind_meas)
    have hmaj4_bdd : ∀ p, |ε_good ^ 4 + (d p) ^ 4 * ind_c p| ≤ ε_good ^ 4 + max Cd4 0 := by
      intro p
      have h1 : |(d p) ^ 4 * ind_c p| ≤ max Cd4 0 := by
        rw [abs_mul]
        have ha : |(d p) ^ 4| ≤ max Cd4 0 :=
          (hCd4 (Set.mem_range_self p)).trans (le_max_left Cd4 0)
        calc |(d p) ^ 4| * |ind_c p| ≤ max Cd4 0 * 1 :=
              mul_le_mul ha (hind_bdd p) (abs_nonneg _) hCd4_nn
          _ = max Cd4 0 := mul_one _
      have htri := abs_add_le (ε_good ^ 4) ((d p) ^ 4 * ind_c p)
      rw [abs_of_nonneg (by positivity : 0 ≤ ε_good ^ 4)] at htri
      linarith
    have hstep_split := jointTrajExpect_mono_bdd G hs aSeq β₀ Nc r
      (Ψ₁ := fun p ↦ (d p) ^ 4)
      (Ψ₂ := fun p ↦ ε_good ^ 4 + (d p) ^ 4 * ind_c p)
      (hd_cont.pow 4).aestronglyMeasurable hmaj4_meas
      (fun p ↦ hCd4 (Set.mem_range_self p)) hmaj4_bdd hpt_split
    -- Linearity on `ε_good^4 + d^4 * ind_c`:
    have hexp_split : jointTrajExpect G s aSeq β₀ Nc r
          (fun p ↦ ε_good ^ 4 + (d p) ^ 4 * ind_c p) =
        ε_good ^ 4 + jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 4 * ind_c p) := by
      have i1 := integrable_joint_of_bdd G hs aSeq β₀ Nc r
        (Ψ := fun _ ↦ ε_good ^ 4) aestronglyMeasurable_const
        (C := ε_good ^ 4) fun _ ↦ by rw [abs_of_nonneg (by positivity)]
      have i2 := integrable_joint_of_bdd G hs aSeq β₀ Nc r
        (Ψ := fun p ↦ (d p) ^ 4 * ind_c p)
        ((hd_cont.pow 4).aestronglyMeasurable.mul hind_meas) (C := max Cd4 0) fun p ↦ by
          rw [abs_mul]
          calc |(d p) ^ 4| * |ind_c p| ≤ max Cd4 0 * 1 :=
                mul_le_mul ((hCd4 (Set.mem_range_self p)).trans (le_max_left Cd4 0))
                  (hind_bdd p) (abs_nonneg _) hCd4_nn
            _ = max Cd4 0 := mul_one _
      unfold jointTrajExpect
      have hpt : (fun p : JointTrajCfg G Nc r ↦
          iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (ε_good ^ 4 + (d p) ^ 4 * ind_c p)) =
          fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * ε_good ^ 4 +
            iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * ((d p) ^ 4 * ind_c p) :=
        funext fun _ ↦ by ring
      rw [hpt, integral_add (f := fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * ε_good ^ 4)
        (g := fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * ((d p) ^ 4 * ind_c p)) i1 i2,
        add_div, integral_mul_const]
      have h1_eq : (∫ p : JointTrajCfg G Nc r,
            iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 ∂(jointTrajHaar4D G Nc r)) * ε_good ^ 4 /
            wilsonPartition4D G s β₀ (scaleBox4D r Nc) =
          jointTrajExpect G s aSeq β₀ Nc r (fun _ ↦ 1) * ε_good ^ 4 := by
        unfold jointTrajExpect
        simp only [mul_one]
        ring
      rw [h1_eq, hone, one_mul]
    -- Cauchy–Schwarz on `d^4 * ind_c`:
    have hcs_bad := jointTrajExpect_mul_sq_le G hs aSeq β₀ Nc r
      (f := fun p ↦ (d p) ^ 4) (h := ind_c)
      (hd_cont.pow 4).aestronglyMeasurable hind_meas
      (fun p ↦ hCd4 (Set.mem_range_self p)) hind_bdd
    have hsq_d : (fun p : JointTrajCfg G Nc r ↦ ((d p) ^ 4) ^ 2) = fun p ↦ (d p) ^ 8 :=
      funext fun _ ↦ by ring
    have hsq_ind : (fun p : JointTrajCfg G Nc r ↦ (ind_c p) ^ 2) = ind_c := by
      funext p; by_cases hp : p ∈ G_goodᶜ <;> simp [ind_c, hp]
    rw [hsq_d, hsq_ind] at hcs_bad
    have htail_sq : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 4 * ind_c p)) ^ 2 ≤
        (16 * M_8 ^ 4 * Real.sqrt p_bad) ^ 2 := by
      calc (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 4 * ind_c p)) ^ 2
          ≤ jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 8) *
              jointTrajExpect G s aSeq β₀ Nc r ind_c := hcs_bad
        _ ≤ (16 * M_8 ^ 4) ^ 2 * p_bad :=
            mul_le_mul hd8_le hp_le
              (jointTrajExpect_nonneg G hs aSeq β₀ Nc r fun p ↦ by
                by_cases hp : p ∈ G_goodᶜ <;> simp [ind_c, hp])
              (by positivity)
        _ = (16 * M_8 ^ 4 * Real.sqrt p_bad) ^ 2 := by
            rw [mul_pow (16 * M_8 ^ 4) (Real.sqrt p_bad), Real.sq_sqrt hp_nn]
    have htail_le : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (d p) ^ 4 * ind_c p) ≤
        16 * M_8 ^ 4 * Real.sqrt p_bad :=
      (abs_le_of_sq_le_sq' htail_sq (by positivity)).2
    linarith [hstep_split, hexp_split, htail_le]

/-! ## Part 4 (`UCPB4a`): Exact Multiscale Pyramid Boundary-Collar Duhamel FTC Identity -/

private def topPlaqTouchesPyrP (M r R : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (scaleBox4D r (cube4 M))) : Bool :=
  decide (torusInfDist M z (coarseProjSite r p.1) ≤ R ∨
    torusInfDist M z (coarseProjSite r (shiftSite4D p.1 p.2.1.1)) ≤ R ∨
    torusInfDist M z (coarseProjSite r (shiftSite4D p.1 p.2.1.2)) ≤ R)

private def topPlaqIntPyrP (M r R : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (scaleBox4D r (cube4 M))) : Bool :=
  decide (torusInfDist M z (coarseProjSite r p.1) ≤ R ∧
    torusInfDist M z (coarseProjSite r (shiftSite4D p.1 p.2.1.1)) ≤ R ∧
    torusInfDist M z (coarseProjSite r (shiftSite4D p.1 p.2.1.2)) ≤ R)

private def bondTouchesPyrP (M r R : ℕ) (z : Site4D (cube4 M))
    (j : Fin r) (ℓ : Link4D (scaleBox4D j.1 (cube4 M))) : Bool :=
  decide (torusInfDist M z (coarseProjSite j.1 ℓ.1) ≤ R ∨
    torusInfDist M z (coarseProjSite j.1 (shiftSite4D ℓ.1 ℓ.2)) ≤ R)

private def bondIntPyrP (M r R : ℕ) (z : Site4D (cube4 M))
    (j : Fin r) (ℓ : Link4D (scaleBox4D j.1 (cube4 M))) : Bool :=
  decide (torusInfDist M z (coarseProjSite j.1 ℓ.1) ≤ R ∧
    torusInfDist M z (coarseProjSite j.1 (shiftSite4D ℓ.1 ℓ.2)) ≤ R)

/-- Strictly interior pyramid Boltzmann factor (depends ONLY on `V` and `u_in`, completely
    independent of the exterior trajectory `ω` when `1 ≤ r`). -/
def pyrIntBoltzmann (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (u_in : Subtype (pyrLinkPred M r R z) → G) : ℝ :=
  let ω₁ : TrajLink4D (cube4 M) r → G := fun _ ↦ 1
  let ωp := patchPyrTraj M r R z u_in ω₁
  Real.exp (β₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ topPlaqIntPyrP M r R z p = true),
      s (plaquetteHolonomy4D (trajTopConfig V ωp) p)) *
    ∏ j : Fin r, ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ bondIntPyrP M r R z j ℓ = true),
      stapledLinkKer G s (aSeq j.1)
        (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ)

/-- Multiscale pyramid boundary-collar log-action coupling interior pyramid links `u_in` to
    collar links of `ω` across `R ≤ torusInfDist ≤ R + 2`. -/
def pyrCollarAction (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G)
    (u_in : Subtype (pyrLinkPred M r R z) → G) : ℝ :=
  let ωp := patchPyrTraj M r R z u_in ω
  β₀ * (∑ p ∈ Finset.univ.filter
      (fun p ↦ topPlaqTouchesPyrP M r R z p = true ∧ ¬ (topPlaqIntPyrP M r R z p = true)),
      s (plaquetteHolonomy4D (trajTopConfig V ωp) p)) +
    ∑ j : Fin r, ∑ ℓ ∈ Finset.univ.filter
      (fun ℓ ↦ bondTouchesPyrP M r R z j ℓ = true ∧ ¬ (bondIntPyrP M r R z j ℓ = true)),
      Real.log (stapledLinkKer G s (aSeq j.1)
        (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ))

private def extPyrBoltzmannP (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) : ℝ :=
  Real.exp (β₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (topPlaqTouchesPyrP M r R z p = true)),
      s (plaquetteHolonomy4D (trajTopConfig V ω) p)) *
    ∏ j : Fin r, ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ (bondTouchesPyrP M r R z j ℓ = true)),
      stapledLinkKer G s (aSeq j.1)
        (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ω j.1 j.isLt.le ℓ)

private lemma iterTrajBoltzmann_patchPyrTraj_collar_split
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (hr : 1 ≤ r) (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G)
    (u_in : Subtype (pyrLinkPred M r R z) → G) :
    0 < extPyrBoltzmannP G s aSeq β₀ M r R z V ω ∧
    iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) =
      pyrIntBoltzmann G s aSeq β₀ M r R z V u_in *
        Real.exp (pyrCollarAction G s aSeq β₀ M r R z V ω u_in) *
        extPyrBoltzmannP G s aSeq β₀ M r R z V ω := by
  have hext_pos : 0 < extPyrBoltzmannP G s aSeq β₀ M r R z V ω :=
    mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun ℓ _ ↦
      stapledLinkKer_pos G hs (aSeq j.1) _ ℓ _)
  refine ⟨hext_pos, ?_⟩
  rcases r with _ | r'
  · omega
  let ωp := patchPyrTraj M (r' + 1) R z u_in ω
  let ωp1 := patchPyrTraj M (r' + 1) R z u_in (fun _ ↦ 1)
  -- 1. Interior plaquettes agree between `ωp` and `ωp1`:
  have hint_plaq : ∀ p ∈ Finset.univ.filter (fun p ↦ topPlaqIntPyrP M (r' + 1) R z p = true),
      s (plaquetteHolonomy4D (trajTopConfig V ωp) p) =
        s (plaquetteHolonomy4D (trajTopConfig V ωp1) p) := by
    intro p hp
    have hin : topPlaqIntPyrP M (r' + 1) R z p = true := (Finset.mem_filter.mp hp).2
    unfold topPlaqIntPyrP at hin
    rw [decide_eq_true_eq] at hin
    rcases hin with ⟨h0, h1, h2⟩
    have hlink : ∀ e : Link4D (scaleBox4D (r' + 1) (cube4 M)),
        torusInfDist M z (coarseProjSite (r' + 1) e.1) ≤ R →
        trajTopConfig V ωp e = trajTopConfig V ωp1 e := by
      intro e he
      change patchPyrTraj M (r' + 1) R z u_in ω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ =
        patchPyrTraj M (r' + 1) R z u_in (fun _ ↦ 1) ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩
      have hp_in : pyrLinkPred M (r' + 1) R z ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ := he
      simp only [patchPyrTraj, hp_in, ↓reduceDIte]
    congr 1
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hlink (p.1, p.2.1.1) h0, hlink (shiftSite4D p.1 p.2.1.1, p.2.1.2) h1,
      hlink (shiftSite4D p.1 p.2.1.2, p.2.1.1) h2, hlink (p.1, p.2.1.2) h0]
  -- 2. Exterior plaquettes agree between `ωp` and `ω`:
  have hext_plaq : ∀ p ∈ Finset.univ.filter
        (fun p ↦ ¬ (topPlaqTouchesPyrP M (r' + 1) R z p = true)),
      s (plaquetteHolonomy4D (trajTopConfig V ωp) p) =
        s (plaquetteHolonomy4D (trajTopConfig V ω) p) := by
    intro p hp
    have hnot : ¬ (topPlaqTouchesPyrP M (r' + 1) R z p = true) := (Finset.mem_filter.mp hp).2
    unfold topPlaqTouchesPyrP at hnot
    rw [decide_eq_true_eq] at hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1, h2⟩
    have hout : ∀ e : Link4D (scaleBox4D (r' + 1) (cube4 M)),
        R < torusInfDist M z (coarseProjSite (r' + 1) e.1) →
        trajTopConfig V ωp e = trajTopConfig V ω e := by
      intro e he
      change patchPyrTraj M (r' + 1) R z u_in ω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ =
        ω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩
      have hnp : ¬ pyrLinkPred M (r' + 1) R z ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ := not_le.mpr he
      simp only [patchPyrTraj, hnp, ↓reduceDIte]
    congr 1
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hout (p.1, p.2.1.1) h0, hout (shiftSite4D p.1 p.2.1.1, p.2.1.2) h1,
      hout (shiftSite4D p.1 p.2.1.2, p.2.1.1) h2, hout (p.1, p.2.1.2) h0]
  -- 3. Interior bonds agree between `ωp` and `ωp1`:
  have hint_bond : ∀ (j : Fin (r' + 1))
        (ℓ : Link4D (scaleBox4D j.1 (cube4 M))),
      ℓ ∈ Finset.univ.filter (fun ℓ ↦ bondIntPyrP M (r' + 1) R z j ℓ = true) →
      stapledLinkKer G s (aSeq j.1)
          (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ) =
        stapledLinkKer G s (aSeq j.1)
          (trajLevelConfig V ωp1 (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp1 j.1 j.isLt.le ℓ) := by
    intro j ℓ hℓ
    have hin : bondIntPyrP M (r' + 1) R z j ℓ = true := (Finset.mem_filter.mp hℓ).2
    unfold bondIntPyrP at hin
    rw [decide_eq_true_eq] at hin
    rcases hin with ⟨hb0, hb1⟩
    have hv_eq : trajLevelConfig V ωp j.1 j.isLt.le ℓ =
        trajLevelConfig V ωp1 j.1 j.isLt.le ℓ := by
      rcases j with ⟨_ | j₀, hj⟩
      · rfl
      · change patchPyrTraj M (r' + 1) R z u_in ω ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ =
          patchPyrTraj M (r' + 1) R z u_in (fun _ ↦ 1) ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩
        have hp_in : pyrLinkPred M (r' + 1) R z ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ := hb0
        simp only [patchPyrTraj, hp_in, ↓reduceDIte]
    rw [hv_eq]
    refine stapledLinkKer_congr_coarse_pair G s (aSeq j.1) ℓ _ fun e he ↦ ?_
    change patchPyrTraj M (r' + 1) R z u_in ω ⟨j, e⟩ =
      patchPyrTraj M (r' + 1) R z u_in (fun _ ↦ 1) ⟨j, e⟩
    have hp_in : pyrLinkPred M (r' + 1) R z ⟨j, e⟩ := by
      unfold pyrLinkPred coarseProjSite
      rcases he with he0 | he1
      · rw [he0]; exact hb0
      · rw [he1]; exact hb1
    simp only [patchPyrTraj, hp_in, ↓reduceDIte]
  -- 4. Exterior bonds agree between `ωp` and `ω`:
  have hext_bond : ∀ (j : Fin (r' + 1))
        (ℓ : Link4D (scaleBox4D j.1 (cube4 M))),
      ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ (bondTouchesPyrP M (r' + 1) R z j ℓ = true)) →
      stapledLinkKer G s (aSeq j.1)
          (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ) =
        stapledLinkKer G s (aSeq j.1)
          (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ω j.1 j.isLt.le ℓ) := by
    intro j ℓ hℓ
    have hnot : ¬ (bondTouchesPyrP M (r' + 1) R z j ℓ = true) := (Finset.mem_filter.mp hℓ).2
    unfold bondTouchesPyrP at hnot
    rw [decide_eq_true_eq] at hnot
    push Not at hnot
    rcases hnot with ⟨hb0, hb1⟩
    have hv_eq : trajLevelConfig V ωp j.1 j.isLt.le ℓ =
        trajLevelConfig V ω j.1 j.isLt.le ℓ := by
      rcases j with ⟨_ | j₀, hj⟩
      · rfl
      · change patchPyrTraj M (r' + 1) R z u_in ω ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ =
          ω ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩
        have hnp : ¬ pyrLinkPred M (r' + 1) R z ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ := not_le.mpr hb0
        simp only [patchPyrTraj, hnp, ↓reduceDIte]
    rw [hv_eq]
    refine stapledLinkKer_congr_coarse_pair G s (aSeq j.1) ℓ _ fun e he ↦ ?_
    change patchPyrTraj M (r' + 1) R z u_in ω ⟨j, e⟩ = ω ⟨j, e⟩
    have hnp : ¬ pyrLinkPred M (r' + 1) R z ⟨j, e⟩ := by
      unfold pyrLinkPred coarseProjSite
      rcases he with he0 | he1
      · rw [he0]; exact not_le.mpr hb0
      · rw [he1]; exact not_le.mpr hb1
    simp only [patchPyrTraj, hnp, ↓reduceDIte]
  -- 5. Partition plaquettes and bonds into `(int, collar, ext)`:
  have hplaq_imp : ∀ p, topPlaqIntPyrP M (r' + 1) R z p = true →
      topPlaqTouchesPyrP M (r' + 1) R z p = true := by
    intro p h
    unfold topPlaqIntPyrP topPlaqTouchesPyrP at *
    rw [decide_eq_true_eq] at *
    exact Or.inl h.1
  have hbond_imp : ∀ j ℓ, bondIntPyrP M (r' + 1) R z j ℓ = true →
      bondTouchesPyrP M (r' + 1) R z j ℓ = true := by
    intro j ℓ h
    unfold bondIntPyrP bondTouchesPyrP at *
    rw [decide_eq_true_eq] at *
    exact Or.inl h.1
  have hw_split : wilsonBoltzmann4D s β₀ (trajTopConfig V ωp) =
      Real.exp (β₀ * ∑ p ∈ Finset.univ.filter
        (fun p ↦ topPlaqIntPyrP M (r' + 1) R z p = true),
          s (plaquetteHolonomy4D (trajTopConfig V ωp1) p)) *
      Real.exp (β₀ * ∑ p ∈ Finset.univ.filter
        (fun p ↦ topPlaqTouchesPyrP M (r' + 1) R z p = true ∧
          ¬ (topPlaqIntPyrP M (r' + 1) R z p = true)),
          s (plaquetteHolonomy4D (trajTopConfig V ωp) p)) *
      Real.exp (β₀ * ∑ p ∈ Finset.univ.filter
        (fun p ↦ ¬ (topPlaqTouchesPyrP M (r' + 1) R z p = true)),
          s (plaquetteHolonomy4D (trajTopConfig V ω) p)) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [← Finset.sum_congr rfl hint_plaq, ← Finset.sum_congr rfl hext_plaq,
      ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
    congr 2
    have hs1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p ↦ topPlaqTouchesPyrP M (r' + 1) R z p = true)
      (fun p ↦ s (plaquetteHolonomy4D (trajTopConfig V ωp) p))).symm
    have hs2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p ↦ topPlaqTouchesPyrP M (r' + 1) R z p = true))
      (fun p ↦ topPlaqIntPyrP M (r' + 1) R z p = true)
      (fun p ↦ s (plaquetteHolonomy4D (trajTopConfig V ωp) p))).symm
    have hf1 : (Finset.univ.filter (fun p ↦ topPlaqTouchesPyrP M (r' + 1) R z p = true)).filter
        (fun p ↦ topPlaqIntPyrP M (r' + 1) R z p = true) =
        Finset.univ.filter (fun p ↦ topPlaqIntPyrP M (r' + 1) R z p = true) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hplaq_imp p h, h⟩⟩
    have hf2 : (Finset.univ.filter (fun p ↦ topPlaqTouchesPyrP M (r' + 1) R z p = true)).filter
        (fun p ↦ ¬ (topPlaqIntPyrP M (r' + 1) R z p = true)) =
        Finset.univ.filter (fun p ↦ topPlaqTouchesPyrP M (r' + 1) R z p = true ∧
          ¬ (topPlaqIntPyrP M (r' + 1) R z p = true)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf1, hf2] at hs2
    rw [hs1, hs2, add_assoc]
  have hk_split : (∏ j : Fin (r' + 1),
        stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) (cube4 M)) (Nc := scaleBox4D j.1 (cube4 M))
          s (aSeq j.1) (trajLevelConfig V ωp (j.1 + 1) j.isLt)
          (trajLevelConfig V ωp j.1 j.isLt.le)) =
      (∏ j : Fin (r' + 1), ∏ ℓ ∈ Finset.univ.filter
        (fun ℓ ↦ bondIntPyrP M (r' + 1) R z j ℓ = true),
          stapledLinkKer G s (aSeq j.1)
            (trajLevelConfig V ωp1 (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp1 j.1 j.isLt.le ℓ)) *
      Real.exp (∑ j : Fin (r' + 1), ∑ ℓ ∈ Finset.univ.filter
        (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true ∧
          ¬ (bondIntPyrP M (r' + 1) R z j ℓ = true)),
          Real.log (stapledLinkKer G s (aSeq j.1)
            (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ))) *
      (∏ j : Fin (r' + 1), ∏ ℓ ∈ Finset.univ.filter
        (fun ℓ ↦ ¬ (bondTouchesPyrP M (r' + 1) R z j ℓ = true)),
          stapledLinkKer G s (aSeq j.1)
            (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ω j.1 j.isLt.le ℓ)) := by
    have hexp_prod : Real.exp (∑ j : Fin (r' + 1), ∑ ℓ ∈ Finset.univ.filter
        (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true ∧
          ¬ (bondIntPyrP M (r' + 1) R z j ℓ = true)),
          Real.log (stapledLinkKer G s (aSeq j.1)
            (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ))) =
        ∏ j : Fin (r' + 1), ∏ ℓ ∈ Finset.univ.filter
          (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true ∧
            ¬ (bondIntPyrP M (r' + 1) R z j ℓ = true)),
            stapledLinkKer G s (aSeq j.1)
              (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun ℓ _ ↦
        Real.exp_log (stapledLinkKer_pos G hs (aSeq j.1) _ ℓ _)
    rw [hexp_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_congr rfl (hint_bond j), ← Finset.prod_congr rfl (hext_bond j)]
    unfold stapledBlockKer
    have hp1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true)
      (fun ℓ ↦ stapledLinkKer G s (aSeq j.1)
        (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ))).symm
    have hp2 := (Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true))
      (fun ℓ ↦ bondIntPyrP M (r' + 1) R z j ℓ = true)
      (fun ℓ ↦ stapledLinkKer G s (aSeq j.1)
        (trajLevelConfig V ωp (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ωp j.1 j.isLt.le ℓ))).symm
    have hf1 : (Finset.univ.filter (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true)).filter
        (fun ℓ ↦ bondIntPyrP M (r' + 1) R z j ℓ = true) =
        Finset.univ.filter (fun ℓ ↦ bondIntPyrP M (r' + 1) R z j ℓ = true) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbond_imp j ℓ h, h⟩⟩
    have hf2 : (Finset.univ.filter (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true)).filter
        (fun ℓ ↦ ¬ (bondIntPyrP M (r' + 1) R z j ℓ = true)) =
        Finset.univ.filter (fun ℓ ↦ bondTouchesPyrP M (r' + 1) R z j ℓ = true ∧
          ¬ (bondIntPyrP M (r' + 1) R z j ℓ = true)) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf1, hf2] at hp2
    rw [hp1, hp2]
  unfold iterTrajBoltzmann pyrIntBoltzmann pyrCollarAction extPyrBoltzmannP
  dsimp only [ωp, ωp1] at hw_split hk_split ⊢
  rw [hw_split, hk_split, Real.exp_add]
  ring

/-- Interpolated pyramid Gibbs expectation at `t ∈ ℝ` between exterior boundary trajectories
    `ω₀` (`t = 0`) and `ω₁` (`t = 1`). -/
def pyrInterpExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω₀ ω₁ : TrajLink4D (cube4 M) r → G) (t : ℝ)
    (H : (Subtype (pyrLinkPred M r R z) → G) → ℝ) : ℝ :=
  let w_t := fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
    pyrIntBoltzmann G s aSeq β₀ M r R z V u_in *
      Real.exp ((1 - t) * pyrCollarAction G s aSeq β₀ M r R z V ω₀ u_in +
        t * pyrCollarAction G s aSeq β₀ M r R z V ω₁ u_in)
  (∫ u_in, w_t u_in * H u_in ∂(pyrLinkHaar G M r R z)) /
    (∫ u_in, w_t u_in ∂(pyrLinkHaar G M r R z))

/-- Duhamel collar covariance along the `[0, 1]` boundary interpolation between `ω₀` and `ω₁`. -/
def pyrDuhamelCollarCov (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (V : Link4D (cube4 M) → G) (ω₀ ω₁ : TrajLink4D (cube4 M) r → G) (t : ℝ) : ℝ :=
  let f_in := fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
    F (trajTopConfig V (patchPyrTraj M r R z u_in (fun _ ↦ 1)))
  let Δ_in := fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
    pyrCollarAction G s aSeq β₀ M r R z V ω₁ u_in -
      pyrCollarAction G s aSeq β₀ M r R z V ω₀ u_in
  pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ t (fun u_in ↦ f_in u_in * Δ_in u_in) -
    pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ t f_in *
      pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ t Δ_in

/-- **UCPB4a (`pyrCondExpect_sub_eq_intervalIntegral_collarCov`):**
    Exact non-abelian multiscale pyramid Duhamel FTC identity across arbitrary `1 ≤ r` dyadic
    steps: for any top-level observable `F` reading only links in `pyrLinkPred M r R z` and any two
    exterior trajectories `ω₀, ω₁`, all interior bulk links and bulk plaquettes across all `r`
    levels cancel identically, leaving
      `pyrCondExpect ... V ω₁ - pyrCondExpect ... V ω₀ =
        ∫ t in (0 : ℝ)..1, pyrDuhamelCollarCov G s aSeq β₀ M r R z F V ω₀ ω₁ t`! -/
private lemma continuous_stapledLinkKer_pair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous (fun p : (Link4D Nf → G) × G ↦ stapledLinkKer G s a p.1 ℓ p.2) := by
  have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous (fun U : Link4D Nf → G ↦ condStepHol U y ν b) := fun y ν b ↦ by
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hc_fwd : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U : Link4D Nf → G ↦ fwdTransPath U z η σ) := fun z η σ ↦ by
    unfold fwdTransPath
    exact (((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul (hc_step _ _ _)
  have hc_path : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ) := fun η σ ↦ by
    unfold stapledPathHolonomy longTwoStep
    exact ((hc_fwd _ η σ).mul ((continuous_apply _).mul (continuous_apply _))).mul
      (hc_fwd _ η σ).inv
  have hact : Continuous (fun p : (Link4D Nf → G) × G ↦ stapledLinkAct s a p.1 ℓ p.2) := by
    simp_rw [stapledLinkAct_def]
    refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ ?_)
    exact hs.comp (((hc_path η σ).comp continuous_fst).inv.mul continuous_snd)
  have hden : Continuous (fun p : (Link4D Nf → G) × G ↦ stapledLinkNorm G s a p.1 ℓ) :=
    (CovariantStapledBlockGauge4D.continuous_stapledLinkNorm G Nf Nc hs a ℓ).comp continuous_fst
  unfold stapledLinkKer
  exact (Real.continuous_exp.comp hact).div hden
    (fun p ↦ (stapledLinkNorm_pos G hs a p.1 ℓ).ne')

theorem pyrCondExpect_sub_eq_intervalIntegral_collarCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (hr : 1 ≤ r) (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F U₁ = F U₂)
    (V : Link4D (cube4 M) → G) (ω₀ ω₁ : TrajLink4D (cube4 M) r → G) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω₁ -
        pyrCondExpect G s aSeq β₀ M r R z F V ω₀ =
      ∫ t in (0 : ℝ)..1, pyrDuhamelCollarCov G s aSeq β₀ M r R z F V ω₀ ω₁ t := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  set μ_in := pyrLinkHaar G M r R z
  let w₀ := pyrIntBoltzmann G s aSeq β₀ M r R z V
  let a₀ := pyrCollarAction G s aSeq β₀ M r R z V ω₀
  let a₁ := pyrCollarAction G s aSeq β₀ M r R z V ω₁
  let Δ := fun u_in : Subtype (pyrLinkPred M r R z) → G ↦ a₁ u_in - a₀ u_in
  let f_in := fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
    F (trajTopConfig V (patchPyrTraj M r R z u_in (fun _ ↦ 1)))
  -- Continuity and positivity of `w₀`, `a₀`, `a₁`, `f_in`:
  have hpatch_const : ∀ ω : TrajLink4D (cube4 M) r → G,
      Continuous (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦ patchPyrTraj M r R z u_in ω) :=
    fun ω ↦ (continuous_patchPyrTraj_pair G M r R z).comp
      ((continuous_const : Continuous fun _ ↦ ω).prodMk continuous_id)
  have hw₀_pos : ∀ u_in, 0 < w₀ u_in := by
    intro u_in
    dsimp only [w₀, pyrIntBoltzmann]
    exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun ℓ _ ↦
      stapledLinkKer_pos G hs (aSeq j.1) _ ℓ _)
  have hw₀_cont : Continuous w₀ := by
    dsimp only [w₀]
    unfold pyrIntBoltzmann
    refine (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs.comp ?_))).mul
      (continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun ℓ _ ↦ ?_)
    · unfold plaquetteHolonomy4D
      have htop_c := (continuous_trajLevelConfig_fixedV G V r le_rfl).comp
        (hpatch_const (fun _ ↦ 1))
      exact (((((continuous_apply _).comp htop_c).mul
        ((continuous_apply _).comp htop_c)).mul
        ((continuous_apply _).comp htop_c).inv).mul
        ((continuous_apply _).comp htop_c).inv)
    · have hl1 := (continuous_trajLevelConfig_fixedV G V (j.1 + 1) j.isLt).comp
        (hpatch_const (fun _ ↦ 1))
      have hl0 := (continuous_trajLevelConfig_fixedV G V j.1 j.isLt.le).comp
        (hpatch_const (fun _ ↦ 1))
      exact (continuous_stapledLinkKer_pair G
        (scaleBox4D (j.1 + 1) (cube4 M)) (scaleBox4D j.1 (cube4 M)) hs (aSeq j.1) ℓ).comp
        (hl1.prodMk ((continuous_apply ℓ).comp hl0))
  have ha_cont : ∀ ω : TrajLink4D (cube4 M) r → G,
      Continuous (pyrCollarAction G s aSeq β₀ M r R z V ω) := by
    intro ω
    unfold pyrCollarAction
    refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ hs.comp ?_)).add
      (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun ℓ _ ↦ ?_)
    · unfold plaquetteHolonomy4D
      have htop_c := (continuous_trajLevelConfig_fixedV G V r le_rfl).comp (hpatch_const ω)
      exact (((((continuous_apply _).comp htop_c).mul
        ((continuous_apply _).comp htop_c)).mul
        ((continuous_apply _).comp htop_c).inv).mul
        ((continuous_apply _).comp htop_c).inv)
    · have hl1 := (continuous_trajLevelConfig_fixedV G V (j.1 + 1) j.isLt).comp (hpatch_const ω)
      have hl0 := (continuous_trajLevelConfig_fixedV G V j.1 j.isLt.le).comp (hpatch_const ω)
      have hker_c := (continuous_stapledLinkKer_pair G
        (scaleBox4D (j.1 + 1) (cube4 M)) (scaleBox4D j.1 (cube4 M)) hs (aSeq j.1) ℓ).comp
          (hl1.prodMk ((continuous_apply ℓ).comp hl0))
      exact hker_c.log fun u_in ↦ (stapledLinkKer_pos G hs (aSeq j.1) _ ℓ _).ne'
  have ha₀_cont : Continuous a₀ := ha_cont ω₀
  have ha₁_cont : Continuous a₁ := ha_cont ω₁
  have hΔ_cont : Continuous Δ := ha₁_cont.sub ha₀_cont
  have hf_cont : Continuous f_in :=
    (hF.comp (continuous_trajTopConfig G V)).comp (hpatch_const (fun _ ↦ 1))
  -- Endpoint matching `pyrInterpExpect ... 0 f_in = pyrCondExpect ... ω₀` and `1 ↦ ω₁`:
  have hend : ∀ (ω : TrajLink4D (cube4 M) r → G) (u_in : Subtype (pyrLinkPred M r R z) → G),
      F (trajTopConfig V (patchPyrTraj M r R z u_in ω)) = f_in u_in := by
    intro ω u_in
    rcases r with _ | r'
    · omega
    refine hF_loc _ _ fun e he ↦ ?_
    change patchPyrTraj M (r' + 1) R z u_in ω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ =
      patchPyrTraj M (r' + 1) R z u_in (fun _ ↦ 1) ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩
    have hp_in : pyrLinkPred M (r' + 1) R z ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ := he
    simp only [patchPyrTraj, hp_in, ↓reduceDIte]
  have hmatch0 : pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ 0 f_in =
      pyrCondExpect G s aSeq β₀ M r R z F V ω₀ := by
    have hext_pos := (iterTrajBoltzmann_patchPyrTraj_collar_split G hs aSeq β₀
      (R := R) hr z V ω₀ (fun _ ↦ 1)).1
    have hsp := fun u_in ↦ (iterTrajBoltzmann_patchPyrTraj_collar_split G hs aSeq β₀
      (R := R) hr z V ω₀ u_in).2
    unfold pyrCondExpect pyrCondPartition pyrInterpExpect
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    have hnum : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
          (patchPyrTraj M r R z u_in ω₀) *
          F (trajTopConfig V (patchPyrTraj M r R z u_in ω₀)) ∂μ_in) =
        extPyrBoltzmannP G s aSeq β₀ M r R z V ω₀ *
          ∫ u_in, (w₀ u_in * Real.exp (a₀ u_in)) * f_in u_in ∂μ_in := by
      have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
            (patchPyrTraj M r R z u_in ω₀) *
            F (trajTopConfig V (patchPyrTraj M r R z u_in ω₀)) =
          extPyrBoltzmannP G s aSeq β₀ M r R z V ω₀ *
            ((w₀ u_in * Real.exp (a₀ u_in)) * f_in u_in) := fun u_in ↦ by
        rw [hsp u_in, hend ω₀ u_in]; dsimp only [w₀, a₀]; ring
      simp_rw [hpt, integral_const_mul]
    have hden : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
          (patchPyrTraj M r R z u_in ω₀) ∂μ_in) =
        extPyrBoltzmannP G s aSeq β₀ M r R z V ω₀ *
          ∫ u_in, w₀ u_in * Real.exp (a₀ u_in) ∂μ_in := by
      have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
            (patchPyrTraj M r R z u_in ω₀) =
          extPyrBoltzmannP G s aSeq β₀ M r R z V ω₀ * (w₀ u_in * Real.exp (a₀ u_in)) :=
        fun u_in ↦ by rw [hsp u_in]; dsimp only [w₀, a₀]; ring
      simp_rw [hpt, integral_const_mul]
    dsimp only [μ_in, w₀, a₀] at hnum hden ⊢
    rw [hnum, hden, mul_div_mul_left _ _ hext_pos.ne']
  have hmatch1 : pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ 1 f_in =
      pyrCondExpect G s aSeq β₀ M r R z F V ω₁ := by
    have hext_pos := (iterTrajBoltzmann_patchPyrTraj_collar_split G hs aSeq β₀
      (R := R) hr z V ω₁ (fun _ ↦ 1)).1
    have hsp := fun u_in ↦ (iterTrajBoltzmann_patchPyrTraj_collar_split G hs aSeq β₀
      (R := R) hr z V ω₁ u_in).2
    unfold pyrCondExpect pyrCondPartition pyrInterpExpect
    simp only [sub_self, zero_mul, one_mul, zero_add]
    have hnum : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
          (patchPyrTraj M r R z u_in ω₁) *
          F (trajTopConfig V (patchPyrTraj M r R z u_in ω₁)) ∂μ_in) =
        extPyrBoltzmannP G s aSeq β₀ M r R z V ω₁ *
          ∫ u_in, (w₀ u_in * Real.exp (a₁ u_in)) * f_in u_in ∂μ_in := by
      have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
            (patchPyrTraj M r R z u_in ω₁) *
            F (trajTopConfig V (patchPyrTraj M r R z u_in ω₁)) =
          extPyrBoltzmannP G s aSeq β₀ M r R z V ω₁ *
            ((w₀ u_in * Real.exp (a₁ u_in)) * f_in u_in) := fun u_in ↦ by
        rw [hsp u_in, hend ω₁ u_in]; dsimp only [w₀, a₁]; ring
      simp_rw [hpt, integral_const_mul]
    have hden : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
          (patchPyrTraj M r R z u_in ω₁) ∂μ_in) =
        extPyrBoltzmannP G s aSeq β₀ M r R z V ω₁ *
          ∫ u_in, w₀ u_in * Real.exp (a₁ u_in) ∂μ_in := by
      have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
            (patchPyrTraj M r R z u_in ω₁) =
          extPyrBoltzmannP G s aSeq β₀ M r R z V ω₁ * (w₀ u_in * Real.exp (a₁ u_in)) :=
        fun u_in ↦ by rw [hsp u_in]; dsimp only [w₀, a₁]; ring
      simp_rw [hpt, integral_const_mul]
    dsimp only [μ_in, w₀, a₁] at hnum hden ⊢
    rw [hnum, hden, mul_div_mul_left _ _ hext_pos.ne']
  -- Parametric differentiation of `t ↦ ∫ u_in, w_t u_in * H u_in ∂μ_in`:
  let w_t := fun (t : ℝ) (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
    w₀ u_in * Real.exp ((1 - t) * a₀ u_in + t * a₁ u_in)
  have hwt_deriv : ∀ {H : (Subtype (pyrLinkPred M r R z) → G) → ℝ}, Continuous H →
      ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ ↦ ∫ u_in, w_t t u_in * H u_in ∂μ_in)
        (∫ u_in, w_t t₀ u_in * (H u_in * Δ u_in) ∂μ_in) t₀ := by
    intro H hH t₀
    obtain ⟨Cw, hCw⟩ := (isCompact_range hw₀_cont.abs).bddAbove
    obtain ⟨Ca₀, hCa₀⟩ := (isCompact_range ha₀_cont.abs).bddAbove
    obtain ⟨CΔ, hCΔ⟩ := (isCompact_range hΔ_cont.abs).bddAbove
    obtain ⟨CH, hCH⟩ := (isCompact_range hH.abs).bddAbove
    let B_dom : ℝ := max Cw 0 * Real.exp (max Ca₀ 0 + (|t₀| + 1) * max CΔ 0) *
      (max CH 0 * max CΔ 0)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t u_in ↦ w_t t u_in * H u_in)
      (F' := fun t u_in ↦ w_t t u_in * (H u_in * Δ u_in))
      (Metric.ball_mem_nhds t₀ one_pos)
      ?_ ?_ ?_ ?_ (integrable_const (μ := μ_in) B_dom) ?_).2
    · exact Eventually.of_forall fun t ↦
        ((hw₀_cont.mul (Real.continuous_exp.comp
          ((continuous_const.mul ha₀_cont).add (continuous_const.mul ha₁_cont)))).mul
          hH).aestronglyMeasurable
    · exact ((hw₀_cont.mul (Real.continuous_exp.comp
        ((continuous_const.mul ha₀_cont).add (continuous_const.mul ha₁_cont)))).mul
        hH).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((hw₀_cont.mul (Real.continuous_exp.comp
        ((continuous_const.mul ha₀_cont).add (continuous_const.mul ha₁_cont)))).mul
        (hH.mul hΔ_cont)).aestronglyMeasurable
    · refine Eventually.of_forall fun u_in t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
      have hlin_t : (1 - t) * a₀ u_in + t * a₁ u_in = a₀ u_in + t * Δ u_in := by
        dsimp only [Δ]; ring
      have hexp_le : Real.exp ((1 - t) * a₀ u_in + t * a₁ u_in) ≤
          Real.exp (max Ca₀ 0 + (|t₀| + 1) * max CΔ 0) := by
        rw [hlin_t]
        refine Real.exp_le_exp.mpr ?_
        have b1 : a₀ u_in ≤ max Ca₀ 0 :=
          (le_abs_self _).trans ((hCa₀ (Set.mem_range_self u_in)).trans (le_max_left _ 0))
        have b2 : |Δ u_in| ≤ max CΔ 0 :=
          (hCΔ (Set.mem_range_self u_in)).trans (le_max_left _ 0)
        have b3 : t * Δ u_in ≤ |t| * |Δ u_in| := (le_abs_self _).trans_eq (abs_mul t _)
        have b4 : |t| * |Δ u_in| ≤ (|t₀| + 1) * max CΔ 0 :=
          mul_le_mul ht_abs b2 (abs_nonneg _) (by positivity)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hw₀_pos u_in),
        abs_of_pos (Real.exp_pos _)]
      have bw : w₀ u_in ≤ max Cw 0 :=
        (le_abs_self _).trans ((hCw (Set.mem_range_self u_in)).trans (le_max_left _ 0))
      have bh : |H u_in| ≤ max CH 0 :=
        (hCH (Set.mem_range_self u_in)).trans (le_max_left _ 0)
      have bd : |Δ u_in| ≤ max CΔ 0 :=
        (hCΔ (Set.mem_range_self u_in)).trans (le_max_left _ 0)
      dsimp only [B_dom]
      exact mul_le_mul (mul_le_mul bw hexp_le (Real.exp_pos _).le (le_max_right _ 0))
        (mul_le_mul bh bd (abs_nonneg _) (le_max_right _ 0))
        (by positivity) (by positivity)
    · refine Eventually.of_forall fun u_in t _ ↦ ?_
      have hlin_fn : (fun s_t : ℝ ↦ w_t s_t u_in * H u_in) =
          fun s_t ↦ (w₀ u_in * H u_in) * Real.exp (a₀ u_in + s_t * Δ u_in) := by
        funext s_t; dsimp only [w_t, Δ]
        rw [show (1 - s_t) * a₀ u_in + s_t * a₁ u_in = a₀ u_in + s_t * (a₁ u_in - a₀ u_in) by ring]
        ring
      rw [hlin_fn]
      have hd_in : HasDerivAt (fun s_t : ℝ ↦ a₀ u_in + s_t * Δ u_in) (Δ u_in) t := by
        simpa using (hasDerivAt_id t).mul_const (Δ u_in) |>.const_add (a₀ u_in)
      have hexp_d := (Real.hasDerivAt_exp _).comp t hd_in |>.const_mul (w₀ u_in * H u_in)
      refine hexp_d.congr_deriv ?_
      dsimp only [w_t, Δ]
      have hlin_t : a₀ u_in + t * (a₁ u_in - a₀ u_in) = (1 - t) * a₀ u_in + t * a₁ u_in := by ring
      rw [hlin_t]; ring
  have hden_pos : ∀ t : ℝ, 0 < ∫ u_in, w_t t u_in ∂μ_in := by
    intro t
    have hcont_t : Continuous (w_t t) :=
      hw₀_cont.mul (Real.continuous_exp.comp
        ((continuous_const.mul ha₀_cont).add (continuous_const.mul ha₁_cont)))
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_t.continuousOn
    have hu₀_pos : 0 < w_t t u₀ := mul_pos (hw₀_pos u₀) (Real.exp_pos _)
    have hmono : (∫ _ : Subtype (pyrLinkPred M r R z) → G, w_t t u₀ ∂μ_in) ≤
        ∫ u_in, w_t t u_in ∂μ_in :=
      integral_mono (integrable_const _)
        (hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le hu₀_pos hmono
  have hderiv_all : ∀ t : ℝ,
      HasDerivAt (fun s_t ↦ pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ s_t f_in)
        (pyrDuhamelCollarCov G s aSeq β₀ M r R z F V ω₀ ω₁ t) t := by
    intro t
    have hnum_d := hwt_deriv hf_cont t
    have hden_d := hwt_deriv (H := fun _ ↦ 1) continuous_const t
    have hden_simp : (fun s_t ↦ ∫ u_in, w_t s_t u_in * (1 : ℝ) ∂μ_in) =
        fun s_t ↦ ∫ u_in, w_t s_t u_in ∂μ_in := by funext s_t; simp only [mul_one]
    have hden_d' : HasDerivAt (fun s_t ↦ ∫ u_in, w_t s_t u_in ∂μ_in)
        (∫ u_in, w_t t u_in * Δ u_in ∂μ_in) t := by
      rw [hden_simp] at hden_d
      simpa only [one_mul] using hden_d
    have hq := hnum_d.div hden_d' (hden_pos t).ne'
    refine hq.congr_deriv ?_
    unfold pyrDuhamelCollarCov pyrInterpExpect
    dsimp only [w_t, w₀, a₀, a₁, Δ, f_in, μ_in] at hden_pos ⊢
    have hZ_ne := (hden_pos t).ne'
    field_simp [hZ_ne]
  have hcov_cont : Continuous (pyrDuhamelCollarCov G s aSeq β₀ M r R z F V ω₀ ω₁) := by
    have hc_int : ∀ {H : (Subtype (pyrLinkPred M r R z) → G) → ℝ}, Continuous H →
        Continuous (fun t : ℝ ↦ pyrInterpExpect G s aSeq β₀ M r R z V ω₀ ω₁ t H) := by
      intro H hH
      have hjoint_w : Continuous
          (fun q : ℝ × (Subtype (pyrLinkPred M r R z) → G) ↦ w_t q.1 q.2) :=
        (hw₀_cont.comp continuous_snd).mul (Real.continuous_exp.comp
          ((((continuous_const.sub continuous_fst).mul (ha₀_cont.comp continuous_snd))).add
            (continuous_fst.mul (ha₁_cont.comp continuous_snd))))
      have hn := continuous_parametric_integral_of_continuous (μ := μ_in)
        (f := fun (t : ℝ) u_in ↦ w_t t u_in * H u_in)
        (hjoint_w.mul (hH.comp continuous_snd)) isCompact_univ
      have hd := continuous_parametric_integral_of_continuous (μ := μ_in)
        (f := fun (t : ℝ) u_in ↦ w_t t u_in) hjoint_w isCompact_univ
      simp only [Measure.restrict_univ] at hn hd
      exact hn.div hd fun t ↦ (hden_pos t).ne'
    unfold pyrDuhamelCollarCov
    exact (hc_int (hf_cont.mul hΔ_cont)).sub ((hc_int hf_cont).mul (hc_int hΔ_cont))
  rw [← hmatch1, ← hmatch0]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv_all t) (hcov_cont.intervalIntegrable 0 1)).symm

/-! ## Part 5 (`UCPB4b`): Event-Split `L^4` / `L^8` Intrinsic `hUrsell4_lb` Weld (`(2B)`) -/

/-- **UCPB4b (`faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box`):**
    Upgrades `UCFC3a` from global `L^∞` over `(V, ω)` (which fails on antipodal coarse vortices)
    to the **sharp, `16^m`-free `L^4` / `L^8` measurable small-field event weld**:
    given single-pyramid `L^8` moment bound `M_8 m` (`k = 8` of `UCPC3`), measurable small-field
    event `G_good m x` with bad-event probability `≤ p_bad m`, small-field pyramid localization
    `|pyrCondExpect ... p.1 p.2 - ζ * Φ m x i p.1| ≤ ε_good m` on `G_good m x`, and coarse-octave
    `s₁` box cumulant approximation `hcoarse_s1`, proves `Layer2ScalarUVContract` `(2B)` directly on
    `(L_sc, F_sc)` along `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁`! -/
theorem faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ R : ℕ} (hs₁_pos : 1 ≤ s₁) (hR : 1 ≤ R)
    (hscale : 80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ε_jac aSeq : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) → G_sc) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_8 ε_good p_bad : ℕ → ℝ)
    (G_good : ∀ m : ℕ, SpacetimeN 4 →
      Set (JointTrajCfg G_sc (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)))
    (hdesc_L8 : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let ε_tot := (ε_good m ^ 4 + 16 * M_8 m ^ 4 * Real.sqrt (p_bad m)) ^ ((1 / 4 : ℝ))
      0 ≤ M_8 m ∧ 0 ≤ ε_good m ∧ 0 ≤ p_bad m ∧
      g_floor ≤ |g_eff m| ∧
      16 * M_8 m ^ 3 * ε_tot ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        let g_pyr : Fin 4 → JointTrajCfg G_sc Nc r → ℝ :=
          fun i p ↦ pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m M_c r R
            (coarseProjSite r (σ_x i))
            (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
              (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) p.1 p.2
        MeasurableSet (G_good m x) ∧
        jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            ((G_good m x)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad m ∧
        (∀ i : Fin 4,
          jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            (fun p ↦ (g_pyr i p) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ i : Fin 4,
          jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            (fun p ↦ (ζ * Φ m x i p.1) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ (i : Fin 4) (p : JointTrajCfg G_sc Nc r), p ∈ G_good m x →
          |g_pyr i p - ζ * Φ m x i p.1| ≤ ε_good m) ∧
        |iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r (Φ m x) -
            ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    ∃ δ4_F : ℝ, 0 < δ4_F ∧
      ∀ᶠ m : ℕ in atTop,
        δ4_F ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  set r_K := killingCouplingRatio F_sc L_sc
  set β_c := β_sc₁ / r_K
  set δβ_c : ℕ → ℝ := fun m ↦ δβ_sc₁ m / r_K
  have hid0 := killingCouplingRatio_pos_and_schedule_eq F_sc L_sc (fun _ ↦ 1) β_c δβ_c 0
  have hr_pos : 0 < r_K := hid0.1
  have hr_ne : r_K ≠ 0 := hr_pos.ne'
  have hsl_eq : faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G_sc L_sc := hid0.2.1
  have hβc : 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_c := by
    dsimp only [β_c]; rw [le_div_iff₀ hr_pos]; linarith [hβ_sc₁, hsl_eq]
  have hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ_c m := fun m ↦ by
    dsimp only [δβ_c]; rw [le_div_iff₀ hr_pos]; linarith [hδ_sc₁_lo m, hsl_eq]
  have hsched_eq : ∀ k : ℕ,
      r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c k =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ k := fun k ↦ by
    have hk := (killingCouplingRatio_pos_and_schedule_eq F_sc L_sc (fun _ ↦ 1) β_c δβ_c k).2.2.2
    have hrβ : r_K * β_c = β_sc₁ := mul_div_cancel₀ β_sc₁ hr_ne
    have hrδ : r_K * δβ_c k = δβ_sc₁ k := mul_div_cancel₀ (δβ_sc₁ k) hr_ne
    rwa [hrβ, hrδ] at hk
  have hs₁_c : 1024 * (C_Z / r_K ^ 2) ≤ (oneLoopBetaSlope4D G_sc L_sc) ^ 2 * (s₁ : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hr_pos 2)]
    calc 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ) := hs₁_large
      _ = (oneLoopBetaSlope4D G_sc L_sc) ^ 2 * (s₁ : ℝ) * r_K ^ 2 := by rw [hsl_eq]; ring
  have hε_c : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ (C_Z / r_K ^ 2) / (twoLoopBetaSchedule G_sc L_sc β_c δβ_c (s₁ + j)) ^ 2 := by
    intro m j hj
    calc |ε_jac m j|
        ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2 := hε_jac m j hj
      _ = (C_Z / r_K ^ 2) / (twoLoopBetaSchedule G_sc L_sc β_c δβ_c (s₁ + j)) ^ 2 := by
          rw [← hsched_eq (s₁ + j), mul_pow, div_div]
  have hs_sc : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  let U_coarse : ℕ → SpacetimeN 4 → ℝ := fun m x ↦
    have : NeZero (uvCoarseSide M₁ K s₁ m) :=
      ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
    iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m)
      (r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c m)
      (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (Φ m x)
  have htrans : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let r₀ := uvOctaveScale ℓ_conf s₀ / 20
        let ζ := ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)
        let β_sc := r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
          ζ ^ 4 * U_coarse m x| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G_sc L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
        |U_coarse m x - ymFreeUrsell4 (lieDimOf G_sc L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G_sc L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
    filter_upwards [Filter.eventually_ge_atTop s₁, hdesc_L8] with m hsm hm
    have : NeZero (uvCoarseSide M₁ K s₁ m) :=
      ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
    have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    obtain ⟨hM8_nn, hεg_nn, hp_nn, hgm, herr_le, hxm⟩ := hm
    refine ⟨hgm, fun x hx ↦ ?_⟩
    obtain ⟨hG_meas, hp_le, hg8_le, hψ8_le, hgood_x, hcoarse_x⟩ := hxm x hx
    have hsep_x := (uvPlanarSquare_coarseProjSite_sep (M₁ := M₁) hℓ K s₀ s₁ R hscale hsm hx).2
    set M_c := uvCoarseSide M₁ K s₁ m
    set Nc := cube4 M_c
    set r := m - s₁
    set β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    set ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
    set σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
      fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
    set g_pyr : Fin 4 → JointTrajCfg G_sc Nc r → ℝ :=
      fun i p ↦ pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m M_c r R
        (coarseProjSite r (σ_x i))
        (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
          (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) p.1 p.2
    set ψ_c : Fin 4 → JointTrajCfg G_sc Nc r → ℝ := fun i p ↦ ζ * Φ m x i p.1
    have hg_cont : ∀ i : Fin 4, Continuous (g_pyr i) := fun i ↦
      continuous_joint_pyrCondExpect G_sc hs_sc (aSeq m) β_m M_c r R (coarseProjSite r (σ_x i))
        (continuous_const.mul ((continuous_plaqCubeCellField hs_sc (σ_x i)).sub continuous_const))
    have hψ_cont : ∀ i : Fin 4, Continuous (ψ_c i) := fun i ↦
      continuous_const.mul ((hΦ_cont m x i).comp continuous_fst)
    -- 1. Exact single-pyramid cumulant identity:
    have hconn_pyr := (connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect G_sc hs_sc (aSeq m)
      β_m Z_m hR (fun y ↦ continuous_plaqCubeCellField hs_sc y)
      (fun y U₁ U₂ hU ↦ plaqCubeCellField_local F_sc.wilsonPlaq y U₁ U₂ hU) σ_x hsep_x).1
    -- 2. Coarse cumulant identity:
    have hcoarse_joint : jointTrajCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r ψ_c =
        ζ ^ 4 * iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r (Φ m x) := by
      have hc := (jointTrajExpect_fubini_laws G_sc hs_sc (aSeq m) β_m Nc r).2.2.2.2
        (fun i V ↦ ζ * Φ m x i V) (fun i ↦ continuous_const.mul (hΦ_cont m x i))
      rw [hc, iterCoarseCumulant4_smul]
    -- 3. `L^4` / `L^8` small-field transfer:
    have hL48 := jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le G_sc hs_sc (aSeq m) β_m Nc r
      hg_cont hψ_cont
    have hsp8 := hL48.2 (G_good m x) hG_meas hM8_nn hεg_nn hp_nn hg8_le hψ8_le hgood_x hp_le
    let E_sum : ℝ := ε_good m ^ 4 + 16 * M_8 m ^ 4 * Real.sqrt (p_bad m)
    have hE_nn : 0 ≤ E_sum := by dsimp only [E_sum]; positivity
    let ε_tot : ℝ := E_sum ^ ((1 / 4 : ℝ))
    have hε_tot_nn : 0 ≤ ε_tot := Real.rpow_nonneg hE_nn _
    have hε_tot4 : ε_tot ^ 4 = E_sum := by
      dsimp only [ε_tot]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hE_nn]
      norm_num
    have hdiff_le := hL48.1 hM8_nn hε_tot_nn hsp8.1 hsp8.2.1 fun i ↦ by
      rw [hε_tot4]; exact hsp8.2.2 i
    -- 4. Box transport `scaleBox4D r Nc = cube4 (twoLoopTorusSide M₁ K m)`:
    have hbox_eq : scaleBox4D r Nc = cube4 (twoLoopTorusSide M₁ K m) :=
      (uvOctave_dyadic_box_and_scale_split L_sc hℓ K s₀ s₁ m hsm).2.1
    have hbox_congr : ∀ {N₁ N₂ : Fin 4 → ℕ} [i₁ : ∀ μ, NeZero (N₁ μ)] [i₂ : ∀ μ, NeZero (N₂ μ)],
        N₁ = N₂ →
        connSiteCumulant4 G_sc F_sc.wilsonPlaq β_m N₁ (plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ idxSite N₁ (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) =
          connSiteCumulant4 G_sc F_sc.wilsonPlaq β_m N₂ (plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ idxSite N₂ (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) := by
      intro N₁ N₂ i₁ i₂ hN
      subst hN
      have hi : i₁ = i₂ := Subsingleton.elim _ _
      subst hi
      rfl
    have hconn_box := hbox_congr hbox_eq.symm
    dsimp only [U_coarse]
    rw [hsched_eq m]
    refine ⟨?_, hcoarse_x⟩
    rw [hconn_box, hconn_pyr, ← hcoarse_joint]
    exact hdiff_le.trans herr_le
  have hasymp := faithful_planar_square_uv_box_cumulant_asymptotic (M₀ := M₁)
    F_sc L_sc hℓ hβc hδ_lo K s₀ hs₁_pos (div_nonneg hC_Z (sq_nonneg r_K)) hs₁_c
    ε_jac hε_c hg_floor g_eff U_coarse htrans
  have hsched_fun : (fun j ↦ r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c j) =
      faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ := funext hsched_eq
  rw [hsched_fun] at hasymp
  exact ⟨_, hasymp.1, hasymp.2.2⟩


/-! ## Part 6 (`UCPB2a`): `N_g`-Color, Multi-Channel (`J`) Gaussian Quadratic `16`-Cycle
Connected 4-Point Cumulant Identity -/

/-- Inter-site channel covariance matrix `M_{rs}(α, β) = ℓ_{r,α} · Q⁻¹ ℓ_{s,β}` on `J × J`. -/
def interChanCovMat {I J : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (ℓ : Fin 4 → J → I → ℝ) (r s : Fin 4) : Matrix J J ℝ :=
  fun α β ↦ dotProduct (ℓ r α) (Q⁻¹.mulVec (ℓ s β))

/-- Block-diagonal `N_g`-color matrix on `Fin N_g × I`. -/
def blockDiagColorMat {I : Type*} (N_g : ℕ) (Q : Matrix I I ℝ) :
    Matrix (Fin N_g × I) (Fin N_g × I) ℝ :=
  fun p q ↦ if p.1 = q.1 then Q p.2 q.2 else 0

/-- `N_g`-color, `|J|`-channel centered quadratic observable
    `∑_{a : Fin N_g} ∑_{α : J} ((ℓ_{r,α} · v_a)² - ℓ_{r,α} · Q⁻¹ ℓ_{r,α})`
    on `(Fin N_g × I) → ℝ`. -/
def gaussColorMultiChanQuad {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (Q : Matrix I I ℝ) (N_g : ℕ) (ℓ_r : J → I → ℝ) (v : (Fin N_g × I) → ℝ) : ℝ :=
  ∑ a : Fin N_g, ∑ α : J, gaussCentredSq Q (ℓ_r α) (fun i ↦ v (a, i))

/-- Full-space Gaussian expectation `(∫ v, F v * exp(-(1/2) vᵀ Q v)) / multidimGaussZ Q`. -/
def gaussFullExpect {I : Type*} [Fintype I] (Q : Matrix I I ℝ) (F : (I → ℝ) → ℝ) : ℝ :=
  (∫ v : I → ℝ, F v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q

/-- Full-space 4-point connected Gaussian cumulant of `Φ : Fin 4 → (I → ℝ) → ℝ`. -/
def gaussFullCumulant4 {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (Φ : Fin 4 → (I → ℝ) → ℝ) : ℝ :=
  gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, Φ r v) -
    gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 1 v) * gaussFullExpect Q (fun v ↦ Φ 2 v * Φ 3 v) -
    gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 2 v) * gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 3 v) -
    gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 3 v) * gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 2 v)

private lemma quadFormMat_blockDiagColorMat {I : Type*} [Fintype I]
    (N_g : ℕ) (Q : Matrix I I ℝ) (v : (Fin N_g × I) → ℝ) :
    quadFormMat (blockDiagColorMat N_g Q) v =
      ∑ a : Fin N_g, quadFormMat Q (fun i ↦ v (a, i)) := by
  unfold quadFormMat blockDiagColorMat
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : I,
      (∑ b : Fin N_g, v (a, i) * (if a = b then Q i j else 0) * v (b, j)) =
        v (a, i) * Q i j * v (a, j) := by
    intro j
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have hne : a ≠ b := hba.symm
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ hinner j

private lemma blockDiagColorMat_isHermitian {I : Type*}
    (N_g : ℕ) {Q : Matrix I I ℝ} (hQ : Q.IsHermitian) :
    (blockDiagColorMat N_g Q).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagColorMat]
  by_cases hab : b = a
  · subst hab
    simp only [↓reduceIte]
    have h := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  · have hba : a ≠ b := fun h ↦ hab h.symm
    simp [hab, hba]

private lemma blockDiagColorMat_coercive {I : Type*} [Fintype I]
    (N_g : ℕ) {Q : Matrix I I ℝ} {c_min : ℝ}
    (hcoerc : ∀ u : I → ℝ, c_min * (∑ i : I, (u i) ^ 2) ≤ quadFormMat Q u)
    (v : (Fin N_g × I) → ℝ) :
    c_min * (∑ p : Fin N_g × I, (v p) ^ 2) ≤ quadFormMat (blockDiagColorMat N_g Q) v := by
  rw [quadFormMat_blockDiagColorMat, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ hcoerc (fun i ↦ v (a, i))

private lemma blockDiagColorMat_mul {J : Type*} [Fintype J]
    (N_g : ℕ) (A B : Matrix J J ℝ) :
    blockDiagColorMat N_g A * blockDiagColorMat N_g B = blockDiagColorMat N_g (A * B) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagColorMat]
  by_cases hab : a = b
  · subst hab
    have h1 : ∀ c : Fin N_g,
        (∑ k : J, (if a = c then A i k else 0) * (if c = a then B k j else 0)) =
          if c = a then (A * B) i j else 0 := by
      intro c
      by_cases hca : c = a
      · subst hca; simp [Matrix.mul_apply]
      · simp [hca]
    simp_rw [h1]
    simp [Matrix.mul_apply]
  · have h0 : ∀ c : Fin N_g,
        (∑ k : J, (if a = c then A i k else 0) * (if c = b then B k j else 0)) = 0 := by
      intro c
      by_cases hac : a = c
      · subst hac; simp [hab]
      · simp [hac]
    simp_rw [h0]
    simp [hab]

private lemma blockDiagColorMat_trace {J : Type*} [Fintype J]
    (N_g : ℕ) (A : Matrix J J ℝ) :
    (blockDiagColorMat N_g A).trace = (N_g : ℝ) * A.trace := by
  simp only [Matrix.trace, Matrix.diag, blockDiagColorMat, Fintype.sum_prod_type, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma blockDiagColorMat_inv_eq {I : Type*} [Fintype I] [DecidableEq I]
    (N_g : ℕ) (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ u : I → ℝ, c_min * (∑ i : I, (u i) ^ 2) ≤ quadFormMat Q u) :
    (blockDiagColorMat N_g Q)⁻¹ = blockDiagColorMat N_g Q⁻¹ := by
  obtain ⟨hdet_pos, -, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hunit_Q : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hQ_mul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hunit_Q
  have hblk_mul : blockDiagColorMat N_g Q * blockDiagColorMat N_g Q⁻¹ = 1 := by
    rw [blockDiagColorMat_mul, hQ_mul]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [blockDiagColorMat, Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  obtain ⟨hdet_blk, -, -⟩ := gaussian_multidim_integral_eq_det (blockDiagColorMat N_g Q)
    (blockDiagColorMat_isHermitian N_g hQ) hc (blockDiagColorMat_coercive N_g hcoerc)
  have hunit_blk : IsUnit (blockDiagColorMat N_g Q).det := isUnit_iff_ne_zero.mpr hdet_blk.ne'
  calc (blockDiagColorMat N_g Q)⁻¹
      = (blockDiagColorMat N_g Q)⁻¹ *
          (blockDiagColorMat N_g Q * blockDiagColorMat N_g Q⁻¹) := by
            rw [hblk_mul, Matrix.mul_one]
    _ = ((blockDiagColorMat N_g Q)⁻¹ * blockDiagColorMat N_g Q) *
          blockDiagColorMat N_g Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = blockDiagColorMat N_g Q⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hunit_blk, Matrix.one_mul]

private lemma Q_inv_transpose_local {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ u : I → ℝ, c_min * (∑ i : I, (u i) ^ 2) ≤ quadFormMat Q u) :
    (Q⁻¹)ᵀ = Q⁻¹ := by
  have hQt : Qᵀ = Q := by
    ext i j
    have h := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  obtain ⟨hdet_pos, -, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hmul : (Q⁻¹)ᵀ * Q = 1 := by
    calc (Q⁻¹)ᵀ * Q = (Q⁻¹)ᵀ * Qᵀ := by rw [hQt]
      _ = (Q * Q⁻¹)ᵀ := (Matrix.transpose_mul Q Q⁻¹).symm
      _ = (1 : Matrix I I ℝ)ᵀ := by rw [Matrix.mul_nonsing_inv Q hunit]
      _ = 1 := Matrix.transpose_one
  calc (Q⁻¹)ᵀ = (Q⁻¹)ᵀ * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hunit, Matrix.mul_one]
    _ = ((Q⁻¹)ᵀ * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Q⁻¹ := by rw [hmul, Matrix.one_mul]

private lemma interChanCovMat_symm {I J : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ u : I → ℝ, c_min * (∑ i : I, (u i) ^ 2) ≤ quadFormMat Q u)
    (ℓ : Fin 4 → J → I → ℝ) (r s : Fin 4) (α β : J) :
    interChanCovMat Q ℓ r s α β = interChanCovMat Q ℓ s r β α := by
  unfold interChanCovMat
  have hQt := Q_inv_transpose_local Q hQ hc hcoerc
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, dotProduct_comm]

private lemma integrable_centred_sq_prod_local {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    {m : ℕ} (hm : 0 < m) (L : Fin m → I → ℝ) :
    Integrable (fun v : I → ℝ ↦
      (∏ r : Fin m, gaussCentredSq Q (L r) v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have hQ_half : ((1 / 2 : ℝ) • Q).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
    have h := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  have hsm_all : ∀ v : I → ℝ, quadFormMat ((1 / 2 : ℝ) • Q) v = (1 / 2 : ℝ) * quadFormMat Q v := by
    intro v
    unfold quadFormMat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
  have hcoerc_half : ∀ v : I → ℝ,
      (c_min / 2) * (∑ i : I, (v i) ^ 2) ≤ quadFormMat ((1 / 2 : ℝ) • Q) v := fun v ↦ by
    rw [hsm_all v]; linarith [hcoerc v]
  obtain ⟨-, hint_half, -⟩ :=
    gaussian_multidim_integral_eq_det ((1 / 2 : ℝ) • Q) hQ_half (half_pos hc) hcoerc_half
  have hint_dom : Integrable
      (fun v : I → ℝ ↦ Real.exp (-(1 / 4 : ℝ) * quadFormMat Q v)) volume := by
    refine hint_half.congr (Eventually.of_forall fun v ↦ ?_)
    change Real.exp (-(1 / 2 : ℝ) * quadFormMat ((1 / 2 : ℝ) • Q) v) = _
    rw [hsm_all v]; congr 1; ring
  let W_max : ℝ := ∑ r : Fin m, ∑ i : I, (L r i) ^ 2
  let c_max : ℝ := ∑ r : Fin m, |dotProduct (L r) (Q⁻¹.mulVec (L r))|
  let K : ℝ := (4 * (m : ℝ)) * (W_max / c_min) + c_max + 1
  have hW_nn : 0 ≤ W_max := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ c_max := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hcont : Continuous (fun v : I → ℝ ↦
      (∏ r : Fin m, gaussCentredSq Q (L r) v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
    refine (continuous_finsetProd Finset.univ fun r _ ↦ ?_).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          ((continuous_apply i).mul continuous_const).mul (continuous_apply j))))
    unfold gaussCentredSq
    exact ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).pow 2).sub
      continuous_const
  refine (hint_dom.const_mul (K ^ m)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  set q := quadFormMat Q v
  have hq_nn : 0 ≤ q :=
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoerc v)
  have hsingle : ∀ r : Fin m, |gaussCentredSq Q (L r) v| ≤ K * (1 + q / (4 * (m : ℝ))) := by
    intro r
    unfold gaussCentredSq
    have hWr : (∑ i : I, (L r i) ^ 2) ≤ W_max :=
      Finset.single_le_sum (f := fun s : Fin m ↦ ∑ i : I, (L s i) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    have hcr : |dotProduct (L r) (Q⁻¹.mulVec (L r))| ≤ c_max :=
      Finset.single_le_sum (f := fun s : Fin m ↦ |dotProduct (L s) (Q⁻¹.mulVec (L s))|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have hcs : (dotProduct (L r) v) ^ 2 ≤ (∑ i : I, (L r i) ^ 2) * ∑ i : I, (v i) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (L r) v
    have hv_le : ∑ i : I, (v i) ^ 2 ≤ q / c_min :=
      (le_div_iff₀ hc).mpr (by linarith [hcoerc v])
    have hsq_le : (dotProduct (L r) v) ^ 2 ≤ (W_max / c_min) * q := by
      have h1 := hcs.trans ((mul_le_mul_of_nonneg_right hWr
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hv_le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      have hrew : W_max * (q / c_min) = (W_max / c_min) * q := by ring
      rwa [hrew] at h1
    have hsub : |(dotProduct (L r) v) ^ 2 - dotProduct (L r) (Q⁻¹.mulVec (L r))| ≤
        (dotProduct (L r) v) ^ 2 + |dotProduct (L r) (Q⁻¹.mulVec (L r))| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)])
    have hK_c : c_max ≤ K := by
      dsimp only [K]
      have : 0 ≤ (4 * (m : ℝ)) * (W_max / c_min) := by positivity
      linarith
    have hK_W : W_max / c_min ≤ K / (4 * (m : ℝ)) := by
      rw [le_div_iff₀ h4m]
      dsimp only [K]
      linarith
    have hq_term : (W_max / c_min) * q ≤ (K / (4 * (m : ℝ))) * q :=
      mul_le_mul_of_nonneg_right hK_W hq_nn
    have hK_exp : K + (K / (4 * (m : ℝ))) * q = K * (1 + q / (4 * (m : ℝ))) := by ring
    linarith
  have hprod_le : |∏ r : Fin m, gaussCentredSq Q (L r) v| ≤
      K ^ m * (1 + q / (4 * (m : ℝ))) ^ m := by
    rw [Finset.abs_prod]
    calc (∏ r : Fin m, |gaussCentredSq Q (L r) v|)
        ≤ ∏ _r : Fin m, (K * (1 + q / (4 * (m : ℝ)))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hsingle r
      _ = (K * (1 + q / (4 * (m : ℝ)))) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = K ^ m * (1 + q / (4 * (m : ℝ))) ^ m := mul_pow _ _ m
  have hexp_le : (1 + q / (4 * (m : ℝ))) ^ m ≤ Real.exp (q / 4) := by
    have h1 : 1 + q / (4 * (m : ℝ)) ≤ Real.exp (q / (4 * (m : ℝ))) := by
      linarith [Real.add_one_le_exp (q / (4 * (m : ℝ)))]
    calc (1 + q / (4 * (m : ℝ))) ^ m
        ≤ (Real.exp (q / (4 * (m : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (q / (4 * (m : ℝ)))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (q / 4) := by
          congr 1
          field_simp [hmR.ne']
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |∏ r : Fin m, gaussCentredSq Q (L r) v| * Real.exp (-(1 / 2 : ℝ) * q)
      ≤ (K ^ m * Real.exp (q / 4)) * Real.exp (-(1 / 2 : ℝ) * q) :=
        mul_le_mul_of_nonneg_right
          (hprod_le.trans (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hK_pos.le m)))
          (Real.exp_pos _).le
    _ = K ^ m * (Real.exp (q / 4) * Real.exp (-(1 / 2 : ℝ) * q)) := by ring
    _ = K ^ m * Real.exp (-(1 / 4 : ℝ) * q) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma trace_mul4_eq_sum_quad {J : Type*} [Fintype J]
    (A B C D : Matrix J J ℝ) :
    (A * B * C * D).trace =
      ∑ p : (J × J) × (J × J),
        A p.1.1 p.1.2 * B p.1.2 p.2.1 * C p.2.1 p.2.2 * D p.2.2 p.1.1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
  have h1 : (∑ α₃ : J, ∑ α₂ : J, ∑ α₁ : J,
        A α₀ α₁ * B α₁ α₂ * C α₂ α₃ * D α₃ α₀) =
      ∑ α₃ : J, ∑ α₁ : J, ∑ α₂ : J,
        A α₀ α₁ * B α₁ α₂ * C α₂ α₃ * D α₃ α₀ :=
    Finset.sum_congr rfl fun α₃ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_comm

private def swapMidEquiv (J : Type*) : ((J × J) × (J × J)) ≃ ((J × J) × (J × J)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def swapOuterEquiv (J : Type*) : ((J × J) × (J × J)) ≃ ((J × J) × (J × J)) where
  toFun p := ((p.1.1, p.2.2), (p.1.2, p.2.1))
  invFun p := ((p.1.1, p.2.1), (p.2.2, p.1.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private lemma sum_mul_sum_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, f a) * (∑ b : β, g b) = ∑ p : α × β, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum Finset.univ g (f a)

/-- Single-color, multi-channel (`J`) centered quadratic Gaussian connected 4-point cumulant
    (`16` times the sum of the three `J × J` 4-cycle traces). -/
theorem multidim_gauss_multiChan_quad_four_conn_eq {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → J → I → ℝ) :
    let M := interChanCovMat Q ℓ
    let Φ := fun (r : Fin 4) (v : I → ℝ) ↦ ∑ α : J, gaussCentredSq Q (ℓ r α) v
    gaussFullCumulant4 Q Φ =
      16 * ((M 0 1 * M 1 2 * M 2 3 * M 3 0).trace +
            (M 0 1 * M 1 3 * M 3 2 * M 2 0).trace +
            (M 0 2 * M 2 1 * M 1 3 * M 3 0).trace) := by
  intro M Φ
  set W₀ : (I → ℝ) → ℝ := fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  set Z := multidimGaussZ Q
  let L4 : ((J × J) × (J × J)) → Fin 4 → I → ℝ :=
    fun p ↦ ![ℓ 0 p.1.1, ℓ 1 p.1.2, ℓ 2 p.2.1, ℓ 3 p.2.2]
  let e4 : ((J × J) × (J × J)) → ℝ := fun p ↦
    (∫ v : I → ℝ, (∏ r : Fin 4, gaussCentredSq Q (L4 p r) v) * W₀ v) / Z
  let e2 : Fin 4 → J → Fin 4 → J → ℝ := fun r α s β ↦
    (∫ v : I → ℝ, gaussCentredSq Q (ℓ r α) v * gaussCentredSq Q (ℓ s β) v * W₀ v) / Z
  have hE4_eq : gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, Φ r v) =
      ∑ p : (J × J) × (J × J), e4 p := by
    unfold gaussFullExpect
    have hpt : (fun v : I → ℝ ↦ (∏ r : Fin 4, Φ r v) * W₀ v) =
        fun v ↦ ∑ p : (J × J) × (J × J),
          (∏ r : Fin 4, gaussCentredSq Q (L4 p r) v) * W₀ v := by
      funext v
      rw [Fin.prod_univ_four, show Φ 0 v * Φ 1 v * Φ 2 v * Φ 3 v =
        (Φ 0 v * Φ 1 v) * (Φ 2 v * Φ 3 v) by ring]
      dsimp only [Φ]
      rw [sum_mul_sum_prod (fun α ↦ gaussCentredSq Q (ℓ 0 α) v)
            (fun β ↦ gaussCentredSq Q (ℓ 1 β) v),
          sum_mul_sum_prod (fun α ↦ gaussCentredSq Q (ℓ 2 α) v)
            (fun β ↦ gaussCentredSq Q (ℓ 3 β) v),
          sum_mul_sum_prod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.prod_univ_four]
      dsimp only [L4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    change (∫ v : I → ℝ, (∏ r : Fin 4, Φ r v) * W₀ v) / Z = _
    rw [hpt, integral_finsetSum Finset.univ (fun p _ ↦
      integrable_centred_sq_prod_local Q hQ hc hcoerc (by decide : 0 < 4) (L4 p)),
      Finset.sum_div]
  have hE2_eq : ∀ r s : Fin 4,
      gaussFullExpect Q (fun v ↦ Φ r v * Φ s v) = ∑ q : J × J, e2 r q.1 s q.2 := by
    intro r s
    unfold gaussFullExpect
    have hpt : (fun v : I → ℝ ↦ (Φ r v * Φ s v) * W₀ v) =
        fun v ↦ ∑ q : J × J,
          (gaussCentredSq Q (ℓ r q.1) v * gaussCentredSq Q (ℓ s q.2) v) * W₀ v := by
      funext v
      dsimp only [Φ]
      rw [sum_mul_sum_prod, Finset.sum_mul]
    change (∫ v : I → ℝ, (Φ r v * Φ s v) * W₀ v) / Z = _
    rw [hpt, integral_finsetSum Finset.univ (fun q _ ↦ by
      refine (integrable_centred_sq_prod_local Q hQ hc hcoerc (by decide : 0 < 2)
        ![ℓ r q.1, ℓ s q.2]).congr (Eventually.of_forall fun v ↦ ?_)
      dsimp only; rw [Fin.prod_univ_two]; rfl), Finset.sum_div]
  have hprod_sum : ∀ (f g : J × J → ℝ),
      (∑ q₁ : J × J, f q₁) * (∑ q₂ : J × J, g q₂) =
        ∑ p : (J × J) × (J × J), f p.1 * g p.2 := sum_mul_sum_prod
  have hp01_23 : gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 1 v) *
        gaussFullExpect Q (fun v ↦ Φ 2 v * Φ 3 v) =
      ∑ p : (J × J) × (J × J), e2 0 p.1.1 1 p.1.2 * e2 2 p.2.1 3 p.2.2 := by
    rw [hE2_eq 0 1, hE2_eq 2 3, hprod_sum]
  have hp02_13 : gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 2 v) *
        gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 3 v) =
      ∑ p : (J × J) × (J × J), e2 0 p.1.1 2 p.2.1 * e2 1 p.1.2 3 p.2.2 := by
    rw [hE2_eq 0 2, hE2_eq 1 3, hprod_sum]
    exact (Equiv.sum_comp (swapMidEquiv J)
      (fun q : (J × J) × (J × J) ↦ e2 0 q.1.1 2 q.1.2 * e2 1 q.2.1 3 q.2.2)).symm
  have hp03_12 : gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 3 v) *
        gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 2 v) =
      ∑ p : (J × J) × (J × J), e2 0 p.1.1 3 p.2.2 * e2 1 p.1.2 2 p.2.1 := by
    rw [hE2_eq 0 3, hE2_eq 1 2, hprod_sum]
    exact (Equiv.sum_comp (swapOuterEquiv J)
      (fun q : (J × J) × (J × J) ↦ e2 0 q.1.1 3 q.1.2 * e2 1 q.2.1 2 q.2.2)).symm
  have hsingle_conn : ∀ p : (J × J) × (J × J),
      e4 p - e2 0 p.1.1 1 p.1.2 * e2 2 p.2.1 3 p.2.2 -
          e2 0 p.1.1 2 p.2.1 * e2 1 p.1.2 3 p.2.2 -
          e2 0 p.1.1 3 p.2.2 * e2 1 p.1.2 2 p.2.1 =
        16 * (M 0 1 p.1.1 p.1.2 * M 1 2 p.1.2 p.2.1 * M 2 3 p.2.1 p.2.2 * M 3 0 p.2.2 p.1.1 +
              M 0 1 p.1.1 p.1.2 * M 1 3 p.1.2 p.2.2 * M 3 2 p.2.2 p.2.1 * M 2 0 p.2.1 p.1.1 +
              M 0 2 p.1.1 p.2.1 * M 2 1 p.2.1 p.1.2 * M 1 3 p.1.2 p.2.2 * M 3 0 p.2.2 p.1.1) := by
    intro p
    have hu := multidim_gauss_quad_four_conn_eq Q hQ hc hcoerc (L4 p)
    dsimp only [e4, e2, L4, Z, W₀] at hu ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu
    rw [hu]
    have hs03 := interChanCovMat_symm Q hQ hc hcoerc ℓ 0 3 p.1.1 p.2.2
    have hs23 := interChanCovMat_symm Q hQ hc hcoerc ℓ 2 3 p.2.1 p.2.2
    have hs02 := interChanCovMat_symm Q hQ hc hcoerc ℓ 0 2 p.1.1 p.2.1
    have hs12 := interChanCovMat_symm Q hQ hc hcoerc ℓ 1 2 p.1.2 p.2.1
    change 16 * (M 0 1 p.1.1 p.1.2 * M 1 2 p.1.2 p.2.1 * M 2 3 p.2.1 p.2.2 * M 0 3 p.1.1 p.2.2 +
          M 0 1 p.1.1 p.1.2 * M 1 3 p.1.2 p.2.2 * M 2 3 p.2.1 p.2.2 * M 0 2 p.1.1 p.2.1 +
          M 0 2 p.1.1 p.2.1 * M 1 2 p.1.2 p.2.1 * M 1 3 p.1.2 p.2.2 * M 0 3 p.1.1 p.2.2) = _
    dsimp only [M]
    rw [hs03, hs23, hs02, hs12]
  have htr1 := trace_mul4_eq_sum_quad (M 0 1) (M 1 2) (M 2 3) (M 3 0)
  have htr2 : (M 0 1 * M 1 3 * M 3 2 * M 2 0).trace =
      ∑ p : (J × J) × (J × J),
        M 0 1 p.1.1 p.1.2 * M 1 3 p.1.2 p.2.2 * M 3 2 p.2.2 p.2.1 * M 2 0 p.2.1 p.1.1 := by
    rw [trace_mul4_eq_sum_quad (M 0 1) (M 1 3) (M 3 2) (M 2 0)]
    exact (Equiv.sum_comp
      { toFun := fun p : (J × J) × (J × J) ↦ ((p.1.1, p.1.2), (p.2.2, p.2.1))
        invFun := fun p : (J × J) × (J × J) ↦ ((p.1.1, p.1.2), (p.2.2, p.2.1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      (fun q : (J × J) × (J × J) ↦
        M 0 1 q.1.1 q.1.2 * M 1 3 q.1.2 q.2.1 * M 3 2 q.2.1 q.2.2 * M 2 0 q.2.2 q.1.1)).symm
  have htr3 : (M 0 2 * M 2 1 * M 1 3 * M 3 0).trace =
      ∑ p : (J × J) × (J × J),
        M 0 2 p.1.1 p.2.1 * M 2 1 p.2.1 p.1.2 * M 1 3 p.1.2 p.2.2 * M 3 0 p.2.2 p.1.1 := by
    rw [trace_mul4_eq_sum_quad (M 0 2) (M 2 1) (M 1 3) (M 3 0)]
    exact (Equiv.sum_comp (swapMidEquiv J)
      (fun q : (J × J) × (J × J) ↦
        M 0 2 q.1.1 q.1.2 * M 2 1 q.1.2 q.2.1 * M 1 3 q.2.1 q.2.2 * M 3 0 q.2.2 q.1.1)).symm
  unfold gaussFullCumulant4
  rw [hE4_eq, hp01_23, hp02_13, hp03_12, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp_rw [hsingle_conn]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← htr1, ← htr2, ← htr3]

/-- **UCPB2a (`multidim_gauss_color_multiChan_quad_four_conn_eq`):**
    Exact `N_g`-color, `|J|`-channel Gaussian quadratic connected 4-point cumulant identity on
    `(Fin N_g × I) → ℝ`: all single-site self-contractions and all `(2, 2)` disconnected pairings
    cancel identically, leaving `16 * N_g` times the sum of the three `J × J` 4-cycle traces of
    `interChanCovMat Q ℓ`. -/
theorem multidim_gauss_color_multiChan_quad_four_conn_eq {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (N_g : ℕ) (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → J → I → ℝ) :
    let Q_blk := blockDiagColorMat N_g Q
    let M := interChanCovMat Q ℓ
    let Φ := fun (r : Fin 4) (v : (Fin N_g × I) → ℝ) ↦ gaussColorMultiChanQuad Q N_g (ℓ r) v
    gaussFullCumulant4 Q_blk Φ =
      16 * (N_g : ℝ) *
        ((M 0 1 * M 1 2 * M 2 3 * M 3 0).trace +
          (M 0 1 * M 1 3 * M 3 2 * M 2 0).trace +
          (M 0 2 * M 2 1 * M 1 3 * M 3 0).trace) := by
  intro Q_blk M Φ
  let ℓ_blk : Fin 4 → (Fin N_g × J) → (Fin N_g × I) → ℝ :=
    fun r p q ↦ if p.1 = q.1 then ℓ r p.2 q.2 else 0
  have hQ_blk_inv : Q_blk⁻¹ = blockDiagColorMat N_g Q⁻¹ :=
    blockDiagColorMat_inv_eq N_g Q hQ hc hcoerc
  have hdp_blk : ∀ (r : Fin 4) (a : Fin N_g) (α : J) (v : (Fin N_g × I) → ℝ),
      dotProduct (ℓ_blk r (a, α)) v = dotProduct (ℓ r α) (fun i ↦ v (a, i)) := by
    intro r a α v
    unfold dotProduct
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [ℓ_blk]
    · intro b _ hba
      have hne : a ≠ b := hba.symm
      exact Finset.sum_eq_zero fun i _ ↦ by simp [ℓ_blk, hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hcov_blk : ∀ (r s : Fin 4),
      interChanCovMat Q_blk ℓ_blk r s = blockDiagColorMat N_g (M r s) := by
    intro r s
    ext ⟨a, α⟩ ⟨b, β⟩
    unfold interChanCovMat
    rw [hdp_blk r a α]
    have hmv : ∀ i : I,
        Q_blk⁻¹.mulVec (ℓ_blk s (b, β)) (a, i) =
          if a = b then Q⁻¹.mulVec (ℓ s β) i else 0 := by
      intro i
      rw [hQ_blk_inv]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagColorMat, ℓ_blk]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca
          have hne : a ≠ c := hca.symm
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hac : a = c
        · subst hac
          have hbc : b ≠ a := fun h ↦ hab h.symm
          simp [hbc]
        · simp [hac]
    have hfn : (fun i : I ↦ Q_blk⁻¹.mulVec (ℓ_blk s (b, β)) (a, i)) =
        fun i ↦ if a = b then Q⁻¹.mulVec (ℓ s β) i else 0 := funext hmv
    rw [hfn]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, blockDiagColorMat]
      rfl
    · simp only [hab, ↓reduceIte, blockDiagColorMat]
      unfold dotProduct
      simp
  have hΦ_eq : Φ = fun (r : Fin 4) (v : (Fin N_g × I) → ℝ) ↦
      ∑ p : Fin N_g × J, gaussCentredSq Q_blk (ℓ_blk r p) v := by
    funext r v
    dsimp only [Φ]
    unfold gaussColorMultiChanQuad
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    unfold gaussCentredSq
    rw [hdp_blk r a α v]
    have hdiag := congrFun (congrFun (hcov_blk r r) (a, α)) (a, α)
    unfold interChanCovMat blockDiagColorMat at hdiag
    simp only [↓reduceIte] at hdiag
    rw [hdiag]
    rfl
  have hblk := multidim_gauss_multiChan_quad_four_conn_eq Q_blk
    (blockDiagColorMat_isHermitian N_g hQ) hc (blockDiagColorMat_coercive N_g hcoerc) ℓ_blk
  dsimp only at hblk
  rw [hΦ_eq, hblk]
  simp only [hcov_blk, blockDiagColorMat_mul, blockDiagColorMat_trace]
  ring

/-! ## Part 7 (`UCPB2b`): First-Principles 1-Loop / 2-Loop `cAFCubeUrsell4Const` Derivation &
Exact `(1 / 16) * ymFreeUrsell4` Reconciliation -/

/-- `6 × 6` oriented-plane matrix of `freeGluonCurvCov z` indexed by
    `planePair4D : Fin 6 → Fin 4 × Fin 4`. -/
def freeGluonCurvMat (z : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦ freeGluonCurvCov z (planePair4D a).1 (planePair4D a).2
    (planePair4D b).1 (planePair4D b).2

/-- Connected 4-point Wick cumulant of `O_sum(x) = ∑_{a=1}^{N_g} ∑_{μ < ν} :(F^{a,std}_{μν})²:`
    evaluated directly from the `16 * N_g` 4-cycle trace formula of `UCPB2a`. -/
def freeOrderedCurvSqFourPoint (N_g : ℕ) (x : Fin 4 → Spacetime4) : ℝ :=
  16 * (N_g : ℝ) *
    ((freeGluonCurvMat (x 0 - x 1) * freeGluonCurvMat (x 1 - x 2) *
        freeGluonCurvMat (x 2 - x 3) * freeGluonCurvMat (x 3 - x 0)).trace +
     (freeGluonCurvMat (x 0 - x 1) * freeGluonCurvMat (x 1 - x 3) *
        freeGluonCurvMat (x 3 - x 2) * freeGluonCurvMat (x 2 - x 0)).trace +
     (freeGluonCurvMat (x 0 - x 2) * freeGluonCurvMat (x 2 - x 1) *
        freeGluonCurvMat (x 1 - x 3) * freeGluonCurvMat (x 3 - x 0)).trace)

/-- Parameter-free `π⁸`-free continuum planar-square 4-point asymptotic-freedom constant
    `1728 * N_g / (14641 * d⁴ * c_R⁸) = (3 / (4 * N_g)) * (cAFCube d c_R N_g)²` (`81 / 239878144`
    for `SU(2)` fundamental `d = 2, c_R = 4, N_g = 3`). -/
def cAFCubeUrsell4Const (d : ℕ) (c_R : ℝ) (N_g : ℕ) : ℝ :=
  1728 * (N_g : ℝ) / (14641 * (d : ℝ) ^ 4 * c_R ^ 8)

/-- 1-loop continuum rescaled-cube-field planar-square 4-point cumulant model at side length `r`. -/
def cubeFieldFreeUrsell4_1Loop (d : ℕ) (c_R : ℝ) (N_g : ℕ) (Λ r : ℝ) : ℝ :=
  (1 / (12 * (d : ℝ) * c_R * faithfulRunningBeta1Loop c_R Λ r)) ^ 4 *
    freeOrderedCurvSqFourPoint N_g (squareConfig4D r)

/-- 2-loop Caswell–Jones (`51 / 121`) continuum rescaled-cube-field planar-square 4-point cumulant
    model at side length `r`. -/
def cubeFieldFreeUrsell4_2Loop (d : ℕ) (c_R : ℝ) (N_g : ℕ) (Λ r : ℝ) : ℝ :=
  (1 / (12 * (d : ℝ) * c_R * faithfulRunningBeta2Loop c_R Λ r)) ^ 4 *
    freeOrderedCurvSqFourPoint N_g (squareConfig4D r)

private lemma normSq_sub_comm_local (u w : Spacetime4) :
    TraceAmplitude.normSq (w - u) = TraceAmplitude.normSq (u - w) := by
  unfold TraceAmplitude.normSq
  exact Finset.sum_congr rfl fun μ _ ↦ by simp only [Pi.sub_apply]; ring

/-- **UCPB2b.1 (`freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen`):**
    1. At every non-zero separation `z`,
       `freeGluonCurvMat z = (1 / (π² |z|⁴)) • extSqMat (inversion z)`;
    2. Across every 4-tuple `x : Fin 4 → Spacetime4` with non-zero pairwise separations,
       `freeOrderedCurvSqFourPoint N_g x = (1 / 16) * ymFreeUrsell4 N_g x`;
    3. On `squareConfig4D r` (`0 < r`), `freeOrderedCurvSqFourPoint N_g (squareConfig4D r) =
       108 * N_g / (π⁸ r¹⁶)`, while on `tetraConfig4D r` (`0 < r`) it vanishes (`= 0`). -/
theorem freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen
    (N_g : ℕ) :
    (∀ z : Spacetime4, TraceAmplitude.normSq z ≠ 0 →
      freeGluonCurvMat z =
        (1 / (Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)) •
          extSqMat (TraceAmplitude.inversion z)) ∧
    (∀ x : Fin 4 → Spacetime4,
      (∀ i j : Fin 4, i ≠ j → TraceAmplitude.normSq (x i - x j) ≠ 0) →
      freeOrderedCurvSqFourPoint N_g x = (1 / 16 : ℝ) * ymFreeUrsell4 N_g x) ∧
    (∀ r : ℝ, 0 < r →
      freeOrderedCurvSqFourPoint N_g (squareConfig4D r) =
        108 * (N_g : ℝ) / (Real.pi ^ 8 * r ^ 16) ∧
      freeOrderedCurvSqFourPoint N_g (tetraConfig4D r) = 0) := by
  have hmat : ∀ z : Spacetime4, TraceAmplitude.normSq z ≠ 0 →
      freeGluonCurvMat z =
        (1 / (Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)) •
          extSqMat (TraceAmplitude.inversion z) := by
    intro z hz
    have hcov := (greenLaplace4D_derivs_harmonic_and_gluonCurvCov hz).2.2.2
    ext a b
    simp only [freeGluonCurvMat, extSqMat, Matrix.smul_apply, smul_eq_mul]
    exact hcov (planePair4D a).1 (planePair4D a).2 (planePair4D b).1 (planePair4D b).2
  have hcycle : ∀ z₁ z₂ z₃ z₄ : Spacetime4,
      TraceAmplitude.normSq z₁ ≠ 0 → TraceAmplitude.normSq z₂ ≠ 0 →
      TraceAmplitude.normSq z₃ ≠ 0 → TraceAmplitude.normSq z₄ ≠ 0 →
      (freeGluonCurvMat z₁ * freeGluonCurvMat z₂ *
          freeGluonCurvMat z₃ * freeGluonCurvMat z₄).trace =
        (1 / Real.pi ^ 8) *
          (ymCycleTrace z₁ z₂ z₃ z₄ /
            ((TraceAmplitude.normSq z₁) ^ 2 * (TraceAmplitude.normSq z₂) ^ 2 *
             (TraceAmplitude.normSq z₃) ^ 2 * (TraceAmplitude.normSq z₄) ^ 2)) := by
    intro z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄
    rw [hmat z₁ h₁, hmat z₂ h₂, hmat z₃ h₃, hmat z₄ h₄]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    change _ * ymCycleTrace z₁ z₂ z₃ z₄ = _
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, h₁, h₂, h₃, h₄]
  have hgen : ∀ x : Fin 4 → Spacetime4,
      (∀ i j : Fin 4, i ≠ j → TraceAmplitude.normSq (x i - x j) ≠ 0) →
      freeOrderedCurvSqFourPoint N_g x = (1 / 16 : ℝ) * ymFreeUrsell4 N_g x := by
    intro x hsep
    unfold freeOrderedCurvSqFourPoint ymFreeUrsell4
    rw [hcycle _ _ _ _ (hsep 0 1 (by decide)) (hsep 1 2 (by decide))
          (hsep 2 3 (by decide)) (hsep 3 0 (by decide)),
        hcycle _ _ _ _ (hsep 0 1 (by decide)) (hsep 1 3 (by decide))
          (hsep 3 2 (by decide)) (hsep 2 0 (by decide)),
        hcycle _ _ _ _ (hsep 0 2 (by decide)) (hsep 2 1 (by decide))
          (hsep 1 3 (by decide)) (hsep 3 0 (by decide))]
    ring
  refine ⟨hmat, hgen, fun r hr ↦ ?_⟩
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsq_d := squareConfig4D_normSq r
  have hsq_sep : ∀ i j : Fin 4, i ≠ j →
      TraceAmplitude.normSq (squareConfig4D r i - squareConfig4D r j) ≠ 0 := by
    intro i j hij
    (fin_cases i <;> fin_cases j) <;> dsimp only
    · exact absurd rfl hij
    · erw [hsq_d.1]; positivity
    · erw [hsq_d.2.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, hsq_d.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, hsq_d.1]; positivity
    · exact absurd rfl hij
    · erw [hsq_d.2.1]; positivity
    · erw [hsq_d.2.2.2.2.2]; positivity
    · erw [normSq_sub_comm_local, hsq_d.2.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, hsq_d.2.1]; positivity
    · exact absurd rfl hij
    · erw [hsq_d.2.2.1]; positivity
    · erw [hsq_d.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, hsq_d.2.2.2.2.2]; positivity
    · erw [normSq_sub_comm_local, hsq_d.2.2.1]; positivity
    · exact absurd rfl hij
  have htet_d := tetraConfig4D_normSq r
  have htet_sep : ∀ i j : Fin 4, i ≠ j →
      TraceAmplitude.normSq (tetraConfig4D r i - tetraConfig4D r j) ≠ 0 := by
    intro i j hij
    (fin_cases i <;> fin_cases j) <;> dsimp only
    · exact absurd rfl hij
    · erw [htet_d.1]; positivity
    · erw [htet_d.2.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, htet_d.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, htet_d.1]; positivity
    · exact absurd rfl hij
    · erw [htet_d.2.1]; positivity
    · erw [htet_d.2.2.2.2.2]; positivity
    · erw [normSq_sub_comm_local, htet_d.2.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, htet_d.2.1]; positivity
    · exact absurd rfl hij
    · erw [htet_d.2.2.1]; positivity
    · erw [htet_d.2.2.2.1]; positivity
    · erw [normSq_sub_comm_local, htet_d.2.2.2.2.2]; positivity
    · erw [normSq_sub_comm_local, htet_d.2.2.1]; positivity
    · exact absurd rfl hij
  refine ⟨?_, ?_⟩
  · rw [hgen (squareConfig4D r) hsq_sep]
    by_cases hNg : N_g = 0
    · subst hNg
      simp [ymFreeUrsell4]
    · have h48 := (planar_square_48_wick_budget_reconciles_ymFreeUrsell4
        (Nat.pos_of_ne_zero hNg) hr).2.2.2.2.2.1
      rw [← h48]
      unfold wickSquare48TotalBudget wickSquareAdjBudget wickSquareCrossBudget
      push_cast
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hr.ne']
      ring
  · rw [hgen (tetraConfig4D r) htet_sep, (ym_tetra_holonomies_and_ratio_eq_zero N_g hr).2.1,
      mul_zero]

/-- **UCPB2b.2 (`cAFCubeUrsell4Const_1loop_and_2loop_derivation`):**
    First-principles `π⁸`-free 1-loop and Caswell–Jones 2-loop derivation of `cAFCubeUrsell4Const`:
    1. `0 < cAFCubeUrsell4Const d c_R N_g` and `cAFCubeUrsell4Const d c_R N_g =
       shortDistanceSquareVertexRatio N_g * (cAFCube d c_R N_g) ^ 2`;
    2. Exact 1-loop identity on `0 < r`, `Λ * r < 1`:
       `cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r =
       cAFCubeUrsell4Const d c_R N_g / (r ^ 16 * (log (1 / (Λ * r))) ^ 4)`;
    3. Both 1-loop and Caswell–Jones `51 / 121` 2-loop models satisfy
       `r ^ 16 * (log (1 / r)) ^ 4 * model(r) → cAFCubeUrsell4Const d c_R N_g` as `r → 0⁺`;
    4. Exact coupling-independent, `(d, c_R, Λ, r)`-independent planar-square kurtosis ratio
       `3 / (4 * N_g)` at every finite `r > 0` in the UV domain. -/
theorem cAFCubeUrsell4Const_1loop_and_2loop_derivation
    {d N_g : ℕ} (hd : 2 ≤ d) (hNg : 0 < N_g) {c_R Λ : ℝ} (hc_R : 0 < c_R) (hΛ : 0 < Λ) :
    0 < cAFCubeUrsell4Const d c_R N_g ∧
    cAFCubeUrsell4Const d c_R N_g =
      shortDistanceSquareVertexRatio N_g * (cAFCube d c_R N_g) ^ 2 ∧
    (∀ r : ℝ, 0 < r → Λ * r < 1 →
      cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r =
        cAFCubeUrsell4Const d c_R N_g /
          (r ^ 16 * (Real.log (1 / (Λ * r))) ^ 4)) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 16 * (Real.log (1 / r)) ^ 4 * cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCubeUrsell4Const d c_R N_g)) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 16 * (Real.log (1 / r)) ^ 4 * cubeFieldFreeUrsell4_2Loop d c_R N_g Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCubeUrsell4Const d c_R N_g)) ∧
    (∀ r : ℝ, 0 < r → 1 < Real.log (1 / (Λ * r)) →
      cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r /
          (cubeFieldFreeWick1Loop d c_R N_g Λ ![r, 0, 0, 0]) ^ 2 =
        shortDistanceSquareVertexRatio N_g ∧
      cubeFieldFreeUrsell4_2Loop d c_R N_g Λ r /
          (cubeFieldFreeWick2Loop d c_R N_g Λ ![r, 0, 0, 0]) ^ 2 =
        shortDistanceSquareVertexRatio N_g) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hd)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hNg_pos : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hNg
  have hNg_ne : (N_g : ℝ) ≠ 0 := hNg_pos.ne'
  have hcR_ne : c_R ≠ 0 := hc_R.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpos : 0 < cAFCubeUrsell4Const d c_R N_g := by
    unfold cAFCubeUrsell4Const
    positivity
  have hrel : cAFCubeUrsell4Const d c_R N_g =
      shortDistanceSquareVertexRatio N_g * (cAFCube d c_R N_g) ^ 2 := by
    unfold cAFCubeUrsell4Const shortDistanceSquareVertexRatio cAFCube
    field_simp [hd_ne, hNg_ne, hcR_ne]
    ring
  have hexact : ∀ r : ℝ, 0 < r → Λ * r < 1 →
      cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r =
        cAFCubeUrsell4Const d c_R N_g /
          (r ^ 16 * (Real.log (1 / (Λ * r))) ^ 4) := by
    intro r hr hrΛ
    have hL_pos : 0 < Real.log (1 / (Λ * r)) :=
      Real.log_pos (one_lt_one_div (mul_pos hΛ hr) hrΛ)
    have hsq4 := ((freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen N_g).2.2 r hr).1
    unfold cubeFieldFreeUrsell4_1Loop faithfulRunningBeta1Loop cAFCubeUrsell4Const
    rw [hsq4]
    have hr16_ne : r ^ 16 ≠ 0 := (pow_pos hr 16).ne'
    have hL_ne : Real.log (1 / (Λ * r)) ≠ 0 := hL_pos.ne'
    field_simp [hd_ne, hcR_ne, hpi, hr16_ne, hL_ne]
    ring
  have h2pt := cAFCube_first_principles_1loop_and_2loop_derivation hd hNg hc_R hΛ
  have hax_norm : ∀ r : ℝ, 0 < r →
      euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r ∧
        TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
    intro r hr
    have hns : TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
      unfold TraceAmplitude.normSq
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine ⟨?_, hns⟩
    unfold euclidNorm4 euclidNormSq4
    have heq : (∑ μ : Fin 4, (![r, 0, 0, 0] : Spacetime4) μ ^ 2) = r ^ 2 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heq]
    exact Real.sqrt_sq hr.le
  have hrat_pt : ∀ r : ℝ, 0 < r → 1 < Real.log (1 / (Λ * r)) →
      cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r /
          (cubeFieldFreeWick1Loop d c_R N_g Λ ![r, 0, 0, 0]) ^ 2 =
        shortDistanceSquareVertexRatio N_g ∧
      cubeFieldFreeUrsell4_2Loop d c_R N_g Λ r /
          (cubeFieldFreeWick2Loop d c_R N_g Λ ![r, 0, 0, 0]) ^ 2 =
        shortDistanceSquareVertexRatio N_g := by
    intro r hr hL1
    have hax := hax_norm r hr
    have hns_ne : TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) ≠ 0 := by
      rw [hax.2]; exact (sq_pos_of_pos hr).ne'
    have h2_val : freeOrderedCurvSqTwoPoint N_g ![r, 0, 0, 0] =
        12 * (N_g : ℝ) / (Real.pi ^ 4 * r ^ 8) := by
      rw [(freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4 N_g hns_ne).1, hax.2]
      ring
    have h4_val := ((freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen N_g).2.2 r hr).1
    have hL_pos : 0 < Real.log (1 / (Λ * r)) := lt_trans zero_lt_one hL1
    have hll_pos : 0 < Real.log (Real.log (1 / (Λ * r))) := Real.log_pos hL1
    have hb1_pos : 0 < faithfulRunningBeta1Loop c_R Λ r := by
      unfold faithfulRunningBeta1Loop; positivity
    have hb2_pos : 0 < faithfulRunningBeta2Loop c_R Λ r := by
      unfold faithfulRunningBeta2Loop; positivity
    refine ⟨?_, ?_⟩
    · unfold cubeFieldFreeUrsell4_1Loop cubeFieldFreeWick1Loop shortDistanceSquareVertexRatio
      rw [hax.1, h4_val, h2_val]
      have hb1_ne := hb1_pos.ne'
      field_simp [hd_ne, hcR_ne, hb1_ne, hNg_ne, hpi, hr.ne']
      ring
    · unfold cubeFieldFreeUrsell4_2Loop cubeFieldFreeWick2Loop shortDistanceSquareVertexRatio
      rw [hax.1, h4_val, h2_val]
      have hb2_ne := hb2_pos.ne'
      field_simp [hd_ne, hcR_ne, hb2_ne, hNg_ne, hpi, hr.ne']
      ring
  -- Deduce both `r → 0⁺` limits directly from `h2pt` squared times `3 / (4 * N_g)`:
  have hev_L1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 < Real.log (1 / (Λ * r)) := by
    have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 / (Λ * Real.exp 1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hlt] with r (hr : 0 < r) hre
    have hexp_lt : Λ * r * Real.exp 1 < 1 := by
      have h1 := (lt_div_iff₀ (mul_pos hΛ (Real.exp_pos 1))).mp hre
      linarith
    have hdiv_gt : Real.exp 1 < 1 / (Λ * r) :=
      (lt_div_iff₀ (mul_pos hΛ hr)).mpr (by linarith)
    have hlog := Real.log_lt_log (Real.exp_pos 1) hdiv_gt
    rwa [Real.log_exp] at hlog
  have hlim1 : Tendsto (fun r : ℝ ↦
      r ^ 16 * (Real.log (1 / r)) ^ 4 * cubeFieldFreeUrsell4_1Loop d c_R N_g Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCubeUrsell4Const d c_R N_g)) := by
    have hbase := ((h2pt.2.1.pow 2).const_mul (shortDistanceSquareVertexRatio N_g))
    rw [← hrel] at hbase
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_L1] with r (hr : 0 < r) hL1
    have hax := hax_norm r hr
    have hns_ne : TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) ≠ 0 := by
      rw [hax.2]; exact (sq_pos_of_pos hr).ne'
    have h2_pos : 0 < cubeFieldFreeWick1Loop d c_R N_g Λ ![r, 0, 0, 0] := by
      unfold cubeFieldFreeWick1Loop faithfulRunningBeta1Loop
      rw [hax.1, (freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4 N_g hns_ne).1, hax.2]
      have hL_pos : 0 < Real.log (1 / (Λ * r)) := lt_trans zero_lt_one hL1
      positivity
    have hr1 := (div_eq_iff (pow_pos h2_pos 2).ne').mp (hrat_pt r hr hL1).1
    rw [hr1]
    ring
  have hlim2 : Tendsto (fun r : ℝ ↦
      r ^ 16 * (Real.log (1 / r)) ^ 4 * cubeFieldFreeUrsell4_2Loop d c_R N_g Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCubeUrsell4Const d c_R N_g)) := by
    have hbase := ((h2pt.2.2.1.pow 2).const_mul (shortDistanceSquareVertexRatio N_g))
    rw [← hrel] at hbase
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_L1] with r (hr : 0 < r) hL1
    have hax := hax_norm r hr
    have hns_ne : TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) ≠ 0 := by
      rw [hax.2]; exact (sq_pos_of_pos hr).ne'
    have h2_pos : 0 < cubeFieldFreeWick2Loop d c_R N_g Λ ![r, 0, 0, 0] := by
      unfold cubeFieldFreeWick2Loop faithfulRunningBeta2Loop
      rw [hax.1, (freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4 N_g hns_ne).1, hax.2]
      have hL_pos : 0 < Real.log (1 / (Λ * r)) := lt_trans zero_lt_one hL1
      have hll_pos : 0 < Real.log (Real.log (1 / (Λ * r))) := Real.log_pos hL1
      positivity
    have hr2 := (div_eq_iff (pow_pos h2_pos 2).ne').mp (hrat_pt r hr hL1).2
    rw [hr2]
    ring
  exact ⟨hpos, hrel, hexact, hlim1, hlim2, hrat_pt⟩

/-! ## Part 8 (`UCPB3`): `L¹`-Only Perturbed Small-Domain Cumulant Sandwich & Rescaled BCH
Curvature Decomposition -/

/-- Perturbed expectation `(∫ v in S_dom, F v * w v) / (∫ v in S_dom, w v)` on a measurable
    small-field domain `S_dom ⊆ I → ℝ`. -/
def pertDomExpect {I : Type*} [Fintype I]
    (S_dom : Set (I → ℝ)) (w F : (I → ℝ) → ℝ) : ℝ :=
  (∫ v in S_dom, F v * w v) / (∫ v in S_dom, w v)

/-- Perturbed 4-point connected cumulant on `S_dom` under density `w`. -/
def pertDomCumulant4 {I : Type*} [Fintype I]
    (S_dom : Set (I → ℝ)) (w : (I → ℝ) → ℝ) (Φ : Fin 4 → (I → ℝ) → ℝ) : ℝ :=
  pertDomExpect S_dom w (fun v ↦ ∏ r : Fin 4, Φ r v) -
    pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 1 v) *
      pertDomExpect S_dom w (fun v ↦ Φ 2 v * Φ 3 v) -
    pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 2 v) *
      pertDomExpect S_dom w (fun v ↦ Φ 1 v * Φ 3 v) -
    pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 3 v) *
      pertDomExpect S_dom w (fun v ↦ Φ 1 v * Φ 2 v)

/-- **UCPB3a (`smallDomain_perturbed_expect_and_cumulant4_diff_le`):**
    `L^∞`-free perturbed small-domain expectation and 4-point cumulant comparison against the
    full-space Gaussian measure `exp(-(1/2) vᵀ Q v)`:
    whenever `exp(-δ_anh) W₀ ≤ w ≤ exp(δ_anh) W₀` on `S_dom` (`0 ≤ δ_anh`) and the complement
    Gaussian mass satisfies `(∫_{S_domᶜ} W₀) / Z₀ ≤ ε_tail ≤ 1 / 2`:
    1. `0 < ∫_{S_dom} w`, and for any `F` with `(∫_{S_domᶜ} |F| W₀) / Z₀ ≤ ε_F`,
       `|pertDomExpect S_dom w F - gaussFullExpect Q F| ≤
         2 * exp(δ_anh) * ((2 * (exp(δ_anh) - 1) + ε_tail) * gaussFullExpect Q |F| + ε_F)`;
    2. Consequently, for any 4-tuple `Φ` with Gaussian pair/quartic absolute moments `≤ (M₂, M₄)`
       and complement tails `≤ (ε₂, ε₄)`,
       `|pertDomCumulant4 S_dom w Φ - gaussFullCumulant4 Q Φ| ≤ Δ₄ + 3 * (2 * M₂ + Δ₂) * Δ₂`. -/
theorem smallDomain_perturbed_expect_and_cumulant4_diff_le {I : Type*}
    [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    {S_dom : Set (I → ℝ)} (hS_meas : MeasurableSet S_dom)
    {w : (I → ℝ) → ℝ} (hw_int : IntegrableOn w S_dom volume)
    {δ_anh ε_tail : ℝ} (hδ_nn : 0 ≤ δ_anh) (hε_nn : 0 ≤ ε_tail) (hε_half : ε_tail ≤ 1 / 2)
    (hw_lo : ∀ v ∈ S_dom,
      Real.exp (-δ_anh) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤ w v)
    (hw_hi : ∀ v ∈ S_dom,
      w v ≤ Real.exp δ_anh * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
    (htail : (∫ v in S_domᶜ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q ≤
      ε_tail) :
    0 < (∫ v in S_dom, w v) ∧
    (∀ (F : (I → ℝ) → ℝ) (ε_F : ℝ),
      Integrable (fun v ↦ F v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume →
      IntegrableOn (fun v ↦ F v * w v) S_dom volume →
      (∫ v in S_domᶜ, |F v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q ≤
        ε_F →
      |pertDomExpect S_dom w F - gaussFullExpect Q F| ≤
        2 * Real.exp δ_anh *
          ((2 * (Real.exp δ_anh - 1) + ε_tail) * gaussFullExpect Q (fun v ↦ |F v|) + ε_F)) ∧
    (∀ (Φ : Fin 4 → (I → ℝ) → ℝ) (M₂ M₄ ε₂ ε₄ : ℝ),
      0 ≤ M₂ → 0 ≤ M₄ → 0 ≤ ε₂ → 0 ≤ ε₄ →
      Integrable (fun v ↦ (∏ r : Fin 4, Φ r v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
        volume →
      IntegrableOn (fun v ↦ (∏ r : Fin 4, Φ r v) * w v) S_dom volume →
      gaussFullExpect Q (fun v ↦ |∏ r : Fin 4, Φ r v|) ≤ M₄ →
      (∫ v in S_domᶜ, |∏ r : Fin 4, Φ r v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) /
          multidimGaussZ Q ≤ ε₄ →
      (∀ r s : Fin 4, r < s →
        Integrable (fun v ↦ (Φ r v * Φ s v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
          volume ∧
        IntegrableOn (fun v ↦ (Φ r v * Φ s v) * w v) S_dom volume ∧
        gaussFullExpect Q (fun v ↦ |Φ r v * Φ s v|) ≤ M₂ ∧
        (∫ v in S_domᶜ, |Φ r v * Φ s v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) /
            multidimGaussZ Q ≤ ε₂) →
      let Δ₂ := 2 * Real.exp δ_anh * ((2 * (Real.exp δ_anh - 1) + ε_tail) * M₂ + ε₂)
      let Δ₄ := 2 * Real.exp δ_anh * ((2 * (Real.exp δ_anh - 1) + ε_tail) * M₄ + ε₄)
      |pertDomCumulant4 S_dom w Φ - gaussFullCumulant4 Q Φ| ≤
        Δ₄ + 3 * (2 * M₂ + Δ₂) * Δ₂) := by
  classical
  set W₀ : (I → ℝ) → ℝ := fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  set Z₀ := multidimGaussZ Q
  obtain ⟨hdet_pos, hint_W₀, hZ₀_eq⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hZ₀_pos : 0 < Z₀ := by
    dsimp only [Z₀]
    rw [hZ₀_eq]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdet_pos)
  have hsplit_W₀ : (∫ v in S_dom, W₀ v) + (∫ v in S_domᶜ, W₀ v) = Z₀ :=
    integral_add_compl hS_meas hint_W₀
  have hcompl_le : (∫ v in S_domᶜ, W₀ v) ≤ ε_tail * Z₀ :=
    (div_le_iff₀ hZ₀_pos).mp htail
  have hS_W₀_ge : (1 / 2 : ℝ) * Z₀ ≤ ∫ v in S_dom, W₀ v := by
    nlinarith
  set Z_w := ∫ v in S_dom, w v
  have hZw_ge : Real.exp (-δ_anh) * ((1 / 2 : ℝ) * Z₀) ≤ Z_w := by
    have hmono := setIntegral_mono_on (hint_W₀.integrableOn.const_mul (Real.exp (-δ_anh)))
      hw_int hS_meas fun v hv ↦ hw_lo v hv
    rw [integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hS_W₀_ge (Real.exp_pos _).le).trans hmono
  have hZw_pos : 0 < Z_w := lt_of_lt_of_le (by positivity) hZw_ge
  have hZ_ratio_le : Z₀ / Z_w ≤ 2 * Real.exp δ_anh := by
    rw [div_le_iff₀ hZw_pos]
    calc Z₀ = (2 * Real.exp δ_anh) * (Real.exp (-δ_anh) * ((1 / 2 : ℝ) * Z₀)) := by
          have hexp1 : Real.exp δ_anh * Real.exp (-δ_anh) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc Z₀ = (Real.exp δ_anh * Real.exp (-δ_anh)) * Z₀ := by rw [hexp1, one_mul]
            _ = (2 * Real.exp δ_anh) * (Real.exp (-δ_anh) * ((1 / 2 : ℝ) * Z₀)) := by ring
      _ ≤ (2 * Real.exp δ_anh) * Z_w := mul_le_mul_of_nonneg_left hZw_ge (by positivity)
  have hexp_sub_nn : 0 ≤ Real.exp δ_anh - 1 := by
    linarith [Real.one_le_exp hδ_nn]
  have hw_diff : ∀ v ∈ S_dom, |w v - W₀ v| ≤ (Real.exp δ_anh - 1) * W₀ v := by
    intro v hv
    have hW_pos : 0 < W₀ v := Real.exp_pos _
    have hexp_sym : 1 - Real.exp (-δ_anh) ≤ Real.exp δ_anh - 1 := by
      have hid : (Real.exp δ_anh - 1) - (1 - Real.exp (-δ_anh)) =
          Real.exp (-δ_anh) * (Real.exp δ_anh - 1) ^ 2 := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos δ_anh).ne']
      have hnn : 0 ≤ Real.exp (-δ_anh) * (Real.exp δ_anh - 1) ^ 2 := by positivity
      linarith
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [hw_hi v hv]
    · have h1 := hw_lo v hv
      have h2 := mul_le_mul_of_nonneg_right hexp_sym hW_pos.le
      linarith
  have hZw_diff : |Z_w - Z₀| ≤ ((Real.exp δ_anh - 1) + ε_tail) * Z₀ := by
    have hrew : Z_w - Z₀ = ((∫ v in S_dom, w v) - (∫ v in S_dom, W₀ v)) - ∫ v in S_domᶜ, W₀ v := by
      dsimp only [Z_w]; linarith [hsplit_W₀]
    rw [hrew, ← integral_sub hw_int hint_W₀.integrableOn]
    have h1 : |∫ v in S_dom, (w v - W₀ v)| ≤ (Real.exp δ_anh - 1) * Z₀ := by
      have hnorm : |∫ v in S_dom, (w v - W₀ v)| ≤ ∫ v in S_dom, |w v - W₀ v| := by
        simpa [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict S_dom) (fun v ↦ w v - W₀ v))
      have hdom := setIntegral_mono_on (hw_int.sub hint_W₀.integrableOn).norm
        (hint_W₀.integrableOn.const_mul (Real.exp δ_anh - 1)) hS_meas fun v hv ↦ by
          change ‖w v - W₀ v‖ ≤ (Real.exp δ_anh - 1) * W₀ v
          rw [Real.norm_eq_abs]
          exact hw_diff v hv
      rw [integral_const_mul] at hdom
      have hle_full : (∫ v in S_dom, W₀ v) ≤ Z₀ :=
        setIntegral_le_integral hint_W₀ (Eventually.of_forall fun v ↦ (Real.exp_pos _).le)
      exact hnorm.trans (hdom.trans (mul_le_mul_of_nonneg_left hle_full hexp_sub_nn))
    have hcompl_nn : 0 ≤ ∫ v in S_domᶜ, W₀ v :=
      setIntegral_nonneg hS_meas.compl fun v _ ↦ (Real.exp_pos _).le
    have hsub := abs_sub (∫ v in S_dom, (w v - W₀ v)) (∫ v in S_domᶜ, W₀ v)
    rw [abs_of_nonneg hcompl_nn] at hsub
    nlinarith
  have hexpect_bound : ∀ (F : (I → ℝ) → ℝ) (ε_F : ℝ),
      Integrable (fun v ↦ F v * W₀ v) volume →
      IntegrableOn (fun v ↦ F v * w v) S_dom volume →
      (∫ v in S_domᶜ, |F v| * W₀ v) / Z₀ ≤ ε_F →
      |pertDomExpect S_dom w F - gaussFullExpect Q F| ≤
        2 * Real.exp δ_anh *
          ((2 * (Real.exp δ_anh - 1) + ε_tail) * gaussFullExpect Q (fun v ↦ |F v|) + ε_F) := by
    intro F ε_F hint_FW₀ hint_Fw hF_tail
    have hint_absF : Integrable (fun v ↦ |F v| * W₀ v) volume := by
      refine hint_FW₀.norm.congr (Eventually.of_forall fun v ↦ ?_)
      simp only [W₀, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsplit_F : (∫ v in S_dom, F v * W₀ v) + (∫ v in S_domᶜ, F v * W₀ v) =
        ∫ v, F v * W₀ v := integral_add_compl hS_meas hint_FW₀
    set N_w := ∫ v in S_dom, F v * w v
    set N₀ := ∫ v, F v * W₀ v
    have hN_diff : |N_w - N₀| ≤
        ((Real.exp δ_anh - 1) * gaussFullExpect Q (fun v ↦ |F v|) + ε_F) * Z₀ := by
      have hrew : N_w - N₀ =
          ((∫ v in S_dom, F v * w v) - (∫ v in S_dom, F v * W₀ v)) -
            ∫ v in S_domᶜ, F v * W₀ v := by
        dsimp only [N_w, N₀]; linarith [hsplit_F]
      rw [hrew, ← integral_sub hint_Fw hint_FW₀.integrableOn]
      have h1 : |∫ v in S_dom, (F v * w v - F v * W₀ v)| ≤
          (Real.exp δ_anh - 1) * gaussFullExpect Q (fun v ↦ |F v|) * Z₀ := by
        have hnorm : |∫ v in S_dom, (F v * w v - F v * W₀ v)| ≤
            ∫ v in S_dom, ‖F v * w v - F v * W₀ v‖ := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := volume.restrict S_dom)
              (fun v ↦ F v * w v - F v * W₀ v))
        have hdom := setIntegral_mono_on (hint_Fw.sub hint_FW₀.integrableOn).norm
          (hint_absF.integrableOn.const_mul (Real.exp δ_anh - 1)) hS_meas fun v hv ↦ by
            change ‖F v * w v - F v * W₀ v‖ ≤ _
            have hfac : ‖F v * w v - F v * W₀ v‖ = |F v| * |w v - W₀ v| := by
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
            rw [hfac]
            calc |F v| * |w v - W₀ v|
                ≤ |F v| * ((Real.exp δ_anh - 1) * W₀ v) :=
                  mul_le_mul_of_nonneg_left (hw_diff v hv) (abs_nonneg _)
              _ = (Real.exp δ_anh - 1) * (|F v| * W₀ v) := by ring
        rw [integral_const_mul] at hdom
        have hle_full : (∫ v in S_dom, |F v| * W₀ v) ≤ ∫ v, |F v| * W₀ v :=
          setIntegral_le_integral hint_absF (Eventually.of_forall fun v ↦ by positivity)
        have hE_eq : (∫ v, |F v| * W₀ v) = gaussFullExpect Q (fun v ↦ |F v|) * Z₀ := by
          unfold gaussFullExpect
          exact (div_mul_cancel₀ _ hZ₀_pos.ne').symm
        calc |∫ v in S_dom, (F v * w v - F v * W₀ v)|
            ≤ (Real.exp δ_anh - 1) * (∫ v, |F v| * W₀ v) :=
              hnorm.trans (hdom.trans (mul_le_mul_of_nonneg_left hle_full hexp_sub_nn))
          _ = (Real.exp δ_anh - 1) * gaussFullExpect Q (fun v ↦ |F v|) * Z₀ := by
              rw [hE_eq]; ring
      have h2 : |∫ v in S_domᶜ, F v * W₀ v| ≤ ε_F * Z₀ := by
        have hnorm : |∫ v in S_domᶜ, F v * W₀ v| ≤ ∫ v in S_domᶜ, |F v| * W₀ v := by
          have hn : |∫ v in S_domᶜ, F v * W₀ v| ≤ ∫ v in S_domᶜ, ‖F v * W₀ v‖ := by
            simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (μ := volume.restrict S_domᶜ) (fun v ↦ F v * W₀ v))
          refine hn.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v ↦ ?_)))
          simp only [W₀, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact hnorm.trans ((div_le_iff₀ hZ₀_pos).mp hF_tail)
      have hsub := abs_sub (∫ v in S_dom, (F v * w v - F v * W₀ v)) (∫ v in S_domᶜ, F v * W₀ v)
      nlinarith
    have hE₀_abs : |gaussFullExpect Q F| ≤ gaussFullExpect Q (fun v ↦ |F v|) := by
      unfold gaussFullExpect
      rw [abs_div, abs_of_pos hZ₀_pos]
      refine div_le_div_of_nonneg_right ?_ hZ₀_pos.le
      have hn : |∫ v, F v * W₀ v| ≤ ∫ v, ‖F v * W₀ v‖ := by
        simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun v ↦ F v * W₀ v))
      refine hn.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v ↦ ?_)))
      simp only [W₀, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpert_eq : pertDomExpect S_dom w F = N_w / Z_w := rfl
    have hgauss_eq : gaussFullExpect Q F = N₀ / Z₀ := rfl
    have hid_alg : (pertDomExpect S_dom w F - gaussFullExpect Q F) * Z_w =
        (N_w - N₀) + gaussFullExpect Q F * (Z₀ - Z_w) := by
      rw [hpert_eq, hgauss_eq]
      calc (N_w / Z_w - N₀ / Z₀) * Z_w
          = N_w / Z_w * Z_w - (N₀ / Z₀) * Z_w := sub_mul _ _ _
        _ = N_w - (N₀ / Z₀) * Z_w := by rw [div_mul_cancel₀ N_w hZw_pos.ne']
        _ = N_w - (N₀ / Z₀) * Z₀ + (N₀ / Z₀) * (Z₀ - Z_w) := by ring
        _ = (N_w - N₀) + (N₀ / Z₀) * (Z₀ - Z_w) := by rw [div_mul_cancel₀ N₀ hZ₀_pos.ne']
    have hE_abs_nn : 0 ≤ gaussFullExpect Q (fun v ↦ |F v|) := by
      unfold gaussFullExpect
      exact div_nonneg (integral_nonneg fun v ↦ by positivity) hZ₀_pos.le
    set C_num := (2 * (Real.exp δ_anh - 1) + ε_tail) * gaussFullExpect Q (fun v ↦ |F v|) + ε_F
    have hnum_le : |(pertDomExpect S_dom w F - gaussFullExpect Q F) * Z_w| ≤ C_num * Z₀ := by
      rw [hid_alg]
      have htri := abs_add_le (N_w - N₀) (gaussFullExpect Q F * (Z₀ - Z_w))
      rw [abs_mul, abs_sub_comm Z₀ Z_w] at htri
      have hprod : |gaussFullExpect Q F| * |Z_w - Z₀| ≤
          gaussFullExpect Q (fun v ↦ |F v|) * (((Real.exp δ_anh - 1) + ε_tail) * Z₀) :=
        mul_le_mul hE₀_abs hZw_diff (abs_nonneg _) hE_abs_nn
      dsimp only [C_num]
      nlinarith
    rw [abs_mul, abs_of_pos hZw_pos] at hnum_le
    have hC_nn : 0 ≤ C_num := by
      have h0 : 0 ≤ C_num * Z₀ := le_trans (by positivity) hnum_le
      exact nonneg_of_mul_nonneg_left h0 hZ₀_pos
    have hdiv : |pertDomExpect S_dom w F - gaussFullExpect Q F| ≤ C_num * (Z₀ / Z_w) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hZw_pos).mpr hnum_le
    calc |pertDomExpect S_dom w F - gaussFullExpect Q F|
        ≤ C_num * (Z₀ / Z_w) := hdiv
      _ ≤ C_num * (2 * Real.exp δ_anh) := mul_le_mul_of_nonneg_left hZ_ratio_le hC_nn
      _ = 2 * Real.exp δ_anh * C_num := by ring
  refine ⟨hZw_pos, hexpect_bound, ?_⟩
  intro Φ M₂ M₄ ε₂ ε₄ hM₂ hM₄ hε₂ hε₄ hi4_0 hi4_w hE4_M hE4_tail hpair Δ₂ Δ₄
  have hc_fac_nn : 0 ≤ 2 * (Real.exp δ_anh - 1) + ε_tail := by linarith
  have hΔ₂_nn : 0 ≤ Δ₂ := by dsimp only [Δ₂]; positivity
  have hdiff4 : |pertDomExpect S_dom w (fun v ↦ ∏ r : Fin 4, Φ r v) -
      gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, Φ r v)| ≤ Δ₄ := by
    have hb := hexpect_bound (fun v ↦ ∏ r : Fin 4, Φ r v) ε₄ hi4_0 hi4_w hE4_tail
    calc |pertDomExpect S_dom w (fun v ↦ ∏ r : Fin 4, Φ r v) -
            gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, Φ r v)|
        ≤ 2 * Real.exp δ_anh *
            ((2 * (Real.exp δ_anh - 1) + ε_tail) *
              gaussFullExpect Q (fun v ↦ |∏ r : Fin 4, Φ r v|) + ε₄) := hb
      _ ≤ Δ₄ := by
          dsimp only [Δ₄]
          have hlin : (2 * (Real.exp δ_anh - 1) + ε_tail) *
              gaussFullExpect Q (fun v ↦ |∏ r : Fin 4, Φ r v|) + ε₄ ≤
            (2 * (Real.exp δ_anh - 1) + ε_tail) * M₄ + ε₄ := by
            linarith [mul_le_mul_of_nonneg_left hE4_M hc_fac_nn]
          exact mul_le_mul_of_nonneg_left hlin (by positivity)
  have hpair_diff : ∀ r s : Fin 4, r < s →
      |pertDomExpect S_dom w (fun v ↦ Φ r v * Φ s v) -
          gaussFullExpect Q (fun v ↦ Φ r v * Φ s v)| ≤ Δ₂ ∧
      |gaussFullExpect Q (fun v ↦ Φ r v * Φ s v)| ≤ M₂ := by
    intro r s hrs
    obtain ⟨hi0, hiw, hM, htl⟩ := hpair r s hrs
    have hb := hexpect_bound (fun v ↦ Φ r v * Φ s v) ε₂ hi0 hiw htl
    have hd : |pertDomExpect S_dom w (fun v ↦ Φ r v * Φ s v) -
        gaussFullExpect Q (fun v ↦ Φ r v * Φ s v)| ≤ Δ₂ := by
      calc |pertDomExpect S_dom w (fun v ↦ Φ r v * Φ s v) -
              gaussFullExpect Q (fun v ↦ Φ r v * Φ s v)|
          ≤ 2 * Real.exp δ_anh *
              ((2 * (Real.exp δ_anh - 1) + ε_tail) *
                gaussFullExpect Q (fun v ↦ |Φ r v * Φ s v|) + ε₂) := hb
        _ ≤ Δ₂ := by
            dsimp only [Δ₂]
            have hlin : (2 * (Real.exp δ_anh - 1) + ε_tail) *
                gaussFullExpect Q (fun v ↦ |Φ r v * Φ s v|) + ε₂ ≤
              (2 * (Real.exp δ_anh - 1) + ε_tail) * M₂ + ε₂ := by
              linarith [mul_le_mul_of_nonneg_left hM hc_fac_nn]
            exact mul_le_mul_of_nonneg_left hlin (by positivity)
    have ha0 : |gaussFullExpect Q (fun v ↦ Φ r v * Φ s v)| ≤ M₂ := by
      refine le_trans ?_ hM
      unfold gaussFullExpect
      rw [abs_div, abs_of_pos hZ₀_pos]
      refine div_le_div_of_nonneg_right ?_ hZ₀_pos.le
      have hn : |∫ v, (Φ r v * Φ s v) * W₀ v| ≤ ∫ v, ‖(Φ r v * Φ s v) * W₀ v‖ := by
        simpa [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun v ↦ (Φ r v * Φ s v) * W₀ v))
      refine hn.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v ↦ ?_)))
      simp only [W₀, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact ⟨hd, ha0⟩
  have hmul_pair : ∀ (a b a₀ b₀ : ℝ),
      |a - a₀| ≤ Δ₂ → |b - b₀| ≤ Δ₂ → |a₀| ≤ M₂ → |b₀| ≤ M₂ →
      |a * b - a₀ * b₀| ≤ (2 * M₂ + Δ₂) * Δ₂ := by
    intro a b a₀ b₀ ha hb ha₀ hb₀
    have ha_le : |a| ≤ M₂ + Δ₂ := by
      have h1 := abs_add_le (a - a₀) a₀
      rw [sub_add_cancel] at h1
      linarith
    have hid : a * b - a₀ * b₀ = (a - a₀) * b₀ + a * (b - b₀) := by ring
    rw [hid]
    have ht := abs_add_le ((a - a₀) * b₀) (a * (b - b₀))
    rw [abs_mul, abs_mul] at ht
    have m1 : |a - a₀| * |b₀| ≤ Δ₂ * M₂ := mul_le_mul ha hb₀ (abs_nonneg _) hΔ₂_nn
    have m2 : |a| * |b - b₀| ≤ (M₂ + Δ₂) * Δ₂ :=
      mul_le_mul ha_le hb (abs_nonneg _) (by linarith)
    nlinarith
  obtain ⟨hd01, hm01⟩ := hpair_diff 0 1 (by decide)
  obtain ⟨hd23, hm23⟩ := hpair_diff 2 3 (by decide)
  obtain ⟨hd02, hm02⟩ := hpair_diff 0 2 (by decide)
  obtain ⟨hd13, hm13⟩ := hpair_diff 1 3 (by decide)
  obtain ⟨hd03, hm03⟩ := hpair_diff 0 3 (by decide)
  obtain ⟨hd12, hm12⟩ := hpair_diff 1 2 (by decide)
  have hp1 := hmul_pair _ _ _ _ hd01 hd23 hm01 hm23
  have hp2 := hmul_pair _ _ _ _ hd02 hd13 hm02 hm13
  have hp3 := hmul_pair _ _ _ _ hd03 hd12 hm03 hm12
  unfold pertDomCumulant4 gaussFullCumulant4
  set d4 := pertDomExpect S_dom w (fun v ↦ ∏ r : Fin 4, Φ r v) -
    gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, Φ r v)
  set dp1 := pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 1 v) *
      pertDomExpect S_dom w (fun v ↦ Φ 2 v * Φ 3 v) -
    gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 1 v) * gaussFullExpect Q (fun v ↦ Φ 2 v * Φ 3 v)
  set dp2 := pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 2 v) *
      pertDomExpect S_dom w (fun v ↦ Φ 1 v * Φ 3 v) -
    gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 2 v) * gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 3 v)
  set dp3 := pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 3 v) *
      pertDomExpect S_dom w (fun v ↦ Φ 1 v * Φ 2 v) -
    gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 3 v) * gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 2 v)
  have hrew_tot :
      (pertDomExpect S_dom w (fun v ↦ ∏ r : Fin 4, Φ r v) -
          pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 1 v) *
            pertDomExpect S_dom w (fun v ↦ Φ 2 v * Φ 3 v) -
          pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 2 v) *
            pertDomExpect S_dom w (fun v ↦ Φ 1 v * Φ 3 v) -
          pertDomExpect S_dom w (fun v ↦ Φ 0 v * Φ 3 v) *
            pertDomExpect S_dom w (fun v ↦ Φ 1 v * Φ 2 v)) -
        (gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, Φ r v) -
          gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 1 v) *
            gaussFullExpect Q (fun v ↦ Φ 2 v * Φ 3 v) -
          gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 2 v) *
            gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 3 v) -
          gaussFullExpect Q (fun v ↦ Φ 0 v * Φ 3 v) *
            gaussFullExpect Q (fun v ↦ Φ 1 v * Φ 2 v)) =
      d4 - dp1 - dp2 - dp3 := by
    dsimp only [d4, dp1, dp2, dp3]; ring
  rw [hrew_tot]
  have s1 := abs_sub (d4 - dp1 - dp2) dp3
  have s2 := abs_sub (d4 - dp1) dp2
  have s3 := abs_sub d4 dp1
  linarith

/-- **UCPB3b (`plaqCubeCellField_rescaled_bch_curv_quad_approx_le`):**
    Rescaled 24-face hypercube cell observable BCH curvature decomposition at arbitrary small-field
    Lie-algebra configurations `X : Link4D N → 𝔤`:
    1. Multiplying `plaqCubeCellField_bch_curv_bound` by
       `canonicalCubeScale (killingRatio L) (fun _ ↦ a) 0 = (killingRatio L)⁻¹ * a⁻⁴` (`0 < a`)
       approximates `Z_a * (1 - plaqCubeCellField ...)` by
       `(1 / (48 * d * c_R * a²)) ∑_{f : CubeFace4D} ‖latCurv4D a X ...‖_F²` up to `O(a)`;
    2. Isolating the purely quadratic abelian curl `linCurv4D X` from the non-abelian commutator
       `a • bchCurvComm4D X` bounds the quadratic-vs-full curvature difference explicitly by
       `(6 / (d * c_R)) * M₀² * (M₁ + 3 * M₀²)` (`O(g³ + g⁴)` at `X = g • A`). -/
theorem plaqCubeCellField_rescaled_bch_curv_quad_approx_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a)
    {X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (x : Site4D N)
    (hlin_bdd : ∀ f : CubeFace4D,
      frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ≤ a * M₁)
    (haM : a * M₀ ≤ 1) :
    let Z_a := canonicalCubeScale (killingRatio L) (fun _ : ℕ ↦ a) 0
    let Q_lat := (1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2)) *
      ∑ f : CubeFace4D,
        frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2
    let Q_lin := (1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2)) *
      ∑ f : CubeFace4D,
        frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2
    |Z_a * (1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a X hX)) - Q_lat| ≤
      (100 / ((L.repDim : ℝ) * killingRatio L)) * (M₀ + M₁ + 1) ^ 6 * a ∧
    |Q_lat - Q_lin| ≤
      (6 / ((L.repDim : ℝ) * killingRatio L)) * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) := by
  intro Z_a Q_lat Q_lin
  have ha_abs : |a| = a := abs_of_pos ha
  have hlin_abs : ∀ f : CubeFace4D,
      frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ≤ |a| * M₁ := by
    intro f; rw [ha_abs]; exact hlin_bdd f
  have haM_abs : |a| * M₀ ≤ 1 := by rwa [ha_abs]
  have hbch := plaqCubeCellField_bch_curv_bound L a hX hM₀ hM₁ hX_bdd x hlin_abs haM_abs
  rw [ha_abs] at hbch
  have hcR_pos : 0 < killingRatio L := killingRatio_pos L
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hZ_pos : 0 < Z_a := by
    dsimp [Z_a]; unfold canonicalCubeScale; positivity
  refine ⟨?_, ?_⟩
  · have hrew :
        Z_a * (1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a X hX)) - Q_lat =
          Z_a * ((1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a X hX)) -
            (a ^ 2 / (48 * (L.repDim : ℝ))) *
              ∑ f : CubeFace4D,
                frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2) := by
      dsimp only [Z_a, Q_lat]
      unfold canonicalCubeScale
      set S := ∑ f : CubeFace4D,
        frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2
      field_simp [ha.ne', hd_pos.ne', hcR_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hZ_pos]
    calc Z_a * |(1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a X hX)) -
            (a ^ 2 / (48 * (L.repDim : ℝ))) *
              ∑ f : CubeFace4D,
                frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2|
        ≤ Z_a * ((100 / (L.repDim : ℝ)) * (M₀ + M₁ + 1) ^ 6 * a ^ 5) :=
          mul_le_mul_of_nonneg_left hbch hZ_pos.le
      _ = (100 / ((L.repDim : ℝ) * killingRatio L)) * (M₀ + M₁ + 1) ^ 6 * a := by
          dsimp only [Z_a]
          unfold canonicalCubeScale
          field_simp [ha.ne', hd_pos.ne', hcR_pos.ne']
  · have hbch_face : ∀ f : CubeFace4D,
        |frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 -
            frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2| ≤
          12 * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) * a ^ 2 := by
      intro f
      set y := cubeShiftSite x f.1.1
      set μ := f.1.2.1.1
      set ν := f.1.2.1.2
      set U := linCurv4D X y μ ν
      set B := bchCurvComm4D X y μ ν
      have hB_le : frobNorm B ≤ 6 * M₀ ^ 2 := by
        dsimp only [B]
        unfold bchCurvComm4D
        rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have c1 : frobNorm (lieBrack (X (y, μ)) (X (shiftSite4D y μ, ν))) ≤ 2 * M₀ ^ 2 := by
          calc frobNorm (lieBrack (X (y, μ)) (X (shiftSite4D y μ, ν)))
              ≤ 2 * (frobNorm (X (y, μ)) * frobNorm (X (shiftSite4D y μ, ν))) :=
                frobNorm_lieBrack_le _ _
            _ ≤ 2 * (M₀ * M₀) := mul_le_mul_of_nonneg_left
                (mul_le_mul (hX_bdd _) (hX_bdd _) (frobNorm_nonneg _) hM₀) (by norm_num)
            _ = 2 * M₀ ^ 2 := by ring
        have c2 : frobNorm (lieBrack (X (shiftSite4D y ν, μ)) (X (y, ν))) ≤ 2 * M₀ ^ 2 := by
          calc frobNorm (lieBrack (X (shiftSite4D y ν, μ)) (X (y, ν)))
              ≤ 2 * (frobNorm (X (shiftSite4D y ν, μ)) * frobNorm (X (y, ν))) :=
                frobNorm_lieBrack_le _ _
            _ ≤ 2 * (M₀ * M₀) := mul_le_mul_of_nonneg_left
                (mul_le_mul (hX_bdd _) (hX_bdd _) (frobNorm_nonneg _) hM₀) (by norm_num)
            _ = 2 * M₀ ^ 2 := by ring
        have hs1 : frobNorm (X (y, μ) + X (shiftSite4D y μ, ν)) ≤ 2 * M₀ := by
          linarith [frobNorm_add_le (X (y, μ)) (X (shiftSite4D y μ, ν)),
            hX_bdd (y, μ), hX_bdd (shiftSite4D y μ, ν)]
        have hs2 : frobNorm (X (shiftSite4D y ν, μ) + X (y, ν)) ≤ 2 * M₀ := by
          linarith [frobNorm_add_le (X (shiftSite4D y ν, μ)) (X (y, ν)),
            hX_bdd (shiftSite4D y ν, μ), hX_bdd (y, ν)]
        have c3 : frobNorm (lieBrack (X (y, μ) + X (shiftSite4D y μ, ν))
            (X (shiftSite4D y ν, μ) + X (y, ν))) ≤ 8 * M₀ ^ 2 := by
          calc frobNorm (lieBrack _ _)
              ≤ 2 * (frobNorm (X (y, μ) + X (shiftSite4D y μ, ν)) *
                  frobNorm (X (shiftSite4D y ν, μ) + X (y, ν))) := frobNorm_lieBrack_le _ _
            _ ≤ 2 * ((2 * M₀) * (2 * M₀)) := mul_le_mul_of_nonneg_left
                (mul_le_mul hs1 hs2 (frobNorm_nonneg _) (by positivity)) (by norm_num)
            _ = 8 * M₀ ^ 2 := by ring
        have t1 := frobNorm_sub_le
          (lieBrack (X (y, μ)) (X (shiftSite4D y μ, ν)) +
            lieBrack (X (shiftSite4D y ν, μ)) (X (y, ν)))
          (lieBrack (X (y, μ) + X (shiftSite4D y μ, ν)) (X (shiftSite4D y ν, μ) + X (y, ν)))
        have t2 := frobNorm_add_le
          (lieBrack (X (y, μ)) (X (shiftSite4D y μ, ν)))
          (lieBrack (X (shiftSite4D y ν, μ)) (X (y, ν)))
        linarith
      have haB_le : frobNorm (a • B) ≤ 6 * a * M₀ ^ 2 := by
        rw [frobNorm_smul, ha_abs]
        calc a * frobNorm B ≤ a * (6 * M₀ ^ 2) := mul_le_mul_of_nonneg_left hB_le ha.le
          _ = 6 * a * M₀ ^ 2 := by ring
      have hU_le : frobNorm U ≤ a * M₁ := hlin_bdd f
      have hlat_eq : latCurv4D a X y μ ν = U + a • B := rfl
      rw [hlat_eq]
      have htri_hi := frobNorm_add_le U (a • B)
      have htri_lo : frobNorm U - frobNorm (a • B) ≤ frobNorm (U + a • B) := by
        have hs := frobNorm_add_le (U + a • B) (-(a • B))
        rw [add_neg_cancel_right, frobNorm_neg] at hs
        linarith
      have hdiff_abs : |frobNorm (U + a • B) - frobNorm U| ≤ frobNorm (a • B) := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      have hsum_le : frobNorm (U + a • B) + frobNorm U ≤ 2 * (a * M₁) + 6 * a * M₀ ^ 2 := by
        linarith
      have hsq_id : frobNorm (U + a • B) ^ 2 - frobNorm U ^ 2 =
          (frobNorm (U + a • B) - frobNorm U) * (frobNorm (U + a • B) + frobNorm U) := by ring
      rw [hsq_id, abs_mul,
        abs_of_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))]
      calc |frobNorm (U + a • B) - frobNorm U| * (frobNorm (U + a • B) + frobNorm U)
          ≤ (6 * a * M₀ ^ 2) * (2 * (a * M₁) + 6 * a * M₀ ^ 2) :=
            mul_le_mul (hdiff_abs.trans haB_le) hsum_le
              (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (by positivity)
        _ = 12 * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) * a ^ 2 := by ring
    have hcoeff_pos : 0 < 1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2) := by positivity
    have hrew_q : Q_lat - Q_lin =
        (1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2)) *
          ∑ f : CubeFace4D,
            (frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 -
              frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2) := by
      dsimp only [Q_lat, Q_lin]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrew_q, abs_mul, abs_of_pos hcoeff_pos]
    have hsum_abs :
        |∑ f : CubeFace4D,
            (frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 -
              frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2)| ≤
          24 * (12 * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) * a ^ 2) := by
      calc |∑ f : CubeFace4D, _|
          ≤ ∑ f : CubeFace4D,
              |frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 -
                frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _f : CubeFace4D, (12 * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) * a ^ 2) :=
            Finset.sum_le_sum fun f _ ↦ hbch_face f
        _ = 24 * (12 * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) * a ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
            norm_num
    calc (1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2)) * |∑ f : CubeFace4D, _|
        ≤ (1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2)) *
            (24 * (12 * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) * a ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_abs hcoeff_pos.le
      _ = (6 / ((L.repDim : ℝ) * killingRatio L)) * M₀ ^ 2 * (M₁ + 3 * M₀ ^ 2) := by
          field_simp [ha.ne', hd_pos.ne', hcR_pos.ne']
          ring

/-! ## Part 9 (`UCPB5`): Quantitative `SU(2)` / `SU(3)` Benchmarks & Rare-Spike `L^4` vs. `L^∞`
Two-Sided Foils -/

/-- **UCPB5 (`color_scaling_and_rare_spike_L4_vs_Linf_foils`):**
    1. Exact `SU(2)` fundamental (`d = 2, c_R = 4, N_g = 3`) pins:
       `cAFCube 2 4 3 = 9 / 7744` and `cAFCubeUrsell4Const 2 4 3 = 81 / 239878144`;
    2. Opposite `N_g` scaling of raw cumulant vs. dimensionless kurtosis ratio:
       `cAFCubeUrsell4Const 2 4 3 < cAFCubeUrsell4Const 2 4 8`, whereas
       `shortDistanceSquareVertexRatio 8 = 3 / 32 < shortDistanceSquareVertexRatio 3 = 1 / 4`;
    3. `4 < 44 / π²` (`π < 3.15`), witnessing why `π² < 11`;
    4. Quantitative rare-spike contrast (`Z_spike m = 16 ^ m`, `p_rare m = (16 ^ (5 * m))⁻¹`):
       the global `L^∞` spike `16 ^ m` diverges to `+∞` as `m → ∞` (blocking global `L^∞`
       `UCFC3a`), whereas the `L^4` fourth moment `p_rare m * (16 ^ m) ^ 4 = (16 ^ m)⁻¹` tends to
       `0` as `m → ∞`! -/
theorem color_scaling_and_rare_spike_L4_vs_Linf_foils :
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 ∧
    cAFCubeUrsell4Const 2 4 3 < cAFCubeUrsell4Const 2 4 8 ∧
    shortDistanceSquareVertexRatio 8 = 3 / 32 ∧
    shortDistanceSquareVertexRatio 3 = 1 / 4 ∧
    shortDistanceSquareVertexRatio 8 < shortDistanceSquareVertexRatio 3 ∧
    (4 : ℝ) < 44 / Real.pi ^ 2 ∧
    Tendsto (fun m : ℕ ↦ (16 : ℝ) ^ m) atTop atTop ∧
    Tendsto (fun m : ℕ ↦ ((16 : ℝ) ^ (5 * m))⁻¹ * ((16 : ℝ) ^ m) ^ 4) atTop (𝓝 0) := by
  have hc2 : cAFCube 2 4 3 = 9 / 7744 := by unfold cAFCube; norm_num
  have hc4 : cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 := by
    unfold cAFCubeUrsell4Const; norm_num
  have hc_lt : cAFCubeUrsell4Const 2 4 3 < cAFCubeUrsell4Const 2 4 8 := by
    unfold cAFCubeUrsell4Const; norm_num
  have hs8 : shortDistanceSquareVertexRatio 8 = 3 / 32 := by
    unfold shortDistanceSquareVertexRatio; norm_num
  have hs3 : shortDistanceSquareVertexRatio 3 = 1 / 4 := by
    unfold shortDistanceSquareVertexRatio; norm_num
  have hs_lt : shortDistanceSquareVertexRatio 8 < shortDistanceSquareVertexRatio 3 := by
    rw [hs8, hs3]; norm_num
  have hpi_lt : (4 : ℝ) < 44 / Real.pi ^ 2 := by
    have hp1 : Real.pi < 3.15 := Real.pi_lt_d2
    have hp2 : Real.pi ^ 2 < 11 := by
      have hsq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hp1 Real.pi_pos.le (by decide : 2 ≠ 0)
      linarith [show (3.15 : ℝ) ^ 2 < 11 by norm_num]
    rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith
  have hdiv : Tendsto (fun m : ℕ ↦ (16 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)
  have hzero : Tendsto (fun m : ℕ ↦ ((16 : ℝ) ^ (5 * m))⁻¹ * ((16 : ℝ) ^ m) ^ 4)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((16 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine hinv.congr fun m ↦ ?_
    rw [inv_pow]
    have h16 : (16 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have h5 : (16 : ℝ) ^ (5 * m) = ((16 : ℝ) ^ m) ^ 5 := by
      rw [mul_comm 5 m, pow_mul]
    rw [h5]
    field_simp [h16]
  exact ⟨hc2, hc4, hc_lt, hs8, hs3, hs_lt, hpi_lt, hdiv, hzero⟩

/-- Home-export witness bundling the key Stage-3 definitions by `rfl`. -/
theorem stage3_curved_pyramid_and_box_cumulant_home_exports :
    cAFCubeUrsell4Const 2 4 3 = 1728 * (3 : ℝ) / (14641 * (2 : ℝ) ^ 4 * (4 : ℝ) ^ 8) ∧
    (∀ z : Spacetime4, ∀ a b : Fin 6,
      freeGluonCurvMat z a b =
        freeGluonCurvCov z (planePair4D a).1 (planePair4D a).2
          (planePair4D b).1 (planePair4D b).2) :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

end

end Aperanton.UVCurvedPyramidAndBoxCumulant4D
