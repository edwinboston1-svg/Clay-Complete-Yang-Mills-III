/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeBaseTowerClassLayer3BReduction4D
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
import Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

/-!
# Mean-Subtracted Tuned Layer-3B Tower, Unitary Stress Majorant, Sub-Weibull Annulus MGF, and Welds

Staked strictly prior to authoring in STDLIB/build/aperanton/swarm_layer3_20261208/STAKES.md
Section 1 (2026-12-08), backed by C micro-PoC verification in micro/poc1.out.

## Main declarations

1. Recursive binomial plaquette-word subtraction and tuned tower inhabitation:
   - `plaqMean4D`, `plaqItemMean4D`, `wickWordExpansion`, `wickTailExpansion`,
     `wickProperSubList`, `meanSubtractedTunedTower4D`,
   - `ymExpect4D_orientedPlaq_eq_plaqItemMean4D`, `plaqItemMean4D_actCellPlaqItem`,
   - `wickProperSubList_tunedValid_and_combo_eq`,
   - `meanSubtractedTunedTower4D_classLaws_and_cellRefl0`.
2. Unitary trace factorization of bilinear curvature, universal hypercube deficit majorants for
   pseudoscalar and stress-energy channels, and special unitary scaling dichotomy:
   - `curvBilinear_charPlaq_trace_and_deficit_le`,
   - `abs_plaqDual_and_plaqStress_le_plaqCubeDeficit`,
   - `sun_stress_moment_dichotomy_unscaled_vs_tuned`.
3. Multinomial factorial bound, all-order subtracted-word moments, and separated multi-site
   sub-Weibull annulus exponential moments in the linear-coupling window:
   - `multinomial_factorial_le_pow_mul_factorial_pow`,
   - `subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf`,
   - `sun_subtractedPlaqCombo_subWeibull_mgf_evenBox`,
   - `subtractedPlaqCombo_zero_beta_mgf_eq_one`.
4. Lattice-limit welds into primitive Layer-3B correlator routes and the ultraviolet-window
   correlator finish line:
   - `FreeBaseTowerClassLayer3BAtScheduleLimitHyp`,
   - `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`,
   - `primitiveAtLatticeLimit_of_freeBaseTowerClass`,
   - `clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B`.

Attribution: classical hyperoctahedral point-group selection rules, Cauchy-Schwarz and
arithmetic-geometric mean inequalities, and reflection-plane Gaussian domination carry W = 0.
GRADE AT ENTRY (2026-12-08, the desk; root 937).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the cubes with a class plaquette function,
the curvature renormalization towers (CurvatureRenormTower4D) and their plaquette words
(displacedPlaqCombo), the 24-face cell field plaqCubeCellField, the pseudoscalar and the
stress fields of the lattice curvature, the annulus conditional mean annulusCondCentred of a
word, root 846's free-base-tower reduction of the Layer-3B bundle, root 883's short-distance
bundle and the correlator finish line ClayCompleteCorrelatorYangMills4D.

WHAT IT PROVES.
(1) Section 1 (plaqMean4D, plaqItemMean4D, wickWordExpansion, wickTailExpansion,
    wickProperSubList, meanSubtractedTunedTower4D, ymExpect4D_orientedPlaq_eq_plaqItemMean4D,
    plaqItemMean4D_actCellPlaqItem, wickProperSubList_tunedValid_and_combo_eq,
    meanSubtractedTunedTower4D_classLaws_and_cellRefl0): THE MEAN-SUBTRACTED TUNED TOWER. For
    a continuous class function with s(u^-1) = s(u), Wilson's mean of every oriented plaquette
    is the plaquette mean, unchanged by the signed permutations of the cell. The word of the
    tower is the sum over the 384 signed permutations of the product of the plaquette values
    minus their means, minus 384 times the product of the negated means. Under polynomial
    bounds of beta_G, z_diag, z_off in the inverse spacing and a limit of z_tr, the tower has
    polynomially bounded multipliers, is reflection wired, and its words are covariant under
    the cell reflection.
(2) Section 2 (curvBilinear_charPlaq_trace_and_deficit_le,
    abs_plaqDual_and_plaqStress_le_plaqCubeDeficit,
    sun_stress_moment_dichotomy_unscaled_vs_tuned): for the character of a unitary
    representation, the bilinear curvature is a trace and is at most twice the sum of the two
    deficits; the pseudoscalar field is at most 2 (1 - cell field) and the stress field at
    most 3 (1 - cell field) in absolute value. For SU(N_c) on a cube of side 2 n, n >= 2,
    beta > 0: the k-th absolute moment of the stress field is at most
    e^(25 N_c^2) (3 / (N_c beta))^k k!, and that of z_s beta times the stress field at most
    e^(25 N_c^2) (3 |z_s| / N_c)^k k!.
(3) Section 3 (multinomial_factorial_le_pow_mul_factorial_pow,
    subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf,
    sun_subtractedPlaqCombo_subWeibull_mgf_evenBox, subtractedPlaqCombo_zero_beta_mgf_eq_one):
    (k q)! <= k^(k q) (q!)^k. FROM the one-plaquette bound
    E[exp(theta beta (s 1 - s(U_p)))] <= C_exp at every plaquette: the q-th absolute moment of
    the mean-subtracted word of length k is at most
    2 C_exp (384 k^k / (theta beta)^k)^q (q!)^k, that of its annulus conditional mean the same
    with 768; and in the window (2 n)^k 768 k^k R^(4k) <= c_w (theta beta)^k, for n sites: an
    event whose complement weighs 0 and functions Y_i >= 0 on it with
    |annulus mean at the site i| <= c_w R^(-4k) Y_i^k and the mean of exp(sum Y_i) on the
    event at most (2 + 4 C_exp)^n. For SU(N_c) on the even cubes the same with no hypothesis.
    At the coupling 0 and R >= the word's radius + 4 the annulus mean is 0.
(4) Section 4 (FreeBaseTowerClassLayer3BAtScheduleLimitHyp,
    FreeBaseTowerClassLayer3BAtLatticeLimitHyp, primitiveAtLatticeLimit_of_freeBaseTowerClass,
    clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B): the thirteen
    dynamical clauses that root 846 leaves (its 6 to 9, 13, 39 to 46), packaged at every
    lattice limit of a two-loop schedule for SOME base tower and exponent map; from that
    statement the library's primitive Layer-3B statement; and from the step row of (UNB),
    root 883's short-distance bundle on the last cold schedule and that statement:
    ClayCompleteCorrelatorYangMills4D.

HOW IT MEETS THE OTHER ROOTS. Layer 3B of the finish line: root 846 reduced its bundle to
thirteen dynamical clauses on a free base tower; this module names them as one statement,
gives a tower for it (products of mean-subtracted plaquette values, whose one-point terms
vanish) with its class laws, and its annulus moments in the window R^4 of the order beta.

ITS STRENGTH. The weld of Section 4 takes three hypotheses: the step row of (UNB), the
short-distance bundle CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp on the last cold schedule,
and FreeBaseTowerClassLayer3BAtLatticeLimitHyp. The thirteen clauses are asked of some tower:
the module proves the class laws and the moments of the mean-subtracted tower, and the
thirteen clauses for it are asked. The moments of Section 3 are in the window
(2 n)^k 768 k^k R^(4k) <= c_w (theta beta)^k: radii with R^4 of the order beta at most.

THE DOMAIN OF ITS THEOREMS. Sections 1 and 3: every compact second countable Hausdorff group
with its Haar measure, continuous class functions with s(u^-1) = s(u) (in Section 3 with
|s| <= s 1), every cube; the SU(N_c) statements on cubes of side 2 n, n >= 2, beta > 0.
Section 2: characters of unitary representations of dimension at least 1. Section 4: simply
connected compact connected simple Lie groups with faithful carriers, a positive confinement
scale, a nonzero base side.

THE CONTROL WORKS: the false claim (the stress field is at most 0 times (1 - cell field) in
absolute value; the module proves the bound with the factor 3) is rejected with a type
mismatch at the claim, LEAN_RC=1.

Every one of the twenty-one names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

noncomputable section

/-! ## Section 1. Recursive Binomial Plaquette-Word Subtraction and `meanSubtractedTunedTower4D` -/

/-- Single-plaquette Haar-Wilson expectation of `s (orientedPlaqHolonomy4D U 0 0 1)` on
    `cube4 M`. -/
def plaqMean4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] : ℝ :=
  ymExpect4D G s β (cube4 M)
    (fun U ↦ s (orientedPlaqHolonomy4D U (0 : Site4D (cube4 M)) 0 1))

/-- Single-item Haar-Wilson expectation assigned to a displaced plaquette item `(δ, μ, ν)`:
    equals `s 1` on degenerate diagonal planes `μ = ν` and `plaqMean4D s β M` when `μ ≠ ν`. -/
def plaqItemMean4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M]
    (it : (Fin 4 → ℤ) × Fin 4 × Fin 4) : ℝ :=
  if it.2.1 = it.2.2 then s 1 else plaqMean4D s β M

/-- Full binomial expansion of `∏_{it ∈ w} (s_item(it) - μ(it))` into `2 ^ w.length` weighted
    subwords `(c, u)`, with head `(1, w)`. -/
def wickWordExpansion (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ) :
    DisplacedPlaqMonomial4D → List (ℝ × DisplacedPlaqMonomial4D)
  | [] => [(1, [])]
  | it :: rest =>
      (wickWordExpansion μ rest).map (fun r ↦ (r.1, it :: r.2)) ++
        (wickWordExpansion μ rest).map (fun r ↦ (-μ it * r.1, r.2))

/-- Strict lower-degree tail of `wickWordExpansion μ w` (dropping the leading `(1, w)` term). -/
def wickTailExpansion (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (w : DisplacedPlaqMonomial4D) : List (ℝ × DisplacedPlaqMonomial4D) :=
  (wickWordExpansion μ w).tail

/-- Non-empty proper subword counterterm list (`1 ≤ u.length < w.length`) canceling all
    lower-dimension operator admixtures of `w`. -/
def wickProperSubList (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (w : DisplacedPlaqMonomial4D) : List (ℝ × DisplacedPlaqMonomial4D) :=
  (wickTailExpansion μ w).filter (fun r ↦ !r.2.isEmpty)

/-- Mean-subtracted, `β_m`-stress-scaled specialization of `tunedHypercubicReflWiredTower4D`
    using `wickProperSubList (plaqItemMean4D s (β_G m) (M_lat m))` on every plaquette word `w`. -/
def meanSubtractedTunedTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (M_lat : ℕ → ℕ) [∀ m, NeZero (M_lat m)]
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr
    (fun w m ↦ wickProperSubList (plaqItemMean4D s (β_G m) (M_lat m)) w)
    ha_pos hβ_pos hzd_pos hzo_pos

private lemma orientedPlaq_self_mstw {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (μ : Fin 4) :
    orientedPlaqHolonomy4D U y μ μ = 1 := by
  unfold orientedPlaqHolonomy4D
  group

private lemma orientedPlaq_swap_mstw {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (μ ν : Fin 4) :
    orientedPlaqHolonomy4D U y ν μ = (orientedPlaqHolonomy4D U y μ ν)⁻¹ := by
  unfold orientedPlaqHolonomy4D
  group

private lemma orientedPlaq_shift_mstw {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [MeasurableSpace G]
    (U : Link4D N → G) (x v : Site4D N) (a b : Fin 4) :
    orientedPlaqHolonomy4D (shiftConfig v U) (x + v) a b =
      orientedPlaqHolonomy4D U x a b := by
  have hsh : ∀ μ : Fin 4, shiftSite4D (x + v) μ = shiftSite4D x μ + v := fun μ ↦ by
    ext ν; unfold shiftSite4D
    by_cases hν : ν = μ
    · subst hν; simp only [Function.update_self, Pi.add_apply]; ring
    · simp only [Function.update_of_ne hν, Pi.add_apply]
  unfold orientedPlaqHolonomy4D
  simp_rw [hsh, shiftConfig_apply]

private lemma s_orientedPlaq_eq_cornerFalse_mstw {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (U : Link4D N → G) (y : Site4D N) (a b : Fin 4) :
    s (orientedPlaqHolonomy4D U y a b) =
      s (orientedCornerPlaq U y (fun _ ↦ false) a b) := by
  have hcs : cubeShiftSite y (fun _ : Fin 4 ↦ false) = y := by
    ext α; simp [cubeShiftSite]
  have hup : ∀ (u v : Fin 4),
      Function.update (Function.update (fun _ : Fin 4 ↦ false) u false) v false =
        (fun _ : Fin 4 ↦ false) := fun u v ↦ by
    ext α; by_cases h1 : α = v
    · subst h1; simp
    · by_cases h2 : α = u
      · subst h2; simp [h1]
      · simp [h1]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hc := s_orientedCornerPlaq_eq_plaquetteHolonomy4D s hs_conj U y (fun _ ↦ false) hab
    rw [hup a b, hcs] at hc
    exact hc.symm
  · rw [orientedPlaq_self_mstw, orientedCornerPlaq_self]
  · rw [orientedPlaq_swap_mstw, hs_inv, orientedCornerPlaq_swap, hs_inv]
    have hc := s_orientedCornerPlaq_eq_plaquetteHolonomy4D s hs_conj U y (fun _ ↦ false) hba
    rw [hup b a, hcs] at hc
    exact hc.symm

private lemma exists_orientedPlaq_plaquette4D_mstw {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (y : Site4D N) {a b : Fin 4} (hab : a ≠ b) :
    ∃ p : Plaquette4D N, ∀ U : Link4D N → G,
      s (orientedPlaqHolonomy4D U y a b) = s (plaquetteHolonomy4D U p) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨(y, ⟨(a, b), hlt⟩), fun _ ↦ rfl⟩
  · refine ⟨(y, ⟨(b, a), hgt⟩), fun U ↦ ?_⟩
    rw [orientedPlaq_swap_mstw, hs_inv]
    rfl

private lemma continuous_s_orientedPlaq_mstw {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (y : Site4D N) (a b : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ s (orientedPlaqHolonomy4D U y a b)) := by
  unfold orientedPlaqHolonomy4D
  exact hs.comp
    ((((continuous_apply (y, a)).mul (continuous_apply (shiftSite4D y a, b))).mul
      (continuous_apply (shiftSite4D y b, a)).inv).mul (continuous_apply (y, b)).inv)

private lemma exists_perm_zero_one_mstw {μ ν : Fin 4} (hne : μ ≠ ν) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = μ ∧ σ 1 = ν := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have hτ0 : τ₁ 0 = μ := Equiv.swap_apply_left 0 μ
  by_cases h1 : τ₁ 1 = ν
  · exact ⟨τ₁, hτ0, h1⟩
  · refine ⟨Equiv.swap (τ₁ 1) ν * τ₁, ?_, ?_⟩
    · change Equiv.swap (τ₁ 1) ν (τ₁ 0) = μ
      rw [hτ0]
      have hne1 : μ ≠ τ₁ 1 := fun e ↦
        (by decide : (0 : Fin 4) ≠ 1) (τ₁.injective (hτ0.trans e))
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne
    · change Equiv.swap (τ₁ 1) ν (τ₁ 1) = ν
      exact Equiv.swap_apply_left (τ₁ 1) ν

/-- **`MSTW1a` (`ymExpect4D_orientedPlaq_eq_plaqItemMean4D`).**
    Shift and hyperoctahedral plane-transitivity invariance of single-plaquette expectations on
    `cube4 M`: for every displacement `δ`, site `y`, and axis pair `(μ, ν)`, the Haar-Wilson
    expectation of `s (orientedPlaqHolonomy4D U y μ ν)` equals `plaqItemMean4D s β M (δ, μ, ν)`. -/
theorem ymExpect4D_orientedPlaq_eq_plaqItemMean4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (M : ℕ) [NeZero M]
    (δ : Fin 4 → ℤ) (y : Site4D (cube4 M)) (μ ν : Fin 4) :
    ymExpect4D G s β (cube4 M) (fun U ↦ s (orientedPlaqHolonomy4D U y μ ν)) =
      plaqItemMean4D s β M (δ, μ, ν) := by
  unfold plaqItemMean4D
  dsimp only
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte, orientedPlaq_self_mstw]
    exact ymExpect4D_const G hs β (cube4 M) (s 1)
  · simp only [hμν, ↓reduceIte]
    have hshift : ymExpect4D G s β (cube4 M) (fun U ↦ s (orientedPlaqHolonomy4D U y μ ν)) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ s (orientedPlaqHolonomy4D U (0 : Site4D (cube4 M)) μ ν)) := by
      rw [← ymExpect4D_shiftConfig (G := G) (N := cube4 M) s β y
        (fun U ↦ s (orientedPlaqHolonomy4D U y μ ν))]
      congr 1; funext U
      have ha := orientedPlaq_shift_mstw U 0 y μ ν
      rw [zero_add] at ha
      rw [ha]
    rw [hshift]
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one_mstw hμν
    let g : SignedPerm4 := ofPerm σ
    have hact := ymExpect4D_actConfIso G g hs_conj hs_inv β
      (fun U : Link4D (cube4 M) → G ↦
        s (orientedCornerPlaq U (0 : Site4D (cube4 M)) (fun _ ↦ false) 0 1))
    have hpt1 : (fun U : Link4D (cube4 M) → G ↦
        s (orientedPlaqHolonomy4D U (0 : Site4D (cube4 M)) μ ν)) =
        fun U ↦ s (orientedCornerPlaq U 0 (fun _ ↦ false) μ ν) :=
      funext fun U ↦ s_orientedPlaq_eq_cornerFalse_mstw s hs_conj hs_inv U 0 μ ν
    have hpt0 : (fun U : Link4D (cube4 M) → G ↦
        s (orientedPlaqHolonomy4D U (0 : Site4D (cube4 M)) 0 1)) =
        fun U ↦ s (orientedCornerPlaq U 0 (fun _ ↦ false) 0 1) :=
      funext fun U ↦ s_orientedPlaq_eq_cornerFalse_mstw s hs_conj hs_inv U 0 0 1
    have hpt_g : (fun U : Link4D (cube4 M) → G ↦
        s (orientedCornerPlaq (actConfIso G g U) 0 (fun _ ↦ false) 0 1)) =
        fun U ↦ s (orientedCornerPlaq U 0 (fun _ ↦ false) μ ν) := by
      funext U
      change s (orientedCornerPlaq (actConf g (cube4Compat M g) U)
        (actCell g (cube4Compat M g) 0) (actCorner g (fun _ ↦ false)) 0 1) = _
      rw [orientedCornerPlaq_actConf]
      have hneg0 : g.neg 0 = false := rfl
      have hneg1 : g.neg 1 = false := rfl
      have hp0 : g.perm 0 = μ := hσ0
      have hp1 : g.perm 1 = ν := hσ1
      simp only [hneg0, hneg1, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, hp0, hp1]
    unfold plaqMean4D
    rw [hpt1, hpt0, ← hpt_g]
    exact hact

/-- **`MSTW1b` (`plaqItemMean4D_actCellPlaqItem`).**
    Invariance of `plaqItemMean4D` across all 384 hyperoctahedral transformations `SignedPerm4`. -/
theorem plaqItemMean4D_actCellPlaqItem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M]
    (g : SignedPerm4) (it : (Fin 4 → ℤ) × Fin 4 × Fin 4) :
    plaqItemMean4D s β M (actCellPlaqItem g it) = plaqItemMean4D s β M it := by
  rcases it with ⟨δ, μ, ν⟩
  unfold plaqItemMean4D actCellPlaqItem
  dsimp only
  have heq : (g.perm⁻¹ μ = g.perm⁻¹ ν) ↔ (μ = ν) := g.perm⁻¹.injective.eq_iff
  simp only [heq]

private lemma wickWordExpansion_head_tail (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (w : DisplacedPlaqMonomial4D) :
    wickWordExpansion μ w = (1, w) :: wickTailExpansion μ w := by
  unfold wickTailExpansion
  induction w with
  | nil => rfl
  | cons it rest ih =>
      simp only [wickWordExpansion]
      rw [ih]
      rfl

private lemma wickWordExpansion_len_and_rad (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (w : DisplacedPlaqMonomial4D) :
    ∀ r ∈ wickWordExpansion μ w,
      r.2.length ≤ w.length ∧ plaqWordRadius r.2 ≤ plaqWordRadius w := by
  induction w with
  | nil =>
      intro r hr
      simp only [wickWordExpansion, List.mem_singleton] at hr
      subst hr
      exact ⟨le_rfl, le_rfl⟩
  | cons it rest ih =>
      intro r hr
      simp only [wickWordExpansion, List.mem_append, List.mem_map] at hr
      rcases hr with ⟨r₀, hr₀, rfl⟩ | ⟨r₀, hr₀, rfl⟩
      · obtain ⟨hl, hrad⟩ := ih r₀ hr₀
        refine ⟨Nat.succ_le_succ hl, ?_⟩
        rcases it with ⟨δ, a, b⟩
        change max ((∑ α : Fin 4, (δ α).natAbs) + 1) (plaqWordRadius r₀.2) ≤
          max ((∑ α : Fin 4, (δ α).natAbs) + 1) (plaqWordRadius rest)
        exact max_le (le_max_left _ _) (hrad.trans (le_max_right _ _))
      · obtain ⟨hl, hrad⟩ := ih r₀ hr₀
        refine ⟨hl.trans (Nat.le_succ _), ?_⟩
        rcases it with ⟨δ, a, b⟩
        exact hrad.trans (le_max_right ((∑ α : Fin 4, (δ α).natAbs) + 1) (plaqWordRadius rest))

private lemma wickWordExpansion_abs_sum_le (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (w : DisplacedPlaqMonomial4D) (hμ : ∀ it ∈ w, |μ it| ≤ B) :
    (((wickWordExpansion μ w).map fun r ↦ |r.1|).sum) ≤ (1 + B) ^ w.length := by
  induction w with
  | nil => simp [wickWordExpansion]
  | cons it rest ih =>
      simp only [wickWordExpansion, List.map_append, List.sum_append, List.map_map,
        List.length_cons]
      have h1 : (((wickWordExpansion μ rest).map (fun r ↦ |r.1|) ).sum) ≤
          (1 + B) ^ rest.length :=
        ih fun x hx ↦ hμ x (List.mem_cons_of_mem it hx)
      have hmap1 : ((wickWordExpansion μ rest).map
          ((fun r : ℝ × DisplacedPlaqMonomial4D ↦ |r.1|) ∘ fun r ↦ (r.1, it :: r.2))) =
          (wickWordExpansion μ rest).map (fun r ↦ |r.1|) := rfl
      have hmul_sum : ∀ l : List (ℝ × DisplacedPlaqMonomial4D),
          ((l.map ((fun r : ℝ × DisplacedPlaqMonomial4D ↦ |r.1|) ∘
            fun r ↦ (-μ it * r.1, r.2))).sum) =
          |μ it| * ((l.map fun r ↦ |r.1|).sum) := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ihq =>
            simp only [List.map_cons, Function.comp_apply, abs_mul, abs_neg, List.sum_cons, ihq]
            ring
      rw [hmap1, hmul_sum]
      have hit_bd : |μ it| ≤ B := hμ it List.mem_cons_self
      have hsum_nn : 0 ≤ (((wickWordExpansion μ rest).map fun r ↦ |r.1|).sum) := by
        clear h1 ih hmap1 hmul_sum
        induction (wickWordExpansion μ rest) with
        | nil => simp
        | cons q qs ihq => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg q.1]
      have hm1 := mul_le_mul hit_bd h1 hsum_nn hB_nn
      rw [pow_succ']
      linarith

private lemma wickWordExpansion_eval_orbit {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (g : SignedPerm4) (w : DisplacedPlaqMonomial4D) (x : Site4D N) (U : Link4D N → G) :
    (((wickWordExpansion μ w).map fun r ↦
        r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U).sum) =
      (w.map fun it ↦
        s (orientedPlaqHolonomy4D U (x + idxSite N (actCellPlaqItem g it).1)
            (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ it).prod := by
  induction w with
  | nil => simp [wickWordExpansion, actCellPlaqWord, displacedPlaqMonomial]
  | cons it rest ih =>
      simp only [wickWordExpansion, List.map_append, List.sum_append, List.map_map,
        List.map_cons, List.prod_cons]
      set v_it : ℝ := s (orientedPlaqHolonomy4D U (x + idxSite N (actCellPlaqItem g it).1)
        (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2)
      have hleft : ∀ l : List (ℝ × DisplacedPlaqMonomial4D),
          ((l.map ((fun r : ℝ × DisplacedPlaqMonomial4D ↦
              r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U) ∘
            fun r ↦ (r.1, it :: r.2))).sum) =
          v_it * ((l.map fun r ↦
            r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U).sum) := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ihq =>
            simp only [List.map_cons, Function.comp_apply, actCellPlaqWord,
              displacedPlaqMonomial, List.prod_cons, List.sum_cons] at ihq ⊢
            dsimp only [v_it] at ihq ⊢
            linarith
      have hright : ∀ l : List (ℝ × DisplacedPlaqMonomial4D),
          ((l.map ((fun r : ℝ × DisplacedPlaqMonomial4D ↦
              r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U) ∘
            fun r ↦ (-μ it * r.1, r.2))).sum) =
          (-μ it) * ((l.map fun r ↦
            r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U).sum) := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ihq =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, ihq]
            ring
      rw [hleft, hright, ih]
      ring

private lemma wickTailExpansion_empty_sum (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ) :
    ∀ {w : DisplacedPlaqMonomial4D}, 1 ≤ w.length →
      ((((wickTailExpansion μ w).filter (fun r ↦ r.2.isEmpty)).map fun r ↦ r.1).sum) =
        (w.map fun it ↦ -μ it).prod
  | [], h => absurd h (by decide)
  | [it], _ => by
      simp [wickTailExpansion, wickWordExpansion]
  | it :: it₂ :: rest, _ => by
      have hrest : 1 ≤ (it₂ :: rest).length := by simp
      have ih := wickTailExpansion_empty_sum μ hrest
      have hwt := wickWordExpansion_head_tail μ (it₂ :: rest)
      have htail_eq : wickTailExpansion μ (it :: it₂ :: rest) =
          ((wickTailExpansion μ (it₂ :: rest)).map fun r ↦ (r.1, it :: r.2)) ++
            ((wickWordExpansion μ (it₂ :: rest)).map fun r ↦ (-μ it * r.1, r.2)) := by
        have hmap1 : ((wickWordExpansion μ (it₂ :: rest)).map fun r ↦ (r.1, it :: r.2)) =
            (1, it :: it₂ :: rest) ::
              ((wickTailExpansion μ (it₂ :: rest)).map fun r ↦ (r.1, it :: r.2)) := by
          rw [hwt]; rfl
        change (((wickWordExpansion μ (it₂ :: rest)).map fun r ↦ (r.1, it :: r.2)) ++
          ((wickWordExpansion μ (it₂ :: rest)).map fun r ↦ (-μ it * r.1, r.2))).tail = _
        rw [hmap1, List.cons_append, List.tail_cons]
      rw [htail_eq, List.filter_append, List.map_append, List.sum_append]
      have hleft0 : (((wickTailExpansion μ (it₂ :: rest)).map fun r ↦ (r.1, it :: r.2)).filter
          fun r ↦ r.2.isEmpty) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
        simp
      rw [hleft0, List.map_nil, List.sum_nil, zero_add]
      rw [hwt, List.map_cons, List.filter_cons_of_neg (by simp)]
      have hflt : ∀ l : List (ℝ × DisplacedPlaqMonomial4D),
          ((((l.map fun r ↦ (-μ it * r.1, r.2)).filter fun r ↦ r.2.isEmpty).map
            fun r ↦ r.1).sum) =
          (-μ it) * (((l.filter fun r ↦ r.2.isEmpty).map fun r ↦ r.1).sum) := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ihq =>
            rw [List.map_cons]
            cases hq : q.2.isEmpty
            · simp only [List.filter, hq]
              exact ihq
            · simp only [List.filter, hq, List.map_cons, List.sum_cons]
              rw [ihq]
              ring
      rw [hflt, ih]
      simp [List.map_cons, List.prod_cons]

private lemma sum_filter_not_add_filter {α : Type*} (p : α → Bool) (f : α → ℝ) (l : List α) :
    (((l.filter fun x ↦ !p x).map f).sum) + (((l.filter p).map f).sum) =
      ((l.map f).sum) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      cases hx : p x <;> simp only [List.filter, hx, Bool.not_false, Bool.not_true,
        List.map_cons, List.sum_cons] <;> linarith

private lemma sum_abs_filter_le_mstw {α : Type*} (p : α → Bool) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (l : List α) :
    (((l.filter p).map f).sum) ≤ ((l.map f).sum) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      cases hx : p x
      · simp only [List.filter, hx, List.map_cons, List.sum_cons]; linarith [hf x]
      · simp only [List.filter, hx, List.map_cons, List.sum_cons]; linarith

private lemma card_signedPerm4_mstw : (Fintype.card SignedPerm4 : ℝ) = 384 := by
  have hc : Fintype.card SignedPerm4 = 384 := by
    rw [Fintype.card_congr
      { toFun := fun g : SignedPerm4 ↦ (g.perm, g.neg)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }]
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    decide
  rw [hc]
  norm_num

/-- **`MSTW1c` (`wickProperSubList_tunedValid_and_combo_eq`).**
    1. Every entry of `wickProperSubList μ w` passes `tunedPlaqSubValid w` identically;
    2. When `∀ it ∈ w, |μ it| ≤ B` (`0 ≤ B`), the absolute counterterm weight sum is bounded by
       `(1 + B) ^ w.length` (`q_s = 0` in `HasPolyBoundedRenormMultipliers4D`);
    3. For every non-empty word `w` (`1 ≤ w.length`), `displacedPlaqCombo` on any
       `tunedHypercubicReflWiredTower4D` instantiated with `wickProperSubList (μ_m)` equals the
       384-element `SignedPerm4` sum of pure fluctuation products `∏_{it ∈ w} (s_item - μ_m(it))`
       minus the configuration-independent constant `384 * ∏_{it ∈ w} (-μ_m(it))`. -/
theorem wickProperSubList_tunedValid_and_combo_eq
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (μ : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (w : DisplacedPlaqMonomial4D) :
    tunedPlaqSubValid w (wickProperSubList μ w) = wickProperSubList μ w ∧
    ((∀ it ∈ w, |μ it| ≤ B) →
      (((wickProperSubList μ w).map fun r ↦ |r.1|).sum) ≤ (1 + B) ^ w.length) ∧
    (1 ≤ w.length →
      ∀ (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
        (ha_pos : ∀ m : ℕ, 0 < a_lat m)
        (hβ_pos : ∀ m : ℕ, 0 < β_G m)
        (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
        (hzo_pos : ∀ m : ℕ, 0 < z_off m)
        (μ_seq : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
        (m : ℕ) (x : Site4D N) (U : Link4D N → G),
        displacedPlaqCombo s w
          ((tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr
            (fun u k ↦ wickProperSubList (μ_seq k) u)
            ha_pos hβ_pos hzd_pos hzo_pos).polyMix w m) x U =
          (∑ g : SignedPerm4,
            (w.map fun it ↦
              s (orientedPlaqHolonomy4D U (x + idxSite N (actCellPlaqItem g it).1)
                  (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) -
                μ_seq m it).prod) -
          384 * (w.map fun it ↦ -μ_seq m it).prod) := by
  have hvalid_fn : ∀ ν : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ,
      tunedPlaqSubValid w (wickProperSubList ν w) = wickProperSubList ν w := fun ν ↦ by
    unfold tunedPlaqSubValid
    rw [List.filter_eq_self]
    intro r hr
    have hmem_tail : r ∈ wickTailExpansion ν w := (List.mem_filter.mp hr).1
    have hmem_exp : r ∈ wickWordExpansion ν w := by
      rw [wickWordExpansion_head_tail ν w]
      exact List.mem_cons_of_mem _ hmem_tail
    exact decide_eq_true (wickWordExpansion_len_and_rad ν w r hmem_exp)
  refine ⟨hvalid_fn μ, fun hμ ↦ ?_, fun hw1 a_lat β_G z_diag z_off z_tr
      ha_pos hβ_pos hzd_pos hzo_pos μ_seq m x U ↦ ?_⟩
  · have h1 := sum_abs_filter_le_mstw (fun r : ℝ × DisplacedPlaqMonomial4D ↦ !r.2.isEmpty)
      (fun r ↦ |r.1|) (fun r ↦ abs_nonneg r.1) (wickTailExpansion μ w)
    have h2 : (((wickTailExpansion μ w).map fun r ↦ |r.1|).sum) ≤
        (((wickWordExpansion μ w).map fun r ↦ |r.1|).sum) := by
      rw [wickWordExpansion_head_tail μ w]
      simp only [List.map_cons, List.sum_cons]
      linarith [abs_nonneg (1 : ℝ)]
    exact h1.trans (h2.trans (wickWordExpansion_abs_sum_le μ hB_nn w hμ))
  · let H0 := hypercubicReflWiredTower4D a_lat ha_pos
    have hH0_combo : ∀ (u : DisplacedPlaqMonomial4D),
        displacedPlaqCombo s u (H0.polyMix u m) x U =
          ∑ g : SignedPerm4, displacedPlaqMonomial s (actCellPlaqWord g u) x U := by
      intro u
      unfold displacedPlaqCombo
      dsimp only [H0, hypercubicReflWiredTower4D]
      simp only [List.map_cons, List.map_map, Function.comp_def, one_mul, List.sum_cons,
        neg_one_mul, add_neg_cancel_left]
      rw [← Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
        (fun g ↦ displacedPlaqMonomial s (actCellPlaqWord g u) x U)]
    have horbit_list : ∀ l : List (ℝ × DisplacedPlaqMonomial4D),
        (((expandSignedPermPlaqList l).map fun q ↦
          q.1 * displacedPlaqMonomial s q.2 x U).sum) =
        ∑ g : SignedPerm4,
          ((l.map fun r ↦ r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U).sum) := by
      intro l
      induction l with
      | nil => simp [expandSignedPermPlaqList]
      | cons r rest ihr =>
          simp only [expandSignedPermPlaqList, List.map_append, List.sum_append,
            List.map_map, Function.comp_def, List.map_cons, List.sum_cons, ihr,
            Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
            (fun g ↦ r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U)]
    change displacedPlaqMonomial s w x U +
        (((H0.polyMix w m ++
          expandSignedPermPlaqList
            (tunedPlaqSubValid w (wickProperSubList (μ_seq m) w))).map
          fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U).sum) = _
    rw [hvalid_fn (μ_seq m), List.map_append, List.sum_append, ← add_assoc]
    change displacedPlaqCombo s w (H0.polyMix w m) x U + _ = _
    rw [hH0_combo w, horbit_list (wickProperSubList (μ_seq m) w), ← Finset.sum_add_distrib]
    have hper_g : ∀ g : SignedPerm4,
        displacedPlaqMonomial s (actCellPlaqWord g w) x U +
          (((wickProperSubList (μ_seq m) w).map fun r ↦
            r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U).sum) =
        (w.map fun it ↦
          s (orientedPlaqHolonomy4D U (x + idxSite N (actCellPlaqItem g it).1)
              (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ_seq m it).prod -
          (w.map fun it ↦ -μ_seq m it).prod := by
      intro g
      let f_g : ℝ × DisplacedPlaqMonomial4D → ℝ :=
        fun r ↦ r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U
      have hfull := wickWordExpansion_eval_orbit s (μ_seq m) g w x U
      rw [wickWordExpansion_head_tail (μ_seq m) w, List.map_cons, List.sum_cons, one_mul] at hfull
      have hsplit := sum_filter_not_add_filter
        (fun r : ℝ × DisplacedPlaqMonomial4D ↦ r.2.isEmpty) f_g
        (wickTailExpansion (μ_seq m) w)
      have hemp : ((((wickTailExpansion (μ_seq m) w).filter fun r ↦ r.2.isEmpty).map f_g).sum) =
          (w.map fun it ↦ -μ_seq m it).prod := by
        have hmap_eq : (((wickTailExpansion (μ_seq m) w).filter fun r ↦ r.2.isEmpty).map f_g) =
            (((wickTailExpansion (μ_seq m) w).filter fun r ↦ r.2.isEmpty).map fun r ↦ r.1) := by
          refine List.map_congr_left fun r hr ↦ ?_
          have he : r.2 = [] := List.isEmpty_iff.mp (List.mem_filter.mp hr).2
          dsimp only [f_g]
          rw [he]
          simp [actCellPlaqWord, displacedPlaqMonomial]
        rw [hmap_eq, wickTailExpansion_empty_sum (μ_seq m) hw1]
      unfold wickProperSubList
      linarith
    simp_rw [hper_g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_signedPerm4_mstw]

/-- **`MSTW1d` (`meanSubtractedTunedTower4D_classLaws_and_cellRefl0`).**
    Certifies with zero subtraction-growth hypotheses (`q_s = 0` unconditionally via compact-group
    plaquette boundedness `|plaqItemMean4D| ≤ s 1`) that `meanSubtractedTunedTower4D` inhabits
    Root 846's 3-law Free-Base-Tower Class (`HasPolyBoundedRenormMultipliers4D`,
    `IsReflWiredRenormPackage4D`, and `Tendsto Z_trace_mix atTop (𝓝 z_tr₀)`), preserving exact
    `cellRefl0` reflection invariance on every `displacedPlaqCombo`. -/
theorem meanSubtractedTunedTower4D_classLaws_and_cellRefl0
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_G z_diag z_off z_tr : ℕ → ℝ)
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |β_G m| ≤ C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hzo_poly : ∃ (C_o : ℝ) (q_o : ℕ), 0 ≤ C_o ∧ ∀ m : ℕ,
      |z_off m| ≤ C_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_o) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁)
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
        (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos) ∧
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁)
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
        (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
      canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    Tendsto
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
        (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos).Z_trace_mix
      atTop (𝓝 z_tr₀) ∧
    (∀ (w : DisplacedPlaqMonomial4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      displacedPlaqCombo L.carrier.wilsonPlaq w
        ((meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
          (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos).polyMix w m)
          (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqCombo L.carrier.wilsonPlaq w
          ((meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
            (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr
            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos).polyMix w m)
          x U) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hwp_eq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs1_eq : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) := by
    rw [hwp_eq, charPlaq_one_dim L.carrier.rep]
  have hs1_nn : 0 ≤ L.carrier.wilsonPlaq 1 := by
    rw [hs1_eq]; exact Nat.cast_nonneg _
  have habs_s : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 := fun u ↦ by
    rw [hs1_eq, hwp_eq]
    exact abs_charPlaq_le_dim G L.carrier.rep u
  have hitem_bd : ∀ (m : ℕ) (it : (Fin 4 → ℤ) × Fin 4 × Fin 4),
      |plaqItemMean4D L.carrier.wilsonPlaq (β_G m) (twoLoopTorusSide M₁ K m) it| ≤
        L.carrier.wilsonPlaq 1 := by
    intro m it
    unfold plaqItemMean4D
    by_cases h : it.2.1 = it.2.2
    · simp only [h, ↓reduceIte, abs_of_nonneg hs1_nn, le_rfl]
    · simp only [h, ↓reduceIte]
      unfold plaqMean4D
      exact abs_ymExpect4D_le G hs_cont (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
        (continuous_s_orientedPlaq_mstw hs_cont 0 0 1) (fun U ↦ habs_s _)
  refine tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L F_faith hℓ M₁ K
    β_G z_diag z_off z_tr
    (fun w m ↦ wickProperSubList
      (plaqItemMean4D L.carrier.wilsonPlaq (β_G m) (twoLoopTorusSide M₁ K m)) w)
    hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly hzd_poly hzo_poly (fun w ↦ ?_)
  refine ⟨(1 + L.carrier.wilsonPlaq 1) ^ w.length, 0, pow_nonneg (by linarith) _, fun m ↦ ?_⟩
  rw [pow_zero, mul_one]
  exact (wickProperSubList_tunedValid_and_combo_eq (N := cube4 2) L.carrier.wilsonPlaq
    (plaqItemMean4D L.carrier.wilsonPlaq (β_G m) (twoLoopTorusSide M₁ K m)) hs1_nn w).2.1
    (fun it _ ↦ hitem_bd m it)

/-! ## Section 2. Unitary Trace Factorization, Sharp Stress Majorant, and Special Unitary Scaling -/

/-- **`MSTW2a` (`curvBilinear_charPlaq_trace_and_deficit_le`).**
    For every continuous unitary representation `R : ContUnitaryRep G d` and every `A, B : G`:
    1. Exact matrix trace factorization:
       `curvBilinear (charPlaq G R) A B = (((R.ρ A).conjTranspose - R.ρ A) * (R.ρ B - 1)).trace.re`;
    2. Global chart-free linear plaquette-deficit bound:
       `|curvBilinear (charPlaq G R) A B|`
       `≤ 2 * (((d : ℝ) - charPlaq G R A) + ((d : ℝ) - charPlaq G R B))`. -/
theorem curvBilinear_charPlaq_trace_and_deficit_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (A B : G) :
    curvBilinear (charPlaq G R) A B =
      (((R.ρ A).conjTranspose - R.ρ A) * (R.ρ B - 1)).trace.re ∧
    |curvBilinear (charPlaq G R) A B| ≤
      2 * (((d : ℝ) - charPlaq G R A) + ((d : ℝ) - charPlaq G R B)) := by
  have htr_inv : ((R.ρ A).conjTranspose).trace.re = (R.ρ A).trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have htr_id : curvBilinear (charPlaq G R) A B =
      (((R.ρ A).conjTranspose - R.ρ A) * (R.ρ B - 1)).trace.re := by
    unfold curvBilinear charPlaq ContUnitaryRep.char
    simp only [R.ρ_mul, R.ρ_inv, mul_sub, mul_one, sub_mul, Matrix.trace_sub, Complex.sub_re,
      htr_inv, sub_self, sub_zero]
  refine ⟨htr_id, ?_⟩
  let X : Matrix (Fin d) (Fin d) ℂ := R.ρ A - 1
  let Y : Matrix (Fin d) (Fin d) ℂ := R.ρ B - 1
  have hdiffA : (R.ρ A).conjTranspose - R.ρ A = X.conjTranspose - X := by
    dsimp only [X]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    abel
  have hDA : 2 * ((d : ℝ) - charPlaq G R A) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (X i j) := by
    have h := two_deficit_eq R 1 A
    rw [inv_one, one_mul, R.ρ_one] at h
    exact h
  have hDB : 2 * ((d : ℝ) - charPlaq G R B) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Y i j) := by
    have h := two_deficit_eq R 1 B
    rw [inv_one, one_mul, R.ρ_one] at h
    exact h
  have hDA_swap : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (X j i) =
      2 * ((d : ℝ) - charPlaq G R A) := by
    rw [Finset.sum_comm, ← hDA]
  have hDB_swap : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Y j i) =
      2 * ((d : ℝ) - charPlaq G R B) := by
    rw [Finset.sum_comm, ← hDB]
  have htr_sum : (((R.ρ A).conjTranspose - R.ρ A) * (R.ρ B - 1)).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, ((star (X j i) - X i j) * Y j i).re := by
    change (((R.ρ A).conjTranspose - R.ρ A) * Y).trace.re = _
    rw [hdiffA]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
  have hentry : ∀ (u v w : ℂ),
      2 * |((star u - v) * w).re| ≤
        Complex.normSq u + Complex.normSq v + 2 * Complex.normSq w := by
    intro u v w
    rw [Complex.star_def]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    have hpos : -((u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im) +
          2 * (w.re * w.re + w.im * w.im)) ≤
        2 * ((u.re - v.re) * w.re - (-u.im - v.im) * w.im) ∧
        2 * ((u.re - v.re) * w.re - (-u.im - v.im) * w.im) ≤
        (u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im) +
          2 * (w.re * w.re + w.im * w.im) := by
      constructor
      · nlinarith [sq_nonneg (u.re - v.re + 2 * w.re), sq_nonneg (u.re + v.re),
          sq_nonneg (u.im + v.im + 2 * w.im), sq_nonneg (u.im - v.im)]
      · nlinarith [sq_nonneg (u.re - v.re - 2 * w.re), sq_nonneg (u.re + v.re),
          sq_nonneg (u.im + v.im - 2 * w.im), sq_nonneg (u.im - v.im)]
    have habs : |2 * ((u.re - v.re) * w.re - (-u.im - v.im) * w.im)| ≤
        (u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im) +
          2 * (w.re * w.re + w.im * w.im) := abs_le.mpr hpos
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    exact habs
  rw [htr_id, htr_sum]
  have h2sum : 2 * |∑ i : Fin d, ∑ j : Fin d, ((star (X j i) - X i j) * Y j i).re| ≤
      ∑ i : Fin d, ∑ j : Fin d,
        (Complex.normSq (X j i) + Complex.normSq (X i j) + 2 * Complex.normSq (Y j i)) := by
    calc 2 * |∑ i : Fin d, ∑ j : Fin d, ((star (X j i) - X i j) * Y j i).re|
        ≤ 2 * ∑ i : Fin d, ∑ j : Fin d, |((star (X j i) - X i j) * Y j i).re| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i : Fin d, ∑ j : Fin d, 2 * |((star (X j i) - X i j) * Y j i).re| := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            (Complex.normSq (X j i) + Complex.normSq (X i j) + 2 * Complex.normSq (Y j i)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry (X j i) (X i j) (Y j i)
  have hrhs : (∑ i : Fin d, ∑ j : Fin d,
        (Complex.normSq (X j i) + Complex.normSq (X i j) + 2 * Complex.normSq (Y j i))) =
      4 * (((d : ℝ) - charPlaq G R A) + ((d : ℝ) - charPlaq G R B)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hDA_swap, ← hDA, hDB_swap]
    ring
  linarith

private lemma fin4_cases_mstw (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-- **`MSTW2b` (`abs_plaqDual_and_plaqStress_le_plaqCubeDeficit`).**
    Sharp global 4-cube plaquette-deficit majorants for every `R : ContUnitaryRep G d` (`1 ≤ d`):
    1. `|plaqDualPseudoscalarField (charPlaq G R) x U|`
       `≤ 2 * (1 - plaqCubeCellField (charPlaq G R) x U)`;
    2. `|plaqStressTensorField (charPlaq G R) μ ν x U|`
       `≤ 3 * (1 - plaqCubeCellField (charPlaq G R) x U)`
       uniformly across all `μ, ν : Fin 4` (both diagonal `μ = ν` and off-diagonal `μ ≠ ν`). -/
theorem abs_plaqDual_and_plaqStress_le_plaqCubeDeficit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (hd1 : 1 ≤ d) (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    |plaqDualPseudoscalarField (charPlaq G R) x U| ≤
      2 * (1 - plaqCubeCellField (charPlaq G R) x U) ∧
    ∀ μ ν : Fin 4,
      |plaqStressTensorField (charPlaq G R) μ ν x U| ≤
        3 * (1 - plaqCubeCellField (charPlaq G R) x U) := by
  set s := charPlaq G R
  have hs1 : s 1 = (d : ℝ) := charPlaq_one_dim R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hs1_pos : 0 < s 1 := by rwa [hs1]
  have hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u := charPlaq_conj G R
  have hs_inv : ∀ u : G, s u⁻¹ = s u := charPlaq_inv G R
  have hs_le : ∀ u : G, s u ≤ s 1 := fun u ↦ (le_abs_self _).trans (by
    rw [hs1]; exact abs_charPlaq_le_dim G R u)
  let δp : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if a = b then 0 else 1 - cubePlanePlaqAvg s x U a b
  have hcard16 : (Fintype.card (Fin 4 → Bool) : ℝ) = 16 := by
    exact_mod_cast (by decide : Fintype.card (Fin 4 → Bool) = 16)
  have hcorner_sum : ∀ (a b : Fin 4), a ≠ b →
      (∑ ε : Fin 4 → Bool, ((d : ℝ) - s (orientedCornerPlaq U x ε a b))) =
        (16 * s 1) * δp a b := by
    intro a b hab
    dsimp only [δp]
    simp only [hab, ↓reduceIte]
    unfold cubePlanePlaqAvg
    simp only [hab, ↓reduceIte]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard16, ← hs1]
    have h16s : 16 * s 1 ≠ 0 := by positivity
    field_simp [h16s]
  have hδ_nn : ∀ a b : Fin 4, 0 ≤ δp a b := by
    intro a b
    by_cases hab : a = b
    · simp [δp, hab]
    · have hsum_nn : 0 ≤ ∑ ε : Fin 4 → Bool, ((d : ℝ) - s (orientedCornerPlaq U x ε a b)) :=
        Finset.sum_nonneg fun ε _ ↦ by rw [← hs1]; exact sub_nonneg.mpr (hs_le _)
      rw [hcorner_sum a b hab] at hsum_nn
      exact nonneg_of_mul_nonneg_right hsum_nn (by positivity)
  have hδ_diag : ∀ a : Fin 4, δp a a = 0 := fun a ↦ by simp [δp]
  have hδ_symm : ∀ a b : Fin 4, δp a b = δp b a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      have h1 := hcorner_sum a b hab
      have h2 := hcorner_sum b a hba
      have hsum_eq : (∑ ε : Fin 4 → Bool, ((d : ℝ) - s (orientedCornerPlaq U x ε a b))) =
          ∑ ε : Fin 4 → Bool, ((d : ℝ) - s (orientedCornerPlaq U x ε b a)) := by
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [orientedCornerPlaq_swap, hs_inv]
      rw [hsum_eq, h2] at h1
      exact mul_left_cancel₀ (by positivity : (16 * s 1) ≠ 0) h1.symm
  have hδ_tot : (∑ a : Fin 4, ∑ b : Fin 4, δp a b) = 12 * (1 - plaqCubeCellField s x U) := by
    have h12 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv x U
    have hrew : ∀ a b : Fin 4, δp a b = (if a = b then 0 else 1) - cubePlanePlaqAvg s x U a b := by
      intro a b
      by_cases h : a = b
      · subst h; simp [δp, cubePlanePlaqAvg]
      · simp [δp, h]
    simp_rw [hrew, Finset.sum_sub_distrib]
    have hc12 : (∑ a : Fin 4, ∑ b : Fin 4, (if a = b then (0 : ℝ) else 1)) = 12 := by
      norm_num [Fin.sum_univ_four]
    rw [hc12, h12]
    ring
  have hcb_pair : ∀ (a b c e : Fin 4), a ≠ b → c ≠ e →
      |∑ ε : Fin 4 → Bool,
        curvBilinear s (orientedCornerPlaq U x ε a b) (orientedCornerPlaq U x ε c e)| ≤
        (32 * s 1) * (δp a b + δp c e) := by
    intro a b c e hab hce
    calc |∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε a b) (orientedCornerPlaq U x ε c e)|
        ≤ ∑ ε : Fin 4 → Bool,
            |curvBilinear s (orientedCornerPlaq U x ε a b) (orientedCornerPlaq U x ε c e)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ε : Fin 4 → Bool,
            2 * (((d : ℝ) - s (orientedCornerPlaq U x ε a b)) +
              ((d : ℝ) - s (orientedCornerPlaq U x ε c e))) :=
          Finset.sum_le_sum fun ε _ ↦ (curvBilinear_charPlaq_trace_and_deficit_le R _ _).2
      _ = 2 * ((∑ ε : Fin 4 → Bool, ((d : ℝ) - s (orientedCornerPlaq U x ε a b))) +
            (∑ ε : Fin 4 → Bool, ((d : ℝ) - s (orientedCornerPlaq U x ε c e)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (32 * s 1) * (δp a b + δp c e) := by
          rw [hcorner_sum a b hab, hcorner_sum c e hce]
          ring
  refine ⟨?_, fun μ ν ↦ ?_⟩
  · -- Pseudoscalar `|0^{-+}| ≤ 2 * (1 - F_cube)`
    unfold plaqDualPseudoscalarField cornerDualDensity
    have hden : 0 < 96 * s 1 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hsplit : (∑ ε : Fin 4 → Bool,
        (curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3) -
          curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3) +
          curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2))) =
        (∑ ε : Fin 4 → Bool,
          curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3)) -
        (∑ ε : Fin 4 → Bool,
          curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3)) +
        (∑ ε : Fin 4 → Bool,
          curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit]
    have b1 := hcb_pair 0 1 2 3 (by decide) (by decide)
    have b2 := hcb_pair 0 2 1 3 (by decide) (by decide)
    have b3 := hcb_pair 0 3 1 2 (by decide) (by decide)
    have h6_eq : 2 * (δp 0 1 + δp 2 3 + δp 0 2 + δp 1 3 + δp 0 3 + δp 1 2) =
        ∑ a : Fin 4, ∑ b : Fin 4, δp a b := by
      simp only [Fin.sum_univ_four]
      have d00 : δp 0 0 = 0 := by simp [δp]
      have d11 : δp 1 1 = 0 := by simp [δp]
      have d22 : δp 2 2 = 0 := by simp [δp]
      have d33 : δp 3 3 = 0 := by simp [δp]
      rw [d00, d11, d22, d33, hδ_symm 1 0, hδ_symm 2 0, hδ_symm 3 0,
        hδ_symm 2 1, hδ_symm 3 1, hδ_symm 3 2]
      ring
    have habs_tri :
        |(∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3)) -
          (∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3)) +
          (∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2))| ≤
        |(∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3))| +
        |(∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3))| +
        |(∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2))| := by
      have t1 := abs_add_le
        ((∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3)) -
          (∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3)))
        (∑ ε : Fin 4 → Bool,
          curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2))
      have t2 := abs_sub
        (∑ ε : Fin 4 → Bool,
          curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3))
        (∑ ε : Fin 4 → Bool,
          curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3))
      linarith
    have hsum6 : δp 0 1 + δp 2 3 + δp 0 2 + δp 1 3 + δp 0 3 + δp 1 2 =
        6 * (1 - plaqCubeCellField s x U) := by linarith [h6_eq, hδ_tot]
    nlinarith [habs_tri, b1, b2, b3, hsum6, hs1_pos]
  · -- Stress tensor `|T_{μν}| ≤ 3 * (1 - F_cube)` for all `μ, ν : Fin 4`
    by_cases hμν : μ = ν
    · subst hμν
      unfold plaqStressTensorField
      simp only [↓reduceIte]
      rw [sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv x U]
      have hrow : (∑ α : Fin 4, cubePlanePlaqAvg s x U μ α) =
          3 - ∑ α : Fin 4, δp μ α := by
        have hrew : ∀ α : Fin 4, cubePlanePlaqAvg s x U μ α =
            (if μ = α then 0 else 1) - δp μ α := by
          intro α
          by_cases h : μ = α
          · subst h; simp [δp, cubePlanePlaqAvg]
          · simp [δp, h]
        simp_rw [hrew, Finset.sum_sub_distrib]
        have hc3 : (∑ α : Fin 4, (if μ = α then (0 : ℝ) else 1)) = 3 := by
          rcases fin4_cases_mstw μ with rfl | rfl | rfl | rfl <;> norm_num [Fin.sum_univ_four]
        rw [hc3]
      rw [hrow]
      have hrow_nn : 0 ≤ ∑ α : Fin 4, δp μ α := Finset.sum_nonneg fun α _ ↦ hδ_nn μ α
      have hrow_le : 2 * (∑ α : Fin 4, δp μ α) ≤ ∑ a : Fin 4, ∑ b : Fin 4, δp a b := by
        rcases fin4_cases_mstw μ with rfl | rfl | rfl | rfl <;>
          (simp only [Fin.sum_univ_four]
           linarith [hδ_diag 0, hδ_diag 1, hδ_diag 2, hδ_diag 3,
             hδ_nn 0 1, hδ_nn 0 2, hδ_nn 0 3, hδ_nn 1 2, hδ_nn 1 3, hδ_nn 2 3,
             hδ_symm 0 1, hδ_symm 0 2, hδ_symm 0 3,
             hδ_symm 1 2, hδ_symm 1 3, hδ_symm 2 3])
      rw [hδ_tot] at hrow_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · unfold plaqStressTensorField
      simp only [hμν, ↓reduceIte]
      have hden : 0 < 64 * s 1 := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, Finset.sum_comm]
      have hterm_α : ∀ α : Fin 4,
          |∑ ε : Fin 4 → Bool,
            curvBilinear s (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)| ≤
          (32 * s 1) * ((if α = μ ∨ α = ν then 0 else δp μ α) +
            (if α = μ ∨ α = ν then 0 else δp ν α)) := by
        intro α
        by_cases hα : α = μ ∨ α = ν
        · simp only [hα, ↓reduceIte, add_zero, mul_zero]
          rcases hα with rfl | rfl
          · simp [orientedCornerPlaq_self, curvBilinear_one_left]
          · simp [orientedCornerPlaq_self, curvBilinear_one_right s hs_inv]
        · simp only [hα, ↓reduceIte]
          have hμα : μ ≠ α := fun e ↦ hα (Or.inl e.symm)
          have hνα : ν ≠ α := fun e ↦ hα (Or.inr e.symm)
          exact hcb_pair μ α ν α hμα hνα
      have hsum_α : (∑ α : Fin 4,
            ((if α = μ ∨ α = ν then 0 else δp μ α) +
              (if α = μ ∨ α = ν then 0 else δp ν α))) ≤
          6 * (1 - plaqCubeCellField s x U) := by
        have h2le : 2 * (∑ α : Fin 4,
              ((if α = μ ∨ α = ν then 0 else δp μ α) +
                (if α = μ ∨ α = ν then 0 else δp ν α))) ≤
            ∑ a : Fin 4, ∑ b : Fin 4, δp a b := by
          rcases fin4_cases_mstw μ with rfl | rfl | rfl | rfl <;>
            rcases fin4_cases_mstw ν with rfl | rfl | rfl | rfl <;>
            first | exact (hμν rfl).elim |
              (simp only [Fin.sum_univ_four]
               norm_num
               linarith [hδ_diag 0, hδ_diag 1, hδ_diag 2, hδ_diag 3,
                 hδ_nn 0 1, hδ_nn 0 2, hδ_nn 0 3, hδ_nn 1 2, hδ_nn 1 3, hδ_nn 2 3,
                 hδ_symm 0 1, hδ_symm 0 2, hδ_symm 0 3,
                 hδ_symm 1 2, hδ_symm 1 3, hδ_symm 2 3])
        linarith [h2le, hδ_tot]
      calc |∑ α : Fin 4, ∑ ε : Fin 4 → Bool,
              curvBilinear s (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)|
          ≤ ∑ α : Fin 4, |∑ ε : Fin 4 → Bool,
              curvBilinear s (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α : Fin 4, (32 * s 1) *
              ((if α = μ ∨ α = ν then 0 else δp μ α) +
                (if α = μ ∨ α = ν then 0 else δp ν α)) :=
            Finset.sum_le_sum fun α _ ↦ hterm_α α
        _ = (32 * s 1) * ∑ α : Fin 4,
              ((if α = μ ∨ α = ν then 0 else δp μ α) +
                (if α = μ ∨ α = ν then 0 else δp ν α)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (32 * s 1) * (6 * (1 - plaqCubeCellField s x U)) :=
            mul_le_mul_of_nonneg_left hsum_α (by positivity)
        _ = 3 * (1 - plaqCubeCellField s x U) * (64 * s 1) := by ring

private lemma exists_third_axis_mstw (a b : Fin 4) :
    ∃ ρ : Fin 4, ρ ≠ a ∧ ρ ≠ b := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact ⟨2, by decide, by decide⟩
    | exact ⟨3, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩

private lemma sun_evenBox_plaq_exp_le_mstw
    (N_c : ℕ) {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β) (p : Plaquette4D (cube4 M)) :
    ymExpect4D (SUNGroup N_c) (charPlaq (SUNGroup N_c) (sunFundRep N_c)) β (cube4 M)
      (fun U ↦ Real.exp (1 * β *
        (charPlaq (SUNGroup N_c) (sunFundRep N_c) 1 -
          charPlaq (SUNGroup N_c) (sunFundRep N_c) (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * ((N_c : ℝ) ^ 2)) := by
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_third_axis_mstw p.2.1.1 p.2.1.2
  have hN1 : cube4 M p.2.1.1 = 2 * n_side := hM
  have hN2 : cube4 M p.2.1.2 = 2 * n_side := hM
  have hNρ : 2 ≤ cube4 M ρ := by change 2 ≤ M; omega
  have hs1 : charPlaq (SUNGroup N_c) (sunFundRep N_c) 1 = (N_c : ℝ) :=
    charPlaq_one_dim (sunFundRep N_c)
  rw [one_mul, hs1]
  exact sun_exp_plaquette_deficit_le_exp25nsq_4D N_c p hN1 hn2 hN2 hn2 ρ hρ1 hρ2 hNρ
    hβ hβ.le le_rfl

/-- **`MSTW2c` (`sun_stress_moment_dichotomy_unscaled_vs_tuned`).**
    Compiled `SUNGroup N_c` (`1 ≤ N_c`) stress-channel `L^k` (`1 ≤ k`) moment dichotomy on every
    even 4-torus `cube4 M` of side `M = 2 * n_side` (`2 ≤ n_side`) at every `β > 0`:
    1. Unscaled stress (`Root 843` raw stress observable above switch level) decays as
       `O(β^{-k})`:
       `ymExpect4D ... (|plaqStressTensorField s μ ν x|^k)`
       `≤ exp (25 * N_c^2) * (3 / (N_c * β))^k * k!`;
    2. Coupling-scaled stress `(z_s * β) * plaqStressTensorField s μ ν x` (`Root 846` tuned raw
       stress observable above switch level) satisfies the `β`-uniform `O(1)` bound:
       `ymExpect4D ... (|(z_s * β) * plaqStressTensorField s μ ν x|^k)`
       `≤ exp (25 * N_c^2) * (3 * |z_s| / N_c)^k * k!`. -/
theorem sun_stress_moment_dichotomy_unscaled_vs_tuned
    {N_c : ℕ} (hNc : 1 ≤ N_c)
    {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β) (z_s : ℝ)
    (μ ν : Fin 4) (x : Site4D (cube4 M)) {k : ℕ} (hk : 1 ≤ k) :
    let s := charPlaq (SUNGroup N_c) (sunFundRep N_c)
    ymExpect4D (SUNGroup N_c) s β (cube4 M)
        (fun U ↦ |plaqStressTensorField s μ ν x U| ^ k) ≤
      Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 / ((N_c : ℝ) * β)) ^ k * (k.factorial : ℝ) ∧
    ymExpect4D (SUNGroup N_c) s β (cube4 M)
        (fun U ↦ |(z_s * β) * plaqStressTensorField s μ ν x U| ^ k) ≤
      Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 * |z_s| / (N_c : ℝ)) ^ k * (k.factorial : ℝ) := by
  set s := charPlaq (SUNGroup N_c) (sunFundRep N_c)
  have hs_cont : Continuous s := continuous_charPlaq (SUNGroup N_c) (sunFundRep N_c)
  have hs1 : s 1 = (N_c : ℝ) := charPlaq_one_dim (sunFundRep N_c)
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := by exact_mod_cast hNc
  have hs1_pos : 0 < s 1 := by rwa [hs1]
  have habs_s : ∀ u : SUNGroup N_c, |s u| ≤ s 1 := fun u ↦ by
    rw [hs1]; exact abs_charPlaq_le_dim (SUNGroup N_c) (sunFundRep N_c) u
  have hlfpm := (plaqCubeCell_and_centered_moments_of_const_exp_bound (SUNGroup N_c)
    hs_cont habs_s hs1_pos zero_lt_one hβ (Real.exp_pos _).le
    (fun p ↦ sun_evenBox_plaq_exp_le_mstw N_c hn2 hM hβ p) x hk).1
  have hpt : ∀ U : Link4D (cube4 M) → SUNGroup N_c,
      |plaqStressTensorField s μ ν x U| ^ k ≤
        (3 : ℝ) ^ k * |1 - plaqCubeCellField s x U| ^ k := fun U ↦ by
    have hm := (abs_plaqDual_and_plaqStress_le_plaqCubeDeficit hNc (sunFundRep N_c) x U).2 μ ν
    have hle_abs : 3 * (1 - plaqCubeCellField s x U) ≤ 3 * |1 - plaqCubeCellField s x U| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    exact (pow_le_pow_left₀ (abs_nonneg _) (hm.trans hle_abs) k).trans_eq (mul_pow _ _ _)
  have hT_cont : Continuous (fun U : Link4D (cube4 M) → SUNGroup N_c ↦
      |plaqStressTensorField s μ ν x U| ^ k) :=
    ((continuous_plaqStressTensorField hs_cont μ ν x).abs).pow k
  have hF_cont : Continuous (fun U : Link4D (cube4 M) → SUNGroup N_c ↦
      (3 : ℝ) ^ k * |1 - plaqCubeCellField s x U| ^ k) :=
    continuous_const.mul
      (((continuous_const.sub (continuous_plaqCubeCellField hs_cont x)).abs).pow k)
  have hmono := ymExpect4D_mono (SUNGroup N_c) hs_cont β (cube4 M) hT_cont hF_cont hpt
  rw [ymExpect4D_const_mul (SUNGroup N_c) s β (cube4 M) ((3 : ℝ) ^ k)] at hmono
  have hunscaled : ymExpect4D (SUNGroup N_c) s β (cube4 M)
      (fun U ↦ |plaqStressTensorField s μ ν x U| ^ k) ≤
      Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 / ((N_c : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
    have hmul := (hmono.trans (mul_le_mul_of_nonneg_left hlfpm (by positivity)))
    rw [hs1, mul_one] at hmul
    have halg : (3 : ℝ) ^ k *
          (Real.exp (25 * ((N_c : ℝ) ^ 2)) * (1 / ((N_c : ℝ) * β)) ^ k * (k.factorial : ℝ)) =
        Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 / ((N_c : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
      calc (3 : ℝ) ^ k *
            (Real.exp (25 * ((N_c : ℝ) ^ 2)) * (1 / ((N_c : ℝ) * β)) ^ k * (k.factorial : ℝ))
          = Real.exp (25 * ((N_c : ℝ) ^ 2)) * ((3 : ℝ) ^ k * (1 / ((N_c : ℝ) * β)) ^ k) *
              (k.factorial : ℝ) := by ring
        _ = Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 / ((N_c : ℝ) * β)) ^ k *
              (k.factorial : ℝ) := by rw [← mul_pow, mul_one_div]
    exact hmul.trans_eq halg
  refine ⟨hunscaled, ?_⟩
  have hfun : (fun U : Link4D (cube4 M) → SUNGroup N_c ↦
      |(z_s * β) * plaqStressTensorField s μ ν x U| ^ k) =
      fun U ↦ (|z_s| * β) ^ k * |plaqStressTensorField s μ ν x U| ^ k := by
    funext U
    rw [abs_mul, abs_mul, abs_of_pos hβ, mul_pow]
  rw [hfun, ymExpect4D_const_mul (SUNGroup N_c) s β (cube4 M) ((|z_s| * β) ^ k)]
  have hmul2 := mul_le_mul_of_nonneg_left hunscaled
    (pow_nonneg (mul_nonneg (abs_nonneg z_s) hβ.le) k)
  have halg2 : (|z_s| * β) ^ k *
      (Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 / ((N_c : ℝ) ^ 1 * β)) ^ k * (k.factorial : ℝ)) =
      Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 * |z_s| / (N_c : ℝ)) ^ k * (k.factorial : ℝ) := by
    rw [pow_one]
    have hbase : (|z_s| * β) * (3 / ((N_c : ℝ) * β)) = 3 * |z_s| / (N_c : ℝ) := by
      field_simp [hNc_pos.ne', hβ.ne']
    calc (|z_s| * β) ^ k *
          (Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 / ((N_c : ℝ) * β)) ^ k * (k.factorial : ℝ))
        = Real.exp (25 * ((N_c : ℝ) ^ 2)) *
            (((|z_s| * β) * (3 / ((N_c : ℝ) * β))) ^ k) * (k.factorial : ℝ) := by
          rw [mul_pow]; ring
      _ = Real.exp (25 * ((N_c : ℝ) ^ 2)) * (3 * |z_s| / (N_c : ℝ)) ^ k * (k.factorial : ℝ) := by
          rw [hbase]
  rw [pow_one] at halg2
  exact hmul2.trans_eq halg2

/-! ## Section 3. Multinomial Factorial Inequality and All-Word Sub-Weibull Annulus MGF -/

/-- **`MSTW3a` (`multinomial_factorial_le_pow_mul_factorial_pow`).**
    Exact integer sub-Weibull factorial bound: `(k * q)! ≤ k ^ (k * q) * (q!) ^ k` for all
    `k, q : ℕ` (verified across `1 ≤ k ≤ 5, 1 ≤ q ≤ 10` in `micro/poc1.out` `[1C-Weibull]`). -/
theorem multinomial_factorial_le_pow_mul_factorial_pow (k q : ℕ) :
    (k * q).factorial ≤ k ^ (k * q) * (q.factorial) ^ k := by
  induction q with
  | zero => simp
  | succ m ih =>
      have hblock : ∀ j : ℕ, j ≤ k →
          (k * m + j).factorial ≤ (k * m).factorial * (k * (m + 1)) ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ r ihr =>
            intro hrk
            have hr_le : r ≤ k := Nat.le_of_succ_le hrk
            have hstep : k * m + r + 1 ≤ k * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            calc (k * m + (r + 1)).factorial
                = (k * m + r + 1) * (k * m + r).factorial := Nat.factorial_succ (k * m + r)
              _ ≤ (k * (m + 1)) * ((k * m).factorial * (k * (m + 1)) ^ r) :=
                  Nat.mul_le_mul hstep (ihr hr_le)
              _ = (k * m).factorial * ((k * (m + 1)) ^ r * (k * (m + 1))) := by ring
              _ = (k * m).factorial * (k * (m + 1)) ^ (r + 1) := by rw [← pow_succ]
      have hkm : k * (m + 1) = k * m + k := by ring
      calc (k * (m + 1)).factorial
          = (k * m + k).factorial := by rw [hkm]
        _ ≤ (k * m).factorial * (k * (m + 1)) ^ k := hblock k le_rfl
        _ ≤ (k ^ (k * m) * (m.factorial) ^ k) * (k * (m + 1)) ^ k :=
            Nat.mul_le_mul_right _ ih
        _ = (k ^ (k * m) * k ^ k) * ((m + 1) * m.factorial) ^ k := by
            rw [mul_pow, mul_pow]; ring
        _ = k ^ (k * (m + 1)) * ((m + 1).factorial) ^ k := by
            rw [← pow_add, ← hkm, Nat.factorial_succ]

private lemma list_amgm_pow_sum_mstw :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) →
      l.prod * (l.length : ℝ) ^ l.length ≤ (l.sum) ^ l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons b rest ih =>
      intro hnn
      have hb_nn : 0 ≤ b := hnn b List.mem_cons_self
      have hrest_nn : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ hnn x (List.mem_cons_of_mem b hx)
      have ih_r := ih hrest_nn
      cases rest with
      | nil => norm_num
      | cons r₀ rs =>
          set rest' := r₀ :: rs
          set k := rest'.length
          have hk_pos : 0 < k := Nat.succ_pos rs.length
          change (b * rest'.prod) * (((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤
            (b + rest'.sum) ^ (k + 1)
          set S := rest'.sum
          have hS_nn : 0 ≤ S := List.sum_nonneg hrest_nn
          rcases hS_nn.eq_or_lt with hS0 | hS_pos
          · have hr0 : 0 ≤ r₀ := hrest_nn r₀ List.mem_cons_self
            have hrs_nn : 0 ≤ rs.sum :=
              List.sum_nonneg fun z hz ↦ hrest_nn z (List.mem_cons_of_mem r₀ hz)
            have hr0_eq : r₀ = 0 := by
              have hs : S = r₀ + rs.sum := List.sum_cons
              linarith
            have hprod0 : rest'.prod = 0 := by
              change r₀ * rs.prod = 0
              rw [hr0_eq, zero_mul]
            rw [hprod0, mul_zero, zero_mul]
            exact pow_nonneg (by linarith) _
          · have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
            let t : ℝ := ((k : ℝ) * b - S) / (((k + 1 : ℕ) : ℝ) * S)
            have h1t : 1 + t = ((k : ℝ) * (b + S)) / (((k + 1 : ℕ) : ℝ) * S) := by
              dsimp only [t]
              have hden : ((k + 1 : ℕ) : ℝ) * S ≠ 0 := by positivity
              field_simp [hden]
              push_cast; ring
            have h1t_nn : 0 ≤ 1 + t := by
              rw [h1t]; exact div_nonneg (by positivity) (by positivity)
            have ht_ge : -2 ≤ t := by linarith
            have hB := one_add_mul_le_pow ht_ge (k + 1)
            have hlhs_B : 1 + ((k + 1 : ℕ) : ℝ) * t = ((k : ℝ) * b) / S := by
              dsimp only [t]
              have hden : ((k + 1 : ℕ) : ℝ) * S ≠ 0 := by positivity
              field_simp [hden, hS_pos.ne']
              ring
            rw [hlhs_B, h1t, div_pow, mul_pow, mul_pow] at hB
            have hSk1_pos : 0 < (((k + 1 : ℕ) : ℝ) ^ (k + 1)) * (S ^ (k + 1)) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hB hSk1_pos.le
            have hcanR : ((k : ℝ) ^ (k + 1) * (b + S) ^ (k + 1)) /
                  (((k + 1 : ℕ) : ℝ) ^ (k + 1) * S ^ (k + 1)) *
                  ((((k + 1 : ℕ) : ℝ) ^ (k + 1)) * (S ^ (k + 1))) =
                (k : ℝ) ^ (k + 1) * (b + S) ^ (k + 1) :=
              div_mul_cancel₀ _ hSk1_pos.ne'
            have hSk_split : S ^ (k + 1) = S ^ k * S := pow_succ S k
            have hcanL : ((k : ℝ) * b) / S *
                  ((((k + 1 : ℕ) : ℝ) ^ (k + 1)) * (S ^ (k + 1))) =
                (k : ℝ) * (b * S ^ k * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) := by
              rw [hSk_split]
              field_simp [hS_pos.ne']
            rw [hcanR, hcanL] at hmul
            have hkp : (k : ℝ) ^ (k + 1) = (k : ℝ) * (k : ℝ) ^ k := pow_succ' (k : ℝ) k
            rw [hkp] at hmul
            have hmul' : (k : ℝ) * (b * S ^ k * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) ≤
                (k : ℝ) * ((k : ℝ) ^ k * (b + S) ^ (k + 1)) := by linarith [hmul]
            have hstep1 : b * S ^ k * ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤
                (k : ℝ) ^ k * (b + S) ^ (k + 1) :=
              le_of_mul_le_mul_left hmul' hk_r
            have hstep0 : (k : ℝ) ^ k * ((b * rest'.prod) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) ≤
                b * S ^ k * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
              have hm := mul_le_mul_of_nonneg_left ih_r hb_nn
              have hm2 := mul_le_mul_of_nonneg_right hm (by positivity :
                0 ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1))
              linarith
            exact le_of_mul_le_mul_left (hstep0.trans hstep1) (pow_pos hk_r k)

private lemma list_sum_pow_le_len_pow_mul_sum_mstw :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → ∀ {m : ℕ}, 1 ≤ m →
      (l.sum) ^ m ≤ (l.length : ℝ) ^ (m - 1) * ((l.map fun x ↦ x ^ m).sum) := by
  intro l hnn m hm1
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ m) := convexOn_pow m
  let n := l.length
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hnil : l = [] := List.eq_nil_of_length_eq_zero hn0
    subst hnil
    simp [zero_pow (by omega : m ≠ 0)]
  · have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    let f : Fin n → ℝ := fun i ↦ l.get i
    have hofFn : List.ofFn f = l := by
      apply List.ext_getElem
      · simp [n]
      · intro i h1 h2; simp [f]
    have hsum_eq : l.sum = ∑ i : Fin n, f i := by
      rw [← hofFn, List.sum_ofFn]
    have hpow_eq : ((l.map fun x ↦ x ^ m).sum) = ∑ i : Fin n, (f i) ^ m := by
      have hfn : List.ofFn (fun i : Fin n ↦ (f i) ^ m) = l.map (fun x ↦ x ^ m) := by
        apply List.ext_getElem
        · simp [n]
        · intro i h1 h2; simp [f]
      rw [← hfn, List.sum_ofFn]
    rw [hsum_eq, hpow_eq]
    have hw_nn : ∀ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hn_r.le
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn_r.ne']
    have hf_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ∈ Set.Ici (0 : ℝ) :=
      fun i _ ↦ Set.mem_Ici.mpr (hnn (l.get i) (List.get_mem l i))
    have hj := hconv.map_sum_le hw_nn hw_sum hf_mem
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hj
    have hnk_pos : 0 < (n : ℝ) ^ m := pow_pos hn_r m
    have hmul := mul_le_mul_of_nonneg_left hj hnk_pos.le
    have hnp : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    have hl : (n : ℝ) ^ m * (((n : ℝ) ^ m)⁻¹ * (∑ i : Fin n, f i) ^ m) =
        (∑ i : Fin n, f i) ^ m := by
      rw [← mul_assoc, mul_inv_cancel₀ hnk_pos.ne', one_mul]
    have hr : (n : ℝ) ^ m * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f i) ^ m) =
        (n : ℝ) ^ (m - 1) * ∑ i : Fin n, (f i) ^ m := by
      rw [hnp, mul_assoc, ← mul_assoc (n : ℝ), mul_inv_cancel₀ hn_r.ne', one_mul]
    rwa [hl, hr] at hmul

private lemma list_prod_le_avg_pow_mstw (l : List ℝ) (hnn : ∀ x ∈ l, 0 ≤ x)
    (hlen : 1 ≤ l.length) :
    (l.length : ℝ) * l.prod ≤ ((l.map fun x ↦ x ^ l.length).sum) := by
  set k := l.length
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hlen
  have h1 := list_amgm_pow_sum_mstw l hnn
  have h2 := list_sum_pow_le_len_pow_mul_sum_mstw l hnn hlen
  have hkp : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * (k : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hlen]
  have hcomb : (k : ℝ) ^ (k - 1) * ((k : ℝ) * l.prod) ≤
      (k : ℝ) ^ (k - 1) * ((l.map fun x ↦ x ^ k).sum) := by
    calc (k : ℝ) ^ (k - 1) * ((k : ℝ) * l.prod)
        = l.prod * (k : ℝ) ^ k := by rw [hkp]; ring
      _ ≤ (l.sum) ^ k := h1
      _ ≤ (k : ℝ) ^ (k - 1) * ((l.map fun x ↦ x ^ k).sum) := h2
  exact le_of_mul_le_mul_left hcomb (pow_pos hk_pos (k - 1))

private lemma annulusCondCentred_add_const_mstw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ : ∀ z, Continuous (ψ z)) (c : ℝ)
    (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M R (fun y W ↦ ψ y W + c) z U =
      annulusCondCentred G s β M R ψ z U := by
  have hmean : fieldMean s β (cube4 M) (fun y W ↦ ψ y W + c) =
      fieldMean s β (cube4 M) ψ + c := by
    unfold fieldMean
    rw [ymExpect4D_add G hs β (cube4 M) (hψ 0) continuous_const,
      ymExpect4D_const G hs β (cube4 M) c]
  have hball : ∀ r : ℕ,
      ballCondExpect G s β M r z (fun W ↦ ψ z W + c) U =
        ballCondExpect G s β M r z (ψ z) U + c := by
    intro r
    have hrew : (fun W : Link4D (cube4 M) → G ↦ ψ z W + c) = fun W ↦ c + 1 * ψ z W :=
      funext fun _ ↦ by ring
    rw [hrew, ballCondExpect_affine G hs β z (hψ z) c 1 U]
    ring
  unfold annulusCondCentred
  rw [hmean]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hball]
  ring

private lemma continuous_displacedPlaqMonomial_mstw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (u : DisplacedPlaqMonomial4D) (z : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ displacedPlaqMonomial s u z U) := by
  induction u with
  | nil =>
      have heq : (fun U : Link4D N → G ↦ displacedPlaqMonomial s [] z U) = fun _ ↦ 1 := rfl
      rw [heq]; exact continuous_const
  | cons it rest ih =>
      have heq : (fun U : Link4D N → G ↦ displacedPlaqMonomial s (it :: rest) z U) =
          fun U ↦ s (orientedPlaqHolonomy4D U (z + idxSite N it.1) it.2.1 it.2.2) *
            displacedPlaqMonomial s rest z U := rfl
      rw [heq]
      exact (continuous_s_orientedPlaq_mstw hs (z + idxSite N it.1) it.2.1 it.2.2).mul ih

private lemma continuous_displacedPlaqCombo_mstw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (w : DisplacedPlaqMonomial4D)
    (mix : List (ℝ × DisplacedPlaqMonomial4D)) (z : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ displacedPlaqCombo s w mix z U) := by
  unfold displacedPlaqCombo
  refine (continuous_displacedPlaqMonomial_mstw hs w z).add ?_
  induction mix with
  | nil =>
      have heq : (fun _ : Link4D N → G ↦ (([] : List ℝ).sum)) = fun _ ↦ 0 := rfl
      exact continuous_const
  | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_const.mul (continuous_displacedPlaqMonomial_mstw hs q.2 z)).add ih

private lemma list_prod_abs_pow_mstw {α : Type*} (f : α → ℝ) (q : ℕ) (l : List α) :
    ((l.map fun x ↦ |f x| ^ q).prod) = |(l.map f).prod| ^ q := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, abs_mul, mul_pow, ih]

/-- **`MSTW3b` (`subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf`).**
    Under a constant-prefactor plaquette deficit exponential moment bound `C_exp ≥ 1` (`0 < θ`,
    `0 < β`), for every non-empty plaquette word `w` (`k = w.length ≥ 1`), radius `1 ≤ R`, and
    multi-site count `1 ≤ n`:
    1. All-order `L^q` (`1 ≤ q`) raw fluctuation moments of the 384-element mean-subtracted word
       satisfy `≤ (2 * C_exp) * ((384 * k^k) / (θ * β)^k)^q * (q!)^k`, and `annulusCondCentred`
       moments satisfy `≤ (2 * C_exp) * ((768 * k^k) / (θ * β)^k)^q * (q!)^k`;
    2. Throughout the pure-linear-`β` radius window
       `((2 * n : ℕ) : ℝ) ^ k * (768 * (k : ℝ) ^ k) * (R : ℝ) ^ (4 * k) ≤ c_w * (θ * β) ^ k`
       (`0 < c_w`), all six conjuncts of Root 846 Clause `#13`'s separated `n`-site sub-Weibull
       (`L_weib = k`, `p_uv = 4 * k`) annulus MGF bound hold with `G_joint = Set.univ`,
       `M_mgf = 2 + 4 * C_exp`, and `C_lf_joint = 0`. -/
theorem subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : ℕ} [NeZero M]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (habs : ∀ u : G, |s u| ≤ s 1)
    {θ β C_exp : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hC1 : 1 ≤ C_exp)
    (hexp : ∀ p : Plaquette4D (cube4 M), ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (θ * β * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C_exp)
    {w : DisplacedPlaqMonomial4D} (hw1 : 1 ≤ w.length)
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (M_lat : ℕ → ℕ) [∀ m, NeZero (M_lat m)]
    (m : ℕ) (hβm : β_G m = β) (hMm : M_lat m = M) :
    let T := meanSubtractedTunedTower4D s M_lat a_lat β_G z_diag z_off z_tr
      ha_pos hβ_pos hzd_pos hzo_pos
    let k := w.length
    let μ₀ := plaqItemMean4D s β M
    (∀ (z : Site4D (cube4 M)) {q : ℕ}, 1 ≤ q →
      ymExpect4D G s β (cube4 M)
        (fun U ↦ |∑ g : SignedPerm4,
          (w.map fun it ↦
            s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it).prod| ^ q) ≤
        (2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k ∧
      ∀ {R : ℕ}, 1 ≤ R →
        ymExpect4D G s β (cube4 M)
          (fun U ↦ |annulusCondCentred G s β M R
            (displacedPlaqCombo s w (T.polyMix w m)) z U| ^ q) ≤
          (2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k) ∧
    (∀ {R n : ℕ}, 1 ≤ R → 1 ≤ n → ∀ {c_w : ℝ}, 0 < c_w →
      ((2 * n : ℕ) : ℝ) ^ k * (768 * (k : ℝ) ^ k) * (R : ℝ) ^ (4 * k) ≤
        c_w * (θ * β) ^ k →
      ∀ σ : Fin n → Site4D (cube4 M),
        ∃ (G_joint : Set (Link4D (cube4 M) → G))
          (Y : Fin n → (Link4D (cube4 M) → G) → ℝ),
          MeasurableSet G_joint ∧
          (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
          (∀ i : Fin n, ∀ U ∈ G_joint,
            |annulusCondCentred G s β M R
                (displacedPlaqCombo s w (T.polyMix w m)) (σ i) U| ≤
              c_w * ((R : ℝ)⁻¹) ^ (4 * k) * (Y i U) ^ k) ∧
          Integrable
            (fun U ↦ wilsonBoltzmann4D s β U *
              G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
            (linkHaar4D G (cube4 M)) ∧
          ymExpect4D G s β (cube4 M)
            (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
              (2 + 4 * C_exp) ^ n ∧
          ymExpect4D G s β (cube4 M)
            (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 0) := by
  set T := meanSubtractedTunedTower4D s M_lat a_lat β_G z_diag z_off z_tr
    ha_pos hβ_pos hzd_pos hzo_pos
  set k := w.length
  set μ₀ := plaqItemMean4D s β M
  have hs_le : ∀ u : G, s u ≤ s 1 := fun u ↦ (le_abs_self _).trans (habs u)
  have hθβ : 0 < θ * β := mul_pos hθ hβ
  have hμ_seq_eq : plaqItemMean4D s (β_G m) (M_lat m) = μ₀ := by
    subst hβm; subst hMm; rfl
  let Ψ₀ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ := fun z U ↦
    ∑ g : SignedPerm4,
      (w.map fun it ↦
        s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
            (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it).prod
  let c₀ : ℝ := -384 * (w.map fun it ↦ -μ₀ it).prod
  have hcombo_split : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      displacedPlaqCombo s w (T.polyMix w m) z U = Ψ₀ z U + c₀ := by
    intro z U
    have h1 := (wickProperSubList_tunedValid_and_combo_eq (N := cube4 M) s μ₀ zero_le_one w).2.2
      hw1 a_lat β_G z_diag z_off z_tr ha_pos hβ_pos hzd_pos hzo_pos
      (fun j ↦ plaqItemMean4D s (β_G j) (M_lat j)) m z U
    dsimp only [T, meanSubtractedTunedTower4D, Ψ₀, c₀] at h1 ⊢
    rw [hμ_seq_eq] at h1
    linarith
  have hΨ₀_cont : ∀ z : Site4D (cube4 M), Continuous (Ψ₀ z) := by
    intro z
    have hc := continuous_displacedPlaqCombo_mstw hs w (T.polyMix w m) z
    have heq : Ψ₀ z = fun U ↦ displacedPlaqCombo s w (T.polyMix w m) z U - c₀ :=
      funext fun U ↦ by rw [hcombo_split]; ring
    rw [heq]
    exact hc.sub continuous_const
  -- Single-item centered `(k * q)`-th moment bound `≤ 2 * C_exp * (1 / (θ * β))^(k * q) * (k * q)!`
  have hitem_mom : ∀ (z : Site4D (cube4 M)) (g : SignedPerm4)
      (it : (Fin 4 → ℤ) × Fin 4 × Fin 4) {r : ℕ}, 1 ≤ r →
      ymExpect4D G s β (cube4 M)
        (fun U ↦ |s (orientedPlaqHolonomy4D U
            (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
            (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^ r) ≤
        (2 * C_exp) * (1 / (θ * β)) ^ r * (r.factorial : ℝ) := by
    intro z g it r hr1
    set y := z + idxSite (cube4 M) (actCellPlaqItem g it).1
    set a := (actCellPlaqItem g it).2.1
    set b := (actCellPlaqItem g it).2.2
    have hμ_inv : μ₀ it = plaqItemMean4D s β M (actCellPlaqItem g it) :=
      (plaqItemMean4D_actCellPlaqItem s β M g it).symm
    rw [hμ_inv]
    by_cases hab : a = b
    · have h1 : ∀ U : Link4D (cube4 M) → G, orientedPlaqHolonomy4D U y a b = 1 :=
        fun U ↦ by dsimp only [a, b] at hab ⊢; rw [hab]; exact orientedPlaq_self_mstw U y _
      have h2 : plaqItemMean4D s β M (actCellPlaqItem g it) = s 1 := by
        unfold plaqItemMean4D; simp [a, b, hab]
      simp_rw [h1, h2, sub_self, abs_zero, zero_pow (by omega : r ≠ 0)]
      rw [ymExpect4D_const G hs β (cube4 M) 0]
      positivity
    · obtain ⟨p, hp⟩ := exists_orientedPlaq_plaquette4D_mstw s hs_inv y hab
      let D : (Link4D (cube4 M) → G) → ℝ := fun U ↦ s 1 - s (plaquetteHolonomy4D U p)
      have hD_cont : Continuous D :=
        continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
      have hD_nn : ∀ U, 0 ≤ D U := fun U ↦ sub_nonneg.mpr (hs_le _)
      set m_D : ℝ := ymExpect4D G s β (cube4 M) D
      have hmD_nn : 0 ≤ m_D := by
        have h0 := ymExpect4D_mono G hs β (cube4 M) continuous_const hD_cont hD_nn
        rwa [ymExpect4D_const G hs β (cube4 M) 0] at h0
      have hmean_eq : s 1 - plaqItemMean4D s β M (actCellPlaqItem g it) = m_D := by
        rw [← ymExpect4D_orientedPlaq_eq_plaqItemMean4D hs hs_conj hs_inv β M
          (actCellPlaqItem g it).1 y a b]
        have hrew : D = fun U ↦ s 1 + (-1 : ℝ) * s (orientedPlaqHolonomy4D U y a b) :=
          funext fun U ↦ by dsimp only [D]; rw [hp U]; ring
        have hc_neg : Continuous (fun U ↦ (-1 : ℝ) * s (orientedPlaqHolonomy4D U y a b)) :=
          continuous_const.mul (continuous_s_orientedPlaq_mstw hs y a b)
        dsimp only [m_D]
        rw [hrew, ymExpect4D_add G hs β (cube4 M) continuous_const hc_neg,
          ymExpect4D_const G hs β (cube4 M) (s 1),
          ymExpect4D_const_mul G s β (cube4 M) (-1)]
        ring
      have hpt : ∀ U : Link4D (cube4 M) → G,
          |s (orientedPlaqHolonomy4D U y a b) -
              plaqItemMean4D s β M (actCellPlaqItem g it)| ^ r ≤
            (D U) ^ r + m_D ^ r := by
        intro U
        have hdiff : s (orientedPlaqHolonomy4D U y a b) -
            plaqItemMean4D s β M (actCellPlaqItem g it) = m_D - D U := by
          dsimp only [D]; rw [← hmean_eq, hp U]; ring
        rw [hdiff]
        rcases le_or_gt (D U) m_D with hle | hgt
        · have habs1 : |m_D - D U| ≤ m_D := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [hD_nn U]
          exact (pow_le_pow_left₀ (abs_nonneg _) habs1 r).trans
            (le_add_of_nonneg_left (pow_nonneg (hD_nn U) r))
        · have habs1 : |m_D - D U| ≤ D U := by
            rw [abs_of_neg (sub_neg.mpr hgt)]; linarith
          exact (pow_le_pow_left₀ (abs_nonneg _) habs1 r).trans
            (le_add_of_nonneg_right (pow_nonneg hmD_nn r))
      have hL_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
          |s (orientedPlaqHolonomy4D U y a b) -
            plaqItemMean4D s β M (actCellPlaqItem g it)| ^ r) :=
        (((continuous_s_orientedPlaq_mstw hs y a b).sub continuous_const).abs).pow r
      have hDr_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ (D U) ^ r) := hD_cont.pow r
      have hR_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ (D U) ^ r + m_D ^ r) :=
        hDr_cont.add continuous_const
      have hmono := ymExpect4D_mono G hs β (cube4 M) hL_cont hR_cont hpt
      rw [ymExpect4D_add G hs β (cube4 M) hDr_cont continuous_const,
        ymExpect4D_const G hs β (cube4 M) (m_D ^ r)] at hmono
      have hjens : m_D ^ r ≤ ymExpect4D G s β (cube4 M) (fun U ↦ (D U) ^ r) := by
        -- Tangent-line / Bernoulli Jensen on `D ≥ 0`
        have htan : ∀ U : Link4D (cube4 M) → G,
            m_D ^ r + (r : ℝ) * m_D ^ (r - 1) * (D U - m_D) ≤ (D U) ^ r := fun U ↦ by
          rcases hmD_nn.eq_or_lt with hm0 | hm_pos
          · rw [← hm0]
            rcases Nat.eq_or_lt_of_le hr1 with rfl | _
            · simp
            · rw [zero_pow (by omega : r ≠ 0), zero_pow (by omega : r - 1 ≠ 0)]
              simp [pow_nonneg (hD_nn U) r]
          · have hx : -2 ≤ D U / m_D - 1 := by
              have hd := div_nonneg (hD_nn U) hm_pos.le
              linarith
            have hB := one_add_mul_le_pow hx r
            have h1 : (1 : ℝ) + (D U / m_D - 1) = D U / m_D := by ring
            rw [h1, div_pow] at hB
            have hmr_pos : 0 < m_D ^ r := pow_pos hm_pos r
            have h2 := mul_le_mul_of_nonneg_right hB hmr_pos.le
            rw [div_mul_cancel₀ _ hmr_pos.ne'] at h2
            have hmr_eq : m_D ^ r = m_D ^ (r - 1) * m_D := by
              rw [← pow_succ, Nat.sub_add_cancel hr1]
            have hex : (1 + (r : ℝ) * (D U / m_D - 1)) * m_D ^ r =
                m_D ^ r + (r : ℝ) * m_D ^ (r - 1) * (D U - m_D) := by
              field_simp [hm_pos.ne']; rw [hmr_eq]; ring
            rwa [hex] at h2
        have hc_lin : Continuous (fun U : Link4D (cube4 M) → G ↦
            (r : ℝ) * m_D ^ (r - 1) * (D U - m_D)) :=
          continuous_const.mul (hD_cont.sub continuous_const)
        have hcL : Continuous (fun U : Link4D (cube4 M) → G ↦
            m_D ^ r + (r : ℝ) * m_D ^ (r - 1) * (D U - m_D)) :=
          continuous_const.add hc_lin
        have hm := ymExpect4D_mono G hs β (cube4 M) hcL hDr_cont htan
        rw [ymExpect4D_add G hs β (cube4 M) continuous_const hc_lin,
          ymExpect4D_const G hs β (cube4 M) (m_D ^ r),
          ymExpect4D_const_mul G s β (cube4 M) ((r : ℝ) * m_D ^ (r - 1))] at hm
        have hsub0 : ymExpect4D G s β (cube4 M) (fun U ↦ D U - m_D) = 0 := by
          have hrew : (fun U : Link4D (cube4 M) → G ↦ D U - m_D) = fun U ↦ D U + (-m_D) :=
            funext fun _ ↦ by ring
          rw [hrew, ymExpect4D_add G hs β (cube4 M) hD_cont continuous_const,
            ymExpect4D_const G hs β (cube4 M) (-m_D)]
          dsimp only [m_D]; ring
        rw [hsub0, mul_zero, add_zero] at hm
        exact hm
      have hD_mom := plaqDeficit_moments_of_const_exp_bound G hs hs_le hθ hβ p (hexp p) r
      linarith
  have hmom_main : ∀ (z : Site4D (cube4 M)) {q : ℕ}, 1 ≤ q →
      ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) ≤
        (2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k ∧
      ∀ {R : ℕ}, 1 ≤ R →
        ymExpect4D G s β (cube4 M)
          (fun U ↦ |annulusCondCentred G s β M R
            (displacedPlaqCombo s w (T.polyMix w m)) z U| ^ q) ≤
          (2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k := by
    intro z q hq1
    have hkq1 : 1 ≤ k * q := Nat.mul_le_mul hw1 hq1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hw1
    -- Orbit `q`-th power bound via 384-term convexity + `k`-item AM-GM
    have hpt_Ψ : ∀ U : Link4D (cube4 M) → G,
        |Ψ₀ z U| ^ q ≤
          ((384 : ℝ) ^ (q - 1) / (k : ℝ)) *
            ∑ g : SignedPerm4,
              ((w.map fun it ↦
                |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                    (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
                  (k * q)).sum) := by
      intro U
      let orbFn : SignedPerm4 → ℝ := fun g ↦
        |(w.map fun it ↦
          s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
              (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it).prod|
      have habs_sum : |Ψ₀ z U| ≤ ∑ g : SignedPerm4, orbFn g := Finset.abs_sum_le_sum_abs _ _
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_pow q
      have hw_nn : ∀ _g ∈ (Finset.univ : Finset SignedPerm4), (0 : ℝ) ≤ (384 : ℝ)⁻¹ :=
        fun _ _ ↦ by norm_num
      have hw_sum : ∑ _g ∈ (Finset.univ : Finset SignedPerm4), (384 : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signedPerm4_mstw]
        norm_num
      have hj := hconv.map_sum_le hw_nn hw_sum
        (fun g _ ↦ Set.mem_Ici.mpr (abs_nonneg _ : 0 ≤ orbFn g))
      simp only [smul_eq_mul] at hj
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hj
      have h384p : (384 : ℝ) ^ q = (384 : ℝ) ^ (q - 1) * 384 := by
        rw [← pow_succ, Nat.sub_add_cancel hq1]
      have hsum_q : (∑ g : SignedPerm4, orbFn g) ^ q ≤
          (384 : ℝ) ^ (q - 1) * ∑ g : SignedPerm4, (orbFn g) ^ q := by
        have hm := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ (384 : ℝ) ^ q)
        have hl : (384 : ℝ) ^ q * (((384 : ℝ) ^ q)⁻¹ * (∑ g : SignedPerm4, orbFn g) ^ q) =
            (∑ g : SignedPerm4, orbFn g) ^ q := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        have hr : (384 : ℝ) ^ q * ((384 : ℝ)⁻¹ * ∑ g : SignedPerm4, (orbFn g) ^ q) =
            (384 : ℝ) ^ (q - 1) * ∑ g : SignedPerm4, (orbFn g) ^ q := by
          rw [h384p, mul_assoc, ← mul_assoc (384 : ℝ), mul_inv_cancel₀ (by norm_num), one_mul]
        rwa [hl, hr] at hm
      have hper_g : ∀ g : SignedPerm4,
          (orbFn g) ^ q ≤ (1 / (k : ℝ)) *
            ((w.map fun it ↦
              |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                  (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
                (k * q)).sum) := by
        intro g
        let l_g : List ℝ := w.map fun it ↦
          |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
              (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^ q
        have hl_len : l_g.length = k := List.length_map _
        have hl_nn : ∀ x ∈ l_g, 0 ≤ x := by
          intro x hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          exact pow_nonneg (abs_nonneg _) q
        have hl_prod : l_g.prod = (orbFn g) ^ q := list_prod_abs_pow_mstw _ q w
        have ham := list_prod_le_avg_pow_mstw l_g hl_nn (hl_len.symm ▸ hw1)
        rw [hl_len, hl_prod] at ham
        have hmap_eq : (l_g.map fun x ↦ x ^ k) =
            w.map (fun it ↦
              |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                  (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^ (k * q)) := by
          dsimp only [l_g]
          rw [List.map_map]
          refine List.map_congr_left fun it _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [← pow_mul, mul_comm q k]
        rw [hmap_eq] at ham
        rw [one_div_mul_eq_div, le_div_iff₀ hk_pos, mul_comm]
        exact ham
      calc |Ψ₀ z U| ^ q
          ≤ (∑ g : SignedPerm4, orbFn g) ^ q := pow_le_pow_left₀ (abs_nonneg _) habs_sum q
        _ ≤ (384 : ℝ) ^ (q - 1) * ∑ g : SignedPerm4, (orbFn g) ^ q := hsum_q
        _ ≤ (384 : ℝ) ^ (q - 1) * ∑ g : SignedPerm4, (1 / (k : ℝ)) *
              ((w.map fun it ↦
                |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                    (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
                  (k * q)).sum) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hper_g g) (by positivity)
        _ = ((384 : ℝ) ^ (q - 1) / (k : ℝ)) * ∑ g : SignedPerm4,
              ((w.map fun it ↦
                |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                    (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
                  (k * q)).sum) := by
            rw [← Finset.mul_sum]; ring
    have hlist_exp : ∀ (g : SignedPerm4) (l : List ((Fin 4 → ℤ) × Fin 4 × Fin 4)),
        Continuous (fun U : Link4D (cube4 M) → G ↦
          ((l.map fun it ↦
            |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
              (k * q)).sum)) ∧
        ymExpect4D G s β (cube4 M)
          (fun U ↦ ((l.map fun it ↦
            |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
              (k * q)).sum)) ≤
          (l.length : ℝ) *
            ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) * ((k * q).factorial : ℝ)) := by
      intro g l
      induction l with
      | nil =>
          simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
          exact ⟨continuous_const, (ymExpect4D_const G hs β (cube4 M) 0).le⟩
      | cons it rest ihr =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hc1 : Continuous (fun U : Link4D (cube4 M) → G ↦
              |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                  (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^ (k * q)) :=
            (((continuous_s_orientedPlaq_mstw hs _ _ _).sub continuous_const).abs).pow (k * q)
          refine ⟨hc1.add ihr.1, ?_⟩
          rw [ymExpect4D_add G hs β (cube4 M) hc1 ihr.1]
          have hb1 := hitem_mom z g it hkq1
          push_cast
          linarith [ihr.2]
    have hRHS_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
        ((384 : ℝ) ^ (q - 1) / (k : ℝ)) *
          ∑ g : SignedPerm4,
            ((w.map fun it ↦
              |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                  (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
                (k * q)).sum)) :=
      continuous_const.mul (continuous_finsetSum _ fun g _ ↦ (hlist_exp g w).1)
    have hΨq_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ |Ψ₀ z U| ^ q) :=
      ((hΨ₀_cont z).abs).pow q
    have hmono := ymExpect4D_mono G hs β (cube4 M) hΨq_cont hRHS_cont hpt_Ψ
    rw [ymExpect4D_const_mul G s β (cube4 M),
      Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
        (fun (g : SignedPerm4) (U : Link4D (cube4 M) → G) ↦
          ((w.map fun it ↦
            |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
              (k * q)).sum))
        (fun g _ ↦ (hlist_exp g w).1)] at hmono
    have hsum_g : (∑ g : SignedPerm4, ymExpect4D G s β (cube4 M)
          (fun U ↦ ((w.map fun it ↦
            |s (orientedPlaqHolonomy4D U (z + idxSite (cube4 M) (actCellPlaqItem g it).1)
                (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it| ^
              (k * q)).sum))) ≤
        384 * ((k : ℝ) * ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) * ((k * q).factorial : ℝ))) := by
      calc (∑ g : SignedPerm4, _)
          ≤ ∑ _g : SignedPerm4,
              (k : ℝ) * ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) * ((k * q).factorial : ℝ)) :=
            Finset.sum_le_sum fun g _ ↦ (hlist_exp g w).2
        _ = 384 * ((k : ℝ) * ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) *
              ((k * q).factorial : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signedPerm4_mstw]
    have hmult_r : ((k * q).factorial : ℝ) ≤ (k : ℝ) ^ (k * q) * (q.factorial : ℝ) ^ k := by
      exact_mod_cast multinomial_factorial_le_pow_mul_factorial_pow k q
    have hraw_bd : ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) ≤
        (2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k := by
      have h384p : (384 : ℝ) ^ (q - 1) * 384 = (384 : ℝ) ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel hq1]
      have h1 := hmono.trans (mul_le_mul_of_nonneg_left hsum_g (by positivity))
      have h2 : ((384 : ℝ) ^ (q - 1) / (k : ℝ)) *
            (384 * ((k : ℝ) * ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) *
              ((k * q).factorial : ℝ)))) =
          (2 * C_exp) * (384 : ℝ) ^ q * (1 / (θ * β)) ^ (k * q) * ((k * q).factorial : ℝ) := by
        calc ((384 : ℝ) ^ (q - 1) / (k : ℝ)) *
              (384 * ((k : ℝ) * ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) *
                ((k * q).factorial : ℝ))))
            = ((384 : ℝ) ^ (q - 1) * 384) * ((k : ℝ) / (k : ℝ)) *
                ((2 * C_exp) * (1 / (θ * β)) ^ (k * q) * ((k * q).factorial : ℝ)) := by ring
          _ = (2 * C_exp) * (384 : ℝ) ^ q * (1 / (θ * β)) ^ (k * q) *
                ((k * q).factorial : ℝ) := by
              rw [h384p, div_self hk_pos.ne']
              ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left hmult_r
        (by positivity : 0 ≤ (2 * C_exp) * (384 : ℝ) ^ q * (1 / (θ * β)) ^ (k * q))
      have h4 : (2 * C_exp) * (384 : ℝ) ^ q * (1 / (θ * β)) ^ (k * q) *
            ((k : ℝ) ^ (k * q) * (q.factorial : ℝ) ^ k) =
          (2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k := by
        rw [pow_mul (1 / (θ * β)) k q, pow_mul (k : ℝ) k q, one_div, inv_pow]
        have hbase : (384 : ℝ) ^ q * (((θ * β) ^ k)⁻¹) ^ q * ((k : ℝ) ^ k) ^ q =
            ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q := by
          rw [← mul_pow, ← mul_pow, div_eq_mul_inv]
          ring_nf
        calc (2 * C_exp) * (384 : ℝ) ^ q * (((θ * β) ^ k)⁻¹) ^ q *
              (((k : ℝ) ^ k) ^ q * (q.factorial : ℝ) ^ k)
            = (2 * C_exp) * ((384 : ℝ) ^ q * (((θ * β) ^ k)⁻¹) ^ q * ((k : ℝ) ^ k) ^ q) *
                (q.factorial : ℝ) ^ k := by ring
          _ = (2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q *
                (q.factorial : ℝ) ^ k := by rw [hbase]
      exact (h1.trans h3).trans_eq h4
    refine ⟨hraw_bd, fun {R} hR1 ↦ ?_⟩
    -- Annulus moment via `annulusCondCentred_add_const_mstw` + `J3` + `J2` + `2^(q-1)` centering
    have hann_eq : (fun U ↦ |annulusCondCentred G s β M R
          (displacedPlaqCombo s w (T.polyMix w m)) z U| ^ q) =
        fun U ↦ |annulusCondCentred G s β M R Ψ₀ z U| ^ q := by
      funext U
      have hfn : displacedPlaqCombo s w (T.polyMix w m) = fun y W ↦ Ψ₀ y W + c₀ :=
        funext fun y ↦ funext fun W ↦ hcombo_split y W
      rw [hfn, annulusCondCentred_add_const_mstw hs β Ψ₀ hΨ₀_cont c₀ z U]
    rw [hann_eq]
    have hJ3 := ymExpect4D_abs_pow_annulusCondCentred_le G hs β hR1 z (hΨ₀_cont z) q
    have hJ2 := ymExpect4D_abs_pow_ballCondExpect_sub_const_le G hs β (R := R) z (hΨ₀_cont z)
      (fieldMean s β (cube4 M) Ψ₀) q
    set μ_Ψ : ℝ := fieldMean s β (cube4 M) Ψ₀
    -- Shift invariance of `Ψ₀` gives `|μ_Ψ|^q ≤ E[|Ψ₀ z|^q]`
    have hΨ₀_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        Ψ₀ (x + v) (shiftConfig v U) = Ψ₀ x U := by
      intro x v U
      dsimp only [Ψ₀]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      congr 1
      refine List.map_congr_left fun it _ ↦ ?_
      have hadd : x + v + idxSite (cube4 M) (actCellPlaqItem g it).1 =
          (x + idxSite (cube4 M) (actCellPlaqItem g it).1) + v := by abel
      rw [hadd, orientedPlaq_shift_mstw]
    have hμ_eq_z : μ_Ψ = ymExpect4D G s β (cube4 M) (Ψ₀ z) := by
      dsimp only [μ_Ψ]
      exact (mean_site (G := G) β hΨ₀_shift z).symm
    have hμ_abs_le : |μ_Ψ| ≤ ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U|) := by
      rw [hμ_eq_z]
      have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
      unfold ymExpect4D
      rw [abs_div, abs_of_pos hZ_pos]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      calc |∫ U, wilsonBoltzmann4D s β U * Ψ₀ z U ∂(linkHaar4D G (cube4 M))|
          ≤ ∫ U, ‖wilsonBoltzmann4D s β U * Ψ₀ z U‖ ∂(linkHaar4D G (cube4 M)) :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ = ∫ U, wilsonBoltzmann4D s β U * |Ψ₀ z U| ∂(linkHaar4D G (cube4 M)) := by
            refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
            dsimp only
            unfold wilsonBoltzmann4D
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hμ_pow_le : |μ_Ψ| ^ q ≤ ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) := by
      set m₁ := ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U|)
      have hm₁_nn : 0 ≤ m₁ := (abs_nonneg μ_Ψ).trans hμ_abs_le
      have h1 : |μ_Ψ| ^ q ≤ m₁ ^ q := pow_le_pow_left₀ (abs_nonneg _) hμ_abs_le q
      -- Tangent Jensen on `|Ψ₀ z| ≥ 0`
      have htan : ∀ U : Link4D (cube4 M) → G,
          m₁ ^ q + (q : ℝ) * m₁ ^ (q - 1) * (|Ψ₀ z U| - m₁) ≤ |Ψ₀ z U| ^ q := fun U ↦ by
        rcases hm₁_nn.eq_or_lt with hm0 | hm_pos
        · rw [← hm0]
          rcases Nat.eq_or_lt_of_le hq1 with rfl | _
          · simp
          · rw [zero_pow (by omega : q ≠ 0), zero_pow (by omega : q - 1 ≠ 0)]
            simp [pow_nonneg (abs_nonneg (Ψ₀ z U)) q]
        · have hx : -2 ≤ |Ψ₀ z U| / m₁ - 1 := by
            have hd := div_nonneg (abs_nonneg (Ψ₀ z U)) hm_pos.le
            linarith
          have hB := one_add_mul_le_pow hx q
          have h1' : (1 : ℝ) + (|Ψ₀ z U| / m₁ - 1) = |Ψ₀ z U| / m₁ := by ring
          rw [h1', div_pow] at hB
          have hmq_pos : 0 < m₁ ^ q := pow_pos hm_pos q
          have h2 := mul_le_mul_of_nonneg_right hB hmq_pos.le
          rw [div_mul_cancel₀ _ hmq_pos.ne'] at h2
          have hmq_eq : m₁ ^ q = m₁ ^ (q - 1) * m₁ := by
            rw [← pow_succ, Nat.sub_add_cancel hq1]
          have hex : (1 + (q : ℝ) * (|Ψ₀ z U| / m₁ - 1)) * m₁ ^ q =
              m₁ ^ q + (q : ℝ) * m₁ ^ (q - 1) * (|Ψ₀ z U| - m₁) := by
            field_simp [hm_pos.ne']; rw [hmq_eq]; ring
          rwa [hex] at h2
      have hcA : Continuous (fun U : Link4D (cube4 M) → G ↦ |Ψ₀ z U|) := (hΨ₀_cont z).abs
      have hcAq : Continuous (fun U : Link4D (cube4 M) → G ↦ |Ψ₀ z U| ^ q) := hcA.pow q
      have hc_lin : Continuous (fun U : Link4D (cube4 M) → G ↦
          (q : ℝ) * m₁ ^ (q - 1) * (|Ψ₀ z U| - m₁)) :=
        continuous_const.mul (hcA.sub continuous_const)
      have hcL : Continuous (fun U : Link4D (cube4 M) → G ↦
          m₁ ^ q + (q : ℝ) * m₁ ^ (q - 1) * (|Ψ₀ z U| - m₁)) :=
        continuous_const.add hc_lin
      have hm := ymExpect4D_mono G hs β (cube4 M) hcL hcAq htan
      rw [ymExpect4D_add G hs β (cube4 M) continuous_const hc_lin,
        ymExpect4D_const G hs β (cube4 M) (m₁ ^ q),
        ymExpect4D_const_mul G s β (cube4 M) ((q : ℝ) * m₁ ^ (q - 1))] at hm
      have hsub0 : ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| - m₁) = 0 := by
        have hrew : (fun U : Link4D (cube4 M) → G ↦ |Ψ₀ z U| - m₁) = fun U ↦ |Ψ₀ z U| + (-m₁) :=
          funext fun _ ↦ by ring
        rw [hrew, ymExpect4D_add G hs β (cube4 M) hcA continuous_const,
          ymExpect4D_const G hs β (cube4 M) (-m₁)]
        dsimp only [m₁]; ring
      rw [hsub0, mul_zero, add_zero] at hm
      exact h1.trans hm
    have hcent_pt : ∀ U : Link4D (cube4 M) → G,
        |Ψ₀ z U - μ_Ψ| ^ q ≤ (2 : ℝ) ^ (q - 1) * |Ψ₀ z U| ^ q + (2 : ℝ) ^ (q - 1) * |μ_Ψ| ^ q := by
      intro U
      have hsub_le : |Ψ₀ z U - μ_Ψ| ≤ |Ψ₀ z U| + |μ_Ψ| := abs_sub _ _
      have hl2 := list_sum_pow_le_len_pow_mul_sum_mstw [|Ψ₀ z U|, |μ_Ψ|]
        (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with
          rfl | rfl <;> exact abs_nonneg _) hq1
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil,
        List.map_cons, List.map_nil] at hl2
      have h2cast : (((1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
      rw [h2cast] at hl2
      exact (pow_le_pow_left₀ (abs_nonneg _) hsub_le q).trans (hl2.trans_eq (by ring))
    have hc_sub : Continuous (fun U : Link4D (cube4 M) → G ↦ |Ψ₀ z U - μ_Ψ| ^ q) :=
      (((hΨ₀_cont z).sub continuous_const).abs).pow q
    have hc_mul_q : Continuous (fun U : Link4D (cube4 M) → G ↦
        (2 : ℝ) ^ (q - 1) * |Ψ₀ z U| ^ q) :=
      continuous_const.mul (((hΨ₀_cont z).abs).pow q)
    have hc_rhs : Continuous (fun U : Link4D (cube4 M) → G ↦
        (2 : ℝ) ^ (q - 1) * |Ψ₀ z U| ^ q + (2 : ℝ) ^ (q - 1) * |μ_Ψ| ^ q) :=
      hc_mul_q.add continuous_const
    have hcent_m := ymExpect4D_mono G hs β (cube4 M) hc_sub hc_rhs hcent_pt
    rw [ymExpect4D_add G hs β (cube4 M) hc_mul_q continuous_const,
      ymExpect4D_const_mul G s β (cube4 M) ((2 : ℝ) ^ (q - 1)),
      ymExpect4D_const G hs β (cube4 M) ((2 : ℝ) ^ (q - 1) * |μ_Ψ| ^ q)] at hcent_m
    have h2p : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel hq1]
    have hcent_bd : ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U - μ_Ψ| ^ q) ≤
        (2 : ℝ) ^ q * ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) := by
      have hm := mul_le_mul_of_nonneg_left hμ_pow_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (q - 1))
      calc ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U - μ_Ψ| ^ q)
          ≤ (2 : ℝ) ^ (q - 1) * ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) +
              (2 : ℝ) ^ (q - 1) * ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) :=
            hcent_m.trans (by linarith)
        _ = ((2 : ℝ) ^ (q - 1) * 2) *
              ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) := by ring
        _ = (2 : ℝ) ^ q * ymExpect4D G s β (cube4 M) (fun U ↦ |Ψ₀ z U| ^ q) := by rw [h2p]
    have htot := hJ3.trans (hJ2.trans (hcent_bd.trans
      (mul_le_mul_of_nonneg_left hraw_bd (by positivity))))
    have halg768 : (2 : ℝ) ^ q *
        ((2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k) =
        (2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k := by
      have hb : (2 : ℝ) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) =
          (768 * (k : ℝ) ^ k) / (θ * β) ^ k := by ring
      calc (2 : ℝ) ^ q *
            ((2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k)
          = (2 * C_exp) * ((2 : ℝ) ^ q * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q) *
              (q.factorial : ℝ) ^ k := by ring
        _ = (2 * C_exp) * ((2 * ((384 * (k : ℝ) ^ k) / (θ * β) ^ k)) ^ q) *
              (q.factorial : ℝ) ^ k := by rw [← mul_pow]
        _ = (2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ q * (q.factorial : ℝ) ^ k := by
            rw [hb]
    exact htot.trans_eq halg768
  refine ⟨hmom_main, fun {R n} hR1 hn1 {c_w} hcw_pos hwin σ ↦ ?_⟩
  -- Part 2: `n`-site sub-Weibull annulus MGF on `G_joint = Set.univ`
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let X_i : Fin n → (Link4D (cube4 M) → G) → ℝ := fun i U ↦
    c_w⁻¹ * (R : ℝ) ^ (4 * k) *
      |annulusCondCentred G s β M R (displacedPlaqCombo s w (T.polyMix w m)) (σ i) U|
  let Y : Fin n → (Link4D (cube4 M) → G) → ℝ := fun i U ↦
    (X_i i U) ^ (1 / (k : ℝ))
  have hX_nn : ∀ (i : Fin n) (U : Link4D (cube4 M) → G), 0 ≤ X_i i U :=
    fun _ _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hcw_pos.le) (pow_nonneg hR_pos.le _))
      (abs_nonneg _)
  have hY_nn : ∀ (i : Fin n) (U : Link4D (cube4 M) → G), 0 ≤ Y i U :=
    fun i U ↦ Real.rpow_nonneg (hX_nn i U) _
  have hcombo_cont : ∀ z : Site4D (cube4 M),
      Continuous (displacedPlaqCombo s w (T.polyMix w m) z) :=
    fun z ↦ continuous_displacedPlaqCombo_mstw hs w (T.polyMix w m) z
  have hX_cont : ∀ i : Fin n, Continuous (X_i i) := fun i ↦
    continuous_const.mul ((continuous_annulusCondCentred G hs β hcombo_cont (σ i)).abs)
  have hY_cont : ∀ i : Fin n, Continuous (Y i) := fun i ↦
    (hX_cont i).rpow_const fun _ ↦ Or.inr (by positivity)
  have hexp_sum_cont : Continuous (fun W : Link4D (cube4 M) → G ↦
      Real.exp (∑ i : Fin n, Y i W)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ hY_cont i)
  refine ⟨Set.univ, Y, MeasurableSet.univ, fun i U _ ↦ hY_nn i U, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 3: sub-Weibull envelope holds with equality!
    intro i U _
    have hpow : (Y i U) ^ k = X_i i U := by
      dsimp only [Y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hX_nn i U), one_div_mul_cancel hk_ne,
        Real.rpow_one]
    rw [hpow]
    dsimp only [X_i]
    rw [inv_pow]
    have hR4k : (R : ℝ) ^ (4 * k) ≠ 0 := pow_ne_zero _ hR_pos.ne'
    field_simp [hcw_pos.ne', hR4k]
    exact le_rfl
  · -- Conjunct 4: integrability on compact Haar configuration space
    simp only [Set.indicator_univ]
    exact integrable_boltzmann_mul G hs β (cube4 M) hexp_sum_cont
  · -- Conjunct 5: `ymExpect4D (exp (∑ i, Y i)) ≤ (2 + 4 * C_exp) ^ n`
    simp only [Set.indicator_univ]
    -- First prove single-site `ymExpect4D (exp (n * Y i)) ≤ 2 + 4 * C_exp` via `IVFS2a`
    have hsingle_exp : ∀ i : Fin n,
        ymExpect4D G s β (cube4 M) (fun W ↦ Real.exp ((n : ℝ) * Y i W)) ≤ 2 + 4 * C_exp := by
      intro i
      let Z_i : (Link4D (cube4 M) → G) → ℝ := fun W ↦ (n : ℝ) ^ k * X_i i W
      have hZ_nn : ∀ W, 0 ≤ Z_i W := fun W ↦ mul_nonneg (pow_nonneg hn_pos.le k) (hX_nn i W)
      have hZ_cont : Continuous Z_i := continuous_const.mul (hX_cont i)
      have hZ_rpow : ∀ W, (Z_i W) ^ (1 / (k : ℝ)) = (n : ℝ) * Y i W := fun W ↦ by
        dsimp only [Z_i, Y]
        rw [Real.mul_rpow (pow_nonneg hn_pos.le k) (hX_nn i W),
          ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul hn_pos.le,
          mul_one_div_cancel hk_ne, Real.rpow_one]
      obtain ⟨B_Z, _, hZ_le_B⟩ : ∃ B_Z : ℝ, 0 ≤ B_Z ∧ ∀ W, Z_i W ≤ B_Z := by
        obtain ⟨W_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          hZ_cont.continuousOn
        exact ⟨Z_i W_max, hZ_nn W_max, fun W ↦ hmax (Set.mem_univ W)⟩
      have hgeom : ∀ N_tr : ℕ, ∑ r ∈ Finset.range N_tr, (1 / 2 : ℝ) ^ r ≤ 2 := fun N_tr ↦ by
        induction N_tr with
        | zero => norm_num
        | succ r _ =>
            have hs_eq := geom_sum_mul_neg (1 / 2 : ℝ) (r + 1)
            have hp : 0 ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
            linarith
      have hterm_r : ∀ r : ℕ,
          ymExpect4D G s β (cube4 M)
            (fun W ↦ ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k) ≤
            (1 / 2 : ℝ) ^ r * (2 * C_exp) := by
        intro r
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one, one_mul]
          rw [ymExpect4D_const G hs β (cube4 M) 1]
          linarith
        · let coef_r : ℝ :=
            ((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * c_w⁻¹ * (R : ℝ) ^ (4 * k)) ^ r /
              (r.factorial : ℝ) ^ k
          have hcoef_nn : 0 ≤ coef_r := by
            dsimp only [coef_r]
            exact div_nonneg (pow_nonneg (by positivity) r) (by positivity)
          have hfn_eq : (fun W ↦ ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k) =
              fun W ↦ coef_r *
                |annulusCondCentred G s β M R
                  (displacedPlaqCombo s w (T.polyMix w m)) (σ i) W| ^ r := by
            funext W
            dsimp only [coef_r, Z_i, X_i]
            have hassoc : (2 : ℝ) ^ (k - 1) *
                ((n : ℝ) ^ k * (c_w⁻¹ * (R : ℝ) ^ (4 * k) *
                  |annulusCondCentred G s β M R
                    (displacedPlaqCombo s w (T.polyMix w m)) (σ i) W|)) =
                ((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * c_w⁻¹ * (R : ℝ) ^ (4 * k)) *
                  |annulusCondCentred G s β M R
                    (displacedPlaqCombo s w (T.polyMix w m)) (σ i) W| := by ring
            rw [hassoc, mul_pow, mul_div_right_comm]
          rw [hfn_eq, ymExpect4D_const_mul G s β (cube4 M) coef_r]
          have hmom_r := (hmom_main (σ i) hr1).2 hR1
          have hmul := mul_le_mul_of_nonneg_left hmom_r hcoef_nn
          have h2k : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hw1]
          have hratio_le : ((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * c_w⁻¹ * (R : ℝ) ^ (4 * k)) *
              ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ≤ (1 / 2 : ℝ) := by
            have hden_pos : 0 < c_w * (θ * β) ^ k := mul_pos hcw_pos (pow_pos hθβ k)
            have hnum_eq : 2 * (((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * (R : ℝ) ^ (4 * k)) *
                  (768 * (k : ℝ) ^ k)) =
                ((2 * n : ℕ) : ℝ) ^ k * (768 * (k : ℝ) ^ k) * (R : ℝ) ^ (4 * k) := by
              push_cast
              rw [mul_pow 2 (n : ℝ) k, ← h2k]
              ring
            have hle1 : 2 * (((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * (R : ℝ) ^ (4 * k)) *
                (768 * (k : ℝ) ^ k)) ≤ c_w * (θ * β) ^ k := by linarith [hnum_eq, hwin]
            have hrew : ((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * c_w⁻¹ * (R : ℝ) ^ (4 * k)) *
                  ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) =
                (((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * (R : ℝ) ^ (4 * k)) *
                  (768 * (k : ℝ) ^ k)) / (c_w * (θ * β) ^ k) := by
              field_simp [hcw_pos.ne', (pow_pos hθβ k).ne']
            rw [hrew, div_le_iff₀ hden_pos]
            linarith
          have hfac_ne : (r.factorial : ℝ) ^ k ≠ 0 :=
            pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
          have hcancel : coef_r *
              ((2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ r * (r.factorial : ℝ) ^ k) =
              (((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * c_w⁻¹ * (R : ℝ) ^ (4 * k)) *
                ((768 * (k : ℝ) ^ k) / (θ * β) ^ k)) ^ r * (2 * C_exp) := by
            dsimp only [coef_r]
            rw [mul_pow]
            field_simp [hfac_ne]
            ring
          calc coef_r * ymExpect4D G s β (cube4 M) _
              ≤ coef_r * ((2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ * β) ^ k) ^ r *
                  (r.factorial : ℝ) ^ k) := hmul
            _ = (((2 : ℝ) ^ (k - 1) * (n : ℝ) ^ k * c_w⁻¹ * (R : ℝ) ^ (4 * k)) *
                  ((768 * (k : ℝ) ^ k) / (θ * β) ^ k)) ^ r * (2 * C_exp) := hcancel
            _ ≤ (1 / 2 : ℝ) ^ r * (2 * C_exp) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hratio_le r) (by positivity)
      have hN_tr : ∀ N_tr : ℕ,
          ymExpect4D G s β (cube4 M) (fun W ↦ Real.exp ((n : ℝ) * Y i W)) ≤
            (2 + 4 * C_exp) +
              (Real.exp (B_Z ^ (1 / (k : ℝ))) -
                ∑ r ∈ Finset.range N_tr,
                  (B_Z ^ (1 / (k : ℝ))) ^ r / (r.factorial : ℝ)) := by
        intro N_tr
        set tail := Real.exp (B_Z ^ (1 / (k : ℝ))) -
          ∑ r ∈ Finset.range N_tr, (B_Z ^ (1 / (k : ℝ))) ^ r / (r.factorial : ℝ)
        have hpt_W : ∀ W : Link4D (cube4 M) → G,
            Real.exp ((n : ℝ) * Y i W) ≤
              (∑ r ∈ Finset.range N_tr,
                ((1 / 2 : ℝ) ^ r + ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k)) +
              tail := by
          intro W
          rw [← hZ_rpow W]
          exact (exp_rpow_inv_nat_le_geom_add_pow_div_factorial_pow hw1 (hZ_nn W)).2.2
            (hZ_le_B W) N_tr
        have hcont_t : ∀ r : ℕ, Continuous (fun W : Link4D (cube4 M) → G ↦
            (1 / 2 : ℝ) ^ r + ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k) :=
          fun r ↦ continuous_const.add (((continuous_const.mul hZ_cont).pow r).div_const _)
        have hc_exp_n : Continuous (fun W : Link4D (cube4 M) → G ↦
            Real.exp ((n : ℝ) * Y i W)) :=
          Real.continuous_exp.comp (continuous_const.mul (hY_cont i))
        have hc_sum_t : Continuous (fun W : Link4D (cube4 M) → G ↦
            ∑ r ∈ Finset.range N_tr,
              ((1 / 2 : ℝ) ^ r + ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k)) :=
          continuous_finsetSum _ fun r _ ↦ hcont_t r
        have hc_rhs_t : Continuous (fun W : Link4D (cube4 M) → G ↦
            (∑ r ∈ Finset.range N_tr,
              ((1 / 2 : ℝ) ^ r + ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k)) +
            tail) :=
          hc_sum_t.add continuous_const
        have hm := ymExpect4D_mono G hs β (cube4 M) hc_exp_n hc_rhs_t hpt_W
        rw [ymExpect4D_add G hs β (cube4 M) hc_sum_t continuous_const,
          ymExpect4D_const G hs β (cube4 M) tail,
          Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) (Finset.range N_tr)
            (fun (r : ℕ) (W : Link4D (cube4 M) → G) ↦
              (1 / 2 : ℝ) ^ r + ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k)
            (fun r _ ↦ hcont_t r)] at hm
        have hsum_bd : (∑ r ∈ Finset.range N_tr,
            ymExpect4D G s β (cube4 M)
              (fun W ↦ (1 / 2 : ℝ) ^ r +
                ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k)) ≤
            2 + 4 * C_exp := by
          have hstep : ∀ r : ℕ,
              ymExpect4D G s β (cube4 M)
                (fun W ↦ (1 / 2 : ℝ) ^ r +
                  ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k) ≤
                (1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ r * (2 * C_exp) := by
            intro r
            have hc_t2 : Continuous (fun W : Link4D (cube4 M) → G ↦
                ((2 : ℝ) ^ (k - 1) * Z_i W) ^ r / (r.factorial : ℝ) ^ k) :=
              (((continuous_const.mul hZ_cont).pow r).div_const _)
            rw [ymExpect4D_add G hs β (cube4 M) continuous_const hc_t2,
              ymExpect4D_const G hs β (cube4 M) ((1 / 2 : ℝ) ^ r)]
            linarith [hterm_r r]
          calc (∑ r ∈ Finset.range N_tr, _)
              ≤ ∑ r ∈ Finset.range N_tr, ((1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ r * (2 * C_exp)) :=
                Finset.sum_le_sum fun r _ ↦ hstep r
            _ = (∑ r ∈ Finset.range N_tr, (1 / 2 : ℝ) ^ r) * (1 + 2 * C_exp) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
            _ ≤ 2 * (1 + 2 * C_exp) :=
                mul_le_mul_of_nonneg_right (hgeom N_tr) (by linarith)
            _ = 2 + 4 * C_exp := by ring
        linarith
      have hhas : HasSum (fun r : ℕ ↦ (B_Z ^ (1 / (k : ℝ))) ^ r / (r.factorial : ℝ))
          (Real.exp (B_Z ^ (1 / (k : ℝ)))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      have htail0 : Tendsto
          (fun N_tr : ℕ ↦ Real.exp (B_Z ^ (1 / (k : ℝ))) -
            ∑ r ∈ Finset.range N_tr, (B_Z ^ (1 / (k : ℝ))) ^ r / (r.factorial : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto
            (fun N_tr : ℕ ↦ Real.exp (B_Z ^ (1 / (k : ℝ))) -
              ∑ r ∈ Finset.range N_tr, (B_Z ^ (1 / (k : ℝ))) ^ r / (r.factorial : ℝ))
            atTop (𝓝 (Real.exp (B_Z ^ (1 / (k : ℝ))) - Real.exp (B_Z ^ (1 / (k : ℝ))))) :=
          tendsto_const_nhds.sub hhas.tendsto_sum_nat
        rwa [sub_self] at h1
      have htend : Tendsto
          (fun N_tr : ℕ ↦ (2 + 4 * C_exp) +
            (Real.exp (B_Z ^ (1 / (k : ℝ))) -
              ∑ r ∈ Finset.range N_tr, (B_Z ^ (1 / (k : ℝ))) ^ r / (r.factorial : ℝ)))
          atTop (𝓝 ((2 + 4 * C_exp) + 0)) :=
        tendsto_const_nhds.add htail0
      rw [add_zero] at htend
      exact ge_of_tendsto htend (Eventually.of_forall hN_tr)
    -- Convexity of `Real.exp`: `exp (∑ i, Y i W) ≤ (1 / n) * ∑ i, exp (n * Y i W)`
    have hpt_exp : ∀ W : Link4D (cube4 M) → G,
        Real.exp (∑ i : Fin n, Y i W) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp ((n : ℝ) * Y i W) := by
      intro W
      set S_Y : ℝ := ∑ i : Fin n, Y i W
      have hper : ∀ i : Fin n,
          (n : ℝ) * Y i W - S_Y + 1 ≤
            Real.exp ((n : ℝ) * Y i W) * Real.exp (-S_Y) := fun i ↦ by
        have h1 := Real.add_one_le_exp ((n : ℝ) * Y i W - S_Y)
        rwa [sub_eq_add_neg, Real.exp_add] at h1
      have hsum_le := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦ hper i
      have hlhs_eq : (∑ i : Fin n, ((n : ℝ) * Y i W - S_Y + 1)) = (n : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        dsimp only [S_Y]; ring
      rw [hlhs_eq, ← Finset.sum_mul] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Real.exp_pos S_Y).le)
      have hl : ((n : ℝ)⁻¹ * Real.exp S_Y) * (n : ℝ) = Real.exp S_Y := by
        field_simp [hn_pos.ne']
      have hr : ((n : ℝ)⁻¹ * Real.exp S_Y) *
            ((∑ i : Fin n, Real.exp ((n : ℝ) * Y i W)) * Real.exp (-S_Y)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp ((n : ℝ) * Y i W) := by
        calc ((n : ℝ)⁻¹ * Real.exp S_Y) *
              ((∑ i : Fin n, Real.exp ((n : ℝ) * Y i W)) * Real.exp (-S_Y))
            = (n : ℝ)⁻¹ * (∑ i : Fin n, Real.exp ((n : ℝ) * Y i W)) *
                (Real.exp S_Y * Real.exp (-S_Y)) := by ring
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp ((n : ℝ) * Y i W) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rwa [hl, hr] at hmul
    have hc_avg_exp : Continuous (fun W : Link4D (cube4 M) → G ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp ((n : ℝ) * Y i W)) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        Real.continuous_exp.comp (continuous_const.mul (hY_cont i)))
    have hmono_n := ymExpect4D_mono G hs β (cube4 M) hexp_sum_cont hc_avg_exp hpt_exp
    rw [ymExpect4D_const_mul G s β (cube4 M) (n : ℝ)⁻¹,
      Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
        (fun (i : Fin n) (W : Link4D (cube4 M) → G) ↦ Real.exp ((n : ℝ) * Y i W))
        (fun i _ ↦ Real.continuous_exp.comp (continuous_const.mul (hY_cont i)))] at hmono_n
    have havg_le : (n : ℝ)⁻¹ *
          (∑ i : Fin n, ymExpect4D G s β (cube4 M) (fun W ↦ Real.exp ((n : ℝ) * Y i W))) ≤
        2 + 4 * C_exp := by
      calc (n : ℝ)⁻¹ * (∑ i : Fin n, _)
          ≤ (n : ℝ)⁻¹ * (∑ _i : Fin n, (2 + 4 * C_exp)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsingle_exp i)
              (inv_nonneg.mpr hn_pos.le)
        _ = 2 + 4 * C_exp := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
    have hpow_ge : 2 + 4 * C_exp ≤ (2 + 4 * C_exp) ^ n :=
      le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 + 4 * C_exp) (by omega : n ≠ 0)
    exact (hmono_n.trans havg_le).trans hpow_ge
  · -- Conjunct 6: empty complement indicator expectation is `0`
    have h0 : (Set.univᶜ : Set (Link4D (cube4 M) → G)).indicator (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ 0 := by
      simp
    rw [h0, ymExpect4D_const G hs β (cube4 M) 0]

/-- **`MSTW3c` (`sun_subtractedPlaqCombo_subWeibull_mgf_evenBox`).**
    Unconditional `SUNGroup N_c` specialization of `MSTW3b` on even tori `cube4 M`
    (`M = 2 * n_side`, `2 ≤ n_side`) via `GD3d` (`C_exp = exp (25 * N_c^2)`, `θ = 1`) at all
    `β > 0`. -/
theorem sun_subtractedPlaqCombo_subWeibull_mgf_evenBox
    (N_c : ℕ) {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β)
    {w : DisplacedPlaqMonomial4D} (hw1 : 1 ≤ w.length)
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (M_lat : ℕ → ℕ) [∀ m, NeZero (M_lat m)]
    (m : ℕ) (hβm : β_G m = β) (hMm : M_lat m = M)
    {R n : ℕ} (hR1 : 1 ≤ R) (hn1 : 1 ≤ n) {c_w : ℝ} (hcw_pos : 0 < c_w)
    (hwin : ((2 * n : ℕ) : ℝ) ^ w.length * (768 * (w.length : ℝ) ^ w.length) *
        (R : ℝ) ^ (4 * w.length) ≤ c_w * β ^ w.length)
    (σ : Fin n → Site4D (cube4 M)) :
    let s := charPlaq (SUNGroup N_c) (sunFundRep N_c)
    let T := meanSubtractedTunedTower4D s M_lat a_lat β_G z_diag z_off z_tr
      ha_pos hβ_pos hzd_pos hzo_pos
    ∃ (G_joint : Set (Link4D (cube4 M) → SUNGroup N_c))
      (Y : Fin n → (Link4D (cube4 M) → SUNGroup N_c) → ℝ),
      MeasurableSet G_joint ∧
      (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
      (∀ i : Fin n, ∀ U ∈ G_joint,
        |annulusCondCentred (SUNGroup N_c) s β M R
            (displacedPlaqCombo s w (T.polyMix w m)) (σ i) U| ≤
          c_w * ((R : ℝ)⁻¹) ^ (4 * w.length) * (Y i U) ^ w.length) ∧
      Integrable
        (fun U ↦ wilsonBoltzmann4D s β U *
          G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
        (linkHaar4D (SUNGroup N_c) (cube4 M)) ∧
      ymExpect4D (SUNGroup N_c) s β (cube4 M)
        (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
          (2 + 4 * Real.exp (25 * ((N_c : ℝ) ^ 2))) ^ n ∧
      ymExpect4D (SUNGroup N_c) s β (cube4 M)
        (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 0 := by
  set s := charPlaq (SUNGroup N_c) (sunFundRep N_c)
  have hs_cont : Continuous s := continuous_charPlaq (SUNGroup N_c) (sunFundRep N_c)
  have hs_conj := charPlaq_conj (SUNGroup N_c) (sunFundRep N_c)
  have hs_inv := charPlaq_inv (SUNGroup N_c) (sunFundRep N_c)
  have hs1 : s 1 = (N_c : ℝ) := charPlaq_one_dim (sunFundRep N_c)
  have habs : ∀ u : SUNGroup N_c, |s u| ≤ s 1 := fun u ↦ by
    rw [hs1]; exact abs_charPlaq_le_dim (SUNGroup N_c) (sunFundRep N_c) u
  have hC1 : 1 ≤ Real.exp (25 * ((N_c : ℝ) ^ 2)) :=
    Real.one_le_exp (by positivity)
  have hwin1 : ((2 * n : ℕ) : ℝ) ^ w.length * (768 * (w.length : ℝ) ^ w.length) *
      (R : ℝ) ^ (4 * w.length) ≤ c_w * (1 * β) ^ w.length := by
    rwa [one_mul]
  exact (subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf hs_cont hs_conj hs_inv habs
    zero_lt_one hβ hC1 (fun p ↦ sun_evenBox_plaq_exp_le_mstw N_c hn2 hM hβ p) hw1
    a_lat β_G z_diag z_off z_tr ha_pos hβ_pos hzd_pos hzo_pos M_lat m hβm hMm).2
    hR1 hn1 hcw_pos hwin1 σ

/-- **`MSTW3d` (`subtractedPlaqCombo_zero_beta_mgf_eq_one`).**
    Degenerate `β = 0` check: on `cube4 M` when `plaqWordRadius w + 4 ≤ R` (`1 ≤ R`),
    `annulusCondCentred` of `displacedPlaqCombo` on `meanSubtractedTunedTower4D` vanishes
    identically at `β = 0`, and `Y = 0` gives `ymExpect4D ... (exp (∑ i, Y i)) = 1`. -/
theorem subtractedPlaqCombo_zero_beta_mgf_eq_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (hs : Continuous s)
    (M : ℕ) [NeZero M] (w : DisplacedPlaqMonomial4D)
    {R : ℕ} (hR : plaqWordRadius w + 4 ≤ R)
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (M_lat : ℕ → ℕ) [∀ m, NeZero (M_lat m)] (m : ℕ) :
    let T := meanSubtractedTunedTower4D s M_lat a_lat β_G z_diag z_off z_tr
      ha_pos hβ_pos hzd_pos hzo_pos
    (∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      annulusCondCentred G s 0 M R (displacedPlaqCombo s w (T.polyMix w m)) z U = 0) ∧
    ymExpect4D G s 0 (cube4 M) (fun _ ↦ Real.exp 0) = 1 := by
  set T := meanSubtractedTunedTower4D s M_lat a_lat β_G z_diag z_off z_tr
    ha_pos hβ_pos hzd_pos hzo_pos
  have hcont : ∀ z : Site4D (cube4 M),
      Continuous (displacedPlaqCombo s w (T.polyMix w m) z) :=
    fun z ↦ continuous_displacedPlaqCombo_mstw hs w (T.polyMix w m) z
  have hsh_mon : ∀ (u : DisplacedPlaqMonomial4D) (x v : Site4D (cube4 M))
      (U : Link4D (cube4 M) → G),
      displacedPlaqMonomial s u (x + v) (shiftConfig v U) = displacedPlaqMonomial s u x U := by
    intro u x v U
    induction u with
    | nil => rfl
    | cons it rest ihr =>
        change s (orientedPlaqHolonomy4D (shiftConfig v U)
              (x + v + idxSite (cube4 M) it.1) it.2.1 it.2.2) *
            displacedPlaqMonomial s rest (x + v) (shiftConfig v U) =
          s (orientedPlaqHolonomy4D U (x + idxSite (cube4 M) it.1) it.2.1 it.2.2) *
            displacedPlaqMonomial s rest x U
        have hadd : x + v + idxSite (cube4 M) it.1 =
            (x + idxSite (cube4 M) it.1) + v := by abel
        rw [hadd, orientedPlaq_shift_mstw, ihr]
  have hshift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      displacedPlaqCombo s w (T.polyMix w m) (x + v) (shiftConfig v U) =
        displacedPlaqCombo s w (T.polyMix w m) x U := by
    intro x v U
    unfold displacedPlaqCombo
    rw [hsh_mon w x v U]
    congr 1
    have hmap : ((T.polyMix w m).map fun q ↦
          q.1 * displacedPlaqMonomial s q.2 (x + v) (shiftConfig v U)) =
        ((T.polyMix w m).map fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U) :=
      List.map_congr_left fun q _ ↦ by rw [hsh_mon q.2 x v U]
    rw [hmap]
  have hloc_mon : ∀ (u : DisplacedPlaqMonomial4D) (z : Site4D (cube4 M))
      {r : ℕ}, plaqWordRadius u ≤ r →
      ∀ (U₁ U₂ : Link4D (cube4 M) → G),
        (∀ e : Link4D (cube4 M), ballLinkPred M r z e → U₁ e = U₂ e) →
        displacedPlaqMonomial s u z U₁ = displacedPlaqMonomial s u z U₂ := by
    intro u z r hrad U₁ U₂ hU
    induction u with
    | nil => rfl
    | cons it rest ihr =>
        rcases it with ⟨δ, a, b⟩
        have h1 : (∑ α : Fin 4, (δ α).natAbs) + 1 ≤ r := (le_max_left _ _).trans hrad
        have h2 : plaqWordRadius rest ≤ r := (le_max_right _ _).trans hrad
        change s (orientedPlaqHolonomy4D U₁ (z + idxSite (cube4 M) δ) a b) *
              displacedPlaqMonomial s rest z U₁ =
            s (orientedPlaqHolonomy4D U₂ (z + idxSite (cube4 M) δ) a b) *
              displacedPlaqMonomial s rest z U₂
        rw [ihr h2]
        congr 2
        have hnear_base : SiteNear4D (cube4 M) r z (z + idxSite (cube4 M) δ) := by
          refine ⟨δ, fun α ↦ ?_, fun α ↦ rfl⟩
          have hsingle : (δ α).natAbs ≤ ∑ β : Fin 4, (δ β).natAbs :=
            Finset.single_le_sum (f := fun β : Fin 4 ↦ (δ β).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
          have hnat : ((δ α).natAbs : ℤ) = |δ α| := Int.natCast_natAbs (δ α)
          omega
        have hnear_sh : ∀ c : Fin 4,
            SiteNear4D (cube4 M) r z (shiftSite4D (z + idxSite (cube4 M) δ) c) := by
          intro c
          refine ⟨Function.update δ c (δ c + 1), fun α ↦ ?_, fun α ↦ ?_⟩
          · by_cases hα : α = c
            · subst hα
              simp only [Function.update_self]
              have htri : (δ α + 1).natAbs ≤ (δ α).natAbs + 1 := Int.natAbs_add_le (δ α) 1
              have hsingle : (δ α).natAbs ≤ ∑ β : Fin 4, (δ β).natAbs :=
                Finset.single_le_sum (f := fun β : Fin 4 ↦ (δ β).natAbs)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
              have hnat1 : ((δ α + 1).natAbs : ℤ) = |δ α + 1| := Int.natCast_natAbs (δ α + 1)
              omega
            · simp only [Function.update_of_ne hα]
              have hsingle : (δ α).natAbs ≤ ∑ β : Fin 4, (δ β).natAbs :=
                Finset.single_le_sum (f := fun β : Fin 4 ↦ (δ β).natAbs)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
              have hnat : ((δ α).natAbs : ℤ) = |δ α| := Int.natCast_natAbs (δ α)
              omega
          · by_cases hα : α = c
            · subst hα
              simp only [shiftSite4D, idxSite, Function.update_self, Pi.add_apply, Int.cast_add,
                Int.cast_one]
              abel
            · simp [shiftSite4D, idxSite, hα]
        unfold orientedPlaqHolonomy4D
        rw [hU (z + idxSite (cube4 M) δ, a) (siteNear4D_imp_torusInfDist_le hnear_base),
          hU (shiftSite4D (z + idxSite (cube4 M) δ) a, b)
            (siteNear4D_imp_torusInfDist_le (hnear_sh a)),
          hU (shiftSite4D (z + idxSite (cube4 M) δ) b, a)
            (siteNear4D_imp_torusInfDist_le (hnear_sh b)),
          hU (z + idxSite (cube4 M) δ, b) (siteNear4D_imp_torusInfDist_le hnear_base)]
  have hloc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) →
      displacedPlaqCombo s w (T.polyMix w m) z U₁ =
        displacedPlaqCombo s w (T.polyMix w m) z U₂ := by
    intro z U₁ U₂ hU
    unfold displacedPlaqCombo
    rw [hloc_mon w z ((Nat.le_add_right _ 4).trans hR) U₁ U₂ hU]
    congr 1
    have hmap : ((T.polyMix w m).map fun q ↦ q.1 * displacedPlaqMonomial s q.2 z U₁) =
        ((T.polyMix w m).map fun q ↦ q.1 * displacedPlaqMonomial s q.2 z U₂) := by
      refine List.map_congr_left fun q hq ↦ ?_
      have hrad_q : plaqWordRadius q.2 ≤ R := (T.hPolyMix_rad w m q hq).trans hR
      rw [hloc_mon q.2 z hrad_q U₁ U₂ hU]
    rw [hmap]
  refine ⟨fun z U ↦ ?_, ?_⟩
  · set ψ := displacedPlaqCombo s w (T.polyMix w m)
    have hmean_z : fieldMean s 0 (cube4 M) ψ = ymExpect4D G s 0 (cube4 M) (ψ z) :=
      (mean_site (G := G) 0 hshift z).symm
    have hball_eq : ∀ r : ℕ, R ≤ r → ∀ W : Link4D (cube4 M) → G,
        ballCondExpect G s 0 M r z (ψ z) W = ymExpect4D G s 0 (cube4 M) (ψ z) := by
      intro r hr W
      have hconst_W : ∀ V : Link4D (cube4 M) → G,
          ballCondExpect G s 0 M r z (ψ z) V = ballCondExpect G s 0 M r z (ψ z) W := by
        intro V
        unfold ballCondExpect ballCondPartition
        have hB0 : ∀ X : Link4D (cube4 M) → G, wilsonBoltzmann4D s 0 X = 1 := fun X ↦ by
          unfold wilsonBoltzmann4D wilsonAction4D; simp
        have hψ_patch : ∀ u_in : Subtype (ballLinkPred M r z) → G,
            ψ z (patchBallLinks M r z u_in V) = ψ z (patchBallLinks M r z u_in W) :=
          fun u_in ↦ hloc z _ _ fun e heR ↦ by
            have her : ballLinkPred M r z e := le_trans heR hr
            simp [patchBallLinks, her]
        simp_rw [hB0, hψ_patch]
      have htow := ymExpect4D_mul_ballCondExpect_eq G hs 0 (M := M) (r := r) z
        (G_ext := fun _ ↦ (1 : ℝ)) (Φ := ψ z) continuous_const (hcont z) (fun _ _ _ ↦ rfl)
      simp only [one_mul] at htow
      have hfn_c : ballCondExpect G s 0 M r z (ψ z) =
          fun _ ↦ ballCondExpect G s 0 M r z (ψ z) W :=
        funext hconst_W
      rw [hfn_c, ymExpect4D_const G hs 0 (cube4 M)] at htow
      exact htow.symm
    unfold annulusCondCentred
    rw [hmean_z]
    convert mul_zero _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hball_eq (R + j.1) (Nat.le_add_right R j.1) U, sub_self]
  · simp only [Real.exp_zero]
    exact ymExpect4D_const G hs 0 (cube4 M) 1

/-! ## Section 4. Free-Base-Tower Class Welds into `FreeBaseTowerClassLayer3BAtLatticeLimitHyp` -/

local instance mstwTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- **`MSTW4a` (`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`).**
    Root 846's 13-clause Free-Base-Tower Class reduction (`#6–#9, #13, #39–#46` of `FBTC2b`)
    packaged at every lattice limit `(ν, S)` of a two-loop schedule, admitting any free or tuned
    base tower `b : CurvatureRenormTower4D` (in particular `meanSubtractedTunedTower4D`) and any
    UV exponent map `p_uv` without asking the 33 non-dynamical clauses. -/
def FreeBaseTowerClassLayer3BAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ∃ (b : CurvatureRenormTower4D) (z_tr : ℝ) (p_uv : FullChannelIdx4D → ℕ)
      (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
      (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
      (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
      (q_norm : ℕ) (r_base : ℝ) (E_ope : OPERemainderExponent4D)
      (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → FullChannelIdx4D)
      (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
      (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ)
      (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
      (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
      (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
      z_tr ≠ 0 ∧
      Tendsto b.Z_trace_mix atTop (𝓝 z_tr) ∧
      HasPolyBoundedRenormMultipliers4D
        (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b ∧
      IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
        (twoLoopSpacing ℓ_conf M₁) b p_uv nonTagBijectiveEmbed ∧
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (αs i) m)
                    (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : FullSectorIdx4D, Fin (fullSecDim4D s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (fullBasisChan4D (us i))))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                  (fullBasisChan4D (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (fullSecDim4D (us i).1)),
              ((∏ i : Fin n, fullDso4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (fullBasisChan4D ⟨(us i).1, js i⟩)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (fullBasisChan4D ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)) (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            v_0mp ≤ kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
                ![centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D .pseudoscalar0mp) m),
                  centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D .pseudoscalar0mp) m)]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            v_st ≤ kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
                ![centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D (.stress2pp 0 1)) m),
                  centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D (.stress2pp 0 1)) m)]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n,
                kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪mcGNSVacuum
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedTag4D .scalar0pp) f +
                  c₁ • mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ_i : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ_i ν_idx • mcGNSChannelState
                      (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                      (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                      (embedTag4D (.stress2pp μ_i ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪mcGNSVacuum
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D w) f⟫_ℂ = 0 ∧
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f -
                ⟪mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                  mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedLoopPoly4D p) f⟫_ℂ •
                  mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪mcGNSVacuum
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤
                ‖mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f‖) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D,
                ⟪mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                  mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            Tendsto (fun R_idx : ℕ ↦
              ⟪mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                  (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
              atTop
              (𝓝 ⟪mcGNSState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                  Complex.I • mcGNSState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    s βs
                    (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                      (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2)
              ((twoLoopTorusSide M₁ K m_idx : ℝ) * twoLoopSpacing ℓ_conf M₁ m_idx / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) (n + 2)
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                      (p_uv ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i)))
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx))
                  x : ℝ) : ℂ) -
              ((if a' = .scalar0pp ∧ b' = .scalar0pp then
                  (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
                else offScalarIdentityC a' b' z) *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) n
                    (fun j ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^ (p_uv (γs j)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (γs j) m_idx))
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (n + 1)
                    (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                        (p_uv ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                        ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i) m_idx))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)

/-- **`MSTW4b` (`FreeBaseTowerClassLayer3BAtLatticeLimitHyp`).**
    Sequence-form lattice-limit wrapper of `FreeBaseTowerClassLayer3BAtScheduleLimitHyp`: holds at
    every two-loop decomposition `β_lat = twoLoopBetaSchedule G L β_cross δβ`. -/
def FreeBaseTowerClassLayer3BAtLatticeLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ (β_cross : ℝ) (δβ : ℕ → ℝ), β_lat = twoLoopBetaSchedule G L β_cross δβ →
    FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K

/-- **`MSTW4c` (`primitiveAtLatticeLimit_of_freeBaseTowerClass`).**
    Welds `FreeBaseTowerClassLayer3BAtLatticeLimitHyp` directly into
    `PrimitiveLayer3BAtLatticeLimitHyp` (`PLR1b`) via Root 846's `FBTC2b`
    (`layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`), discharging all
    33 non-dynamical clauses across every lattice limit. -/
theorem primitiveAtLatticeLimit_of_freeBaseTowerClass
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hfb : FreeBaseTowerClassLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat) :
    PrimitiveLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat := by
  intro β_cross δβ hβ_eq C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal
    hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨b, z_tr, p_uv, γ_lf, M_mgf, r_UV, L_weib, c_weib,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hwired,
    h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
    hfb β_cross δβ hβ_eq hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  refine layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses F_sc L F_faith
    hplaq hℓ hz_ne M₁ β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K hK_top ν hC₀ S
    hlaws ho4 hreal b hZ_tr hpoly p_uv hwired γ_lf M_mgf r_UV L_weib c_weib
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
    offScalarIdentityC wilsonC logPower ampBound C_ope
    ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, ?_⟩
  intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
  obtain ⟨ε_ope, hε0, hev⟩ := h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
  refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
  have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a' b') z) =
      (if a' = .scalar0pp ∧ b' = .scalar0pp then
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
      else offScalarIdentityC a' b' z) := by
    by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
  rw [hcid]
  exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7

/-- **`MSTW4d` (`clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B`).**
    Welds Root 883's ultraviolet-window-only finish line (`RBSH4`, zero shells past `δ_uv / 16`,
    zero `FarGeometryIncrementHyp`) directly to `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`,
    admitting `meanSubtractedTunedTower4D` (`MSTW1d`) along `dyadicLastColdSchedule`. -/
theorem clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ} (hM : 0 < M)
    (hstep : ∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75)
    (huv_span : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hfb3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
  clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_layer3B L hfaith F_faith hℓ hM hstep
    huv_span (fun K hK_top hKm ↦ Or.inl
      (primitiveAtLatticeLimit_of_freeBaseTowerClass L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl F_faith hℓ M₀ hK_top
        (dyadicLastColdSchedule G L M₀) (hfb3B K hK_top hKm)))

end

end Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
