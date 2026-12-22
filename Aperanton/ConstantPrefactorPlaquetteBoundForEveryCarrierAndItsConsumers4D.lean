/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D
import Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

/-!
# The constant-prefactor plaquette bound for every carrier, and its consumers

The order of work of 2026-12-19, item 38: the source estimates of the test case, for the chosen
carrier of every group.  The field supplied is the constant-prefactor bound of the deficit of
one plaquette,

    E exp (θ β (s 1 − s (U_p))) ≤ C_exp    at every plaquette of an even cube and every β > 0,

the hypothesis `hexp` of `plaqDeficit_moments_of_const_exp_bound`,
`plaqCubeCell_and_centered_moments_of_const_exp_bound`,
`annulus_expMoment_le_four_mul_of_const_exp_bound` and
`spanningCutSet_mgf_pure_linear_beta_radii`, the hypothesis `hexp_even` of
`coldPair_mgf_of_radii_above_pure_linear_beta` (`LogFreePlaquetteMomentsAndCouplingRadii4D`),
and the hypothesis `hexp` of `subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf`
(`MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D`).  Those modules hold it for SU(2) and
for SU(n).  Here it is held for the plaquette function of every continuous unitary
representation of every compact group, with `θ = 1` and `C_exp = exp (25 d²)`
(`carrier_const_exp_cube`, `carrier_hexp_even`), from `carrier_exp_plaquette_deficit_le`.

With it, for every unitary carrier of dimension `d` on every even cube of side at least four
and at every coupling `β > 0`, with no logarithm of the coupling:

* `carrier_plaqDeficit_moments`: the mean of the power `k` of the deficit of one plaquette is
  at most `exp (25 d²) β^(−k) k!`;
* `carrier_cube_moments`: the moments of one less the cube field, and of the cube field less
  its mean, are at most `exp (25 d²) (d β)^(−k) k!` and twice that;
* `carrier_stress_moment_dichotomy`: the moments of the stress field are at most
  `exp (25 d²) (3/(d β))^k k!`, and those of the stress field times `z β` at most
  `exp (25 d²) (3 |z|/d)^k k!`, a bound that does not depend on the coupling;
* `carrier_subtractedPlaqCombo_subWeibull_mgf_evenBox`: the six conjuncts of the bound of the
  separated annulus means of the subtracted words of the tuned tower, in the window
  `(2n)^k 768 k^k R^(4k) ≤ c_w β^k`, with the constant `(2 + 4 exp (25 d²))^n`;
* `carrier_coldPair_mgf`: for a faithful carrier, the cold-pair bound of the annulus at every
  radius from the radii above the crossover alone.

For the fundamental carrier of SU(n) the third and the fourth are
`sun_stress_moment_dichotomy_unscaled_vs_tuned` and
`sun_subtractedPlaqCombo_subWeibull_mgf_evenBox`.  For a general faithful carrier
`All20SubtractedTowerWeibullAndLastColdMultiplierDischarge4D` holds the same statements at
`β ≥ 1` with `β / (1 + log β)` in the place of `β`.
-/
namespace Aperanton.ConstantPrefactorPlaquetteBoundForEveryCarrierAndItsConsumers4D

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
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D
  (carrier_exp_plaquette_deficit_le third_axis)

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}

/-- The constant-prefactor bound of the deficit of one plaquette on an even cube, typed as the
hypothesis `hexp` of the consumers, with `θ = 1` and `C_exp = exp (25 d²)`. -/
theorem carrier_const_exp_cube (R : ContUnitaryRep G d)
    {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β) (p : Plaquette4D (cube4 M)) :
    ymExpect4D G (charPlaq G R) β (cube4 M)
      (fun U ↦ Real.exp (1 * β *
        (charPlaq G R 1 - charPlaq G R (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * ((d : ℝ) ^ 2)) := by
  obtain ⟨ρ, hρ1, hρ2⟩ := third_axis p.2.1.1 p.2.1.2
  have hN1 : cube4 M p.2.1.1 = 2 * n_side := hM
  have hN2 : cube4 M p.2.1.2 = 2 * n_side := hM
  have hNρ : 2 ≤ cube4 M ρ := by change 2 ≤ M; omega
  have hs1 : charPlaq G R 1 = (d : ℝ) := charPlaq_one_dim R
  rw [one_mul, hs1]
  exact carrier_exp_plaquette_deficit_le R p hN1 hn2 hN2 hn2 ρ hρ1 hρ2 hNρ hβ hβ.le le_rfl

/-- The moments of the deficit of one plaquette at the thermal level, at every order. -/
theorem carrier_plaqDeficit_moments (R : ContUnitaryRep G d)
    {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β) (p : Plaquette4D (cube4 M)) (k : ℕ) :
    ymExpect4D G (charPlaq G R) β (cube4 M)
      (fun U ↦ (charPlaq G R 1 - charPlaq G R (plaquetteHolonomy4D U p)) ^ k) ≤
      Real.exp (25 * ((d : ℝ) ^ 2)) * (1 / (1 * β)) ^ k * (k.factorial : ℝ) := by
  have h1 : charPlaq G R 1 = (d : ℝ) := charPlaq_one_dim R
  have hle : ∀ u : G, charPlaq G R u ≤ charPlaq G R 1 := fun u ↦ by
    rw [h1]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G R u)
  exact plaqDeficit_moments_of_const_exp_bound G (continuous_charPlaq G R) hle
    zero_lt_one hβ p (carrier_const_exp_cube R hn2 hM hβ p) k

/-- The moments of one less the cube field, and of the cube field less its mean. -/
theorem carrier_cube_moments (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β) (x : Site4D (cube4 M)) {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ |1 - plaqCubeCellField (charPlaq G R) x U| ^ k) ≤
      Real.exp (25 * ((d : ℝ) ^ 2)) * (1 / (charPlaq G R 1 * 1 * β)) ^ k *
        (k.factorial : ℝ) ∧
    ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ |plaqCubeCellField (charPlaq G R) x U -
          fieldMean (charPlaq G R) β (cube4 M) (plaqCubeCellField (charPlaq G R))| ^ k) ≤
      (2 * Real.exp (25 * ((d : ℝ) ^ 2))) * (1 / (charPlaq G R 1 * 1 * β)) ^ k *
        (k.factorial : ℝ) := by
  have h1 : charPlaq G R 1 = (d : ℝ) := charPlaq_one_dim R
  have habs : ∀ u : G, |charPlaq G R u| ≤ charPlaq G R 1 := fun u ↦ by
    rw [h1]
    exact abs_charPlaq_le_dim G R u
  have hs1 : 0 < charPlaq G R 1 := by
    rw [h1]
    exact Nat.cast_pos.mpr (by omega)
  exact plaqCubeCell_and_centered_moments_of_const_exp_bound G (continuous_charPlaq G R) habs hs1
    zero_lt_one hβ (Real.exp_pos _).le (fun p ↦ carrier_const_exp_cube R hn2 hM hβ p) x hk

/-- The moments of the stress field, and of the stress field times `z β`, for every unitary
carrier: the second bound does not depend on the coupling. -/
theorem carrier_stress_moment_dichotomy (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
    {β : ℝ} (hβ : 0 < β) (z_s : ℝ)
    (μ ν : Fin 4) (x : Site4D (cube4 M)) {k : ℕ} (hk : 1 ≤ k) :
    let s := charPlaq G R
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |plaqStressTensorField s μ ν x U| ^ k) ≤
      Real.exp (25 * ((d : ℝ) ^ 2)) * (3 / ((d : ℝ) * β)) ^ k * (k.factorial : ℝ) ∧
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |(z_s * β) * plaqStressTensorField s μ ν x U| ^ k) ≤
      Real.exp (25 * ((d : ℝ) ^ 2)) * (3 * |z_s| / (d : ℝ)) ^ k * (k.factorial : ℝ) := by
  set s := charPlaq G R
  have hs_cont : Continuous s := continuous_charPlaq G R
  have hs1 : s 1 = (d : ℝ) := charPlaq_one_dim R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs1_pos : 0 < s 1 := by rwa [hs1]
  have habs_s : ∀ u : G, |s u| ≤ s 1 := fun u ↦ by
    rw [hs1]; exact abs_charPlaq_le_dim G R u
  have hlfpm := (plaqCubeCell_and_centered_moments_of_const_exp_bound G
    hs_cont habs_s hs1_pos zero_lt_one hβ (Real.exp_pos _).le
    (fun p ↦ carrier_const_exp_cube R hn2 hM hβ p) x hk).1
  have hpt : ∀ U : Link4D (cube4 M) → G,
      |plaqStressTensorField s μ ν x U| ^ k ≤
        (3 : ℝ) ^ k * |1 - plaqCubeCellField s x U| ^ k := fun U ↦ by
    have hm := (abs_plaqDual_and_plaqStress_le_plaqCubeDeficit hd R x U).2 μ ν
    have hle_abs : 3 * (1 - plaqCubeCellField s x U) ≤ 3 * |1 - plaqCubeCellField s x U| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    exact (pow_le_pow_left₀ (abs_nonneg _) (hm.trans hle_abs) k).trans_eq (mul_pow _ _ _)
  have hT_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      |plaqStressTensorField s μ ν x U| ^ k) :=
    ((continuous_plaqStressTensorField hs_cont μ ν x).abs).pow k
  have hF_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      (3 : ℝ) ^ k * |1 - plaqCubeCellField s x U| ^ k) :=
    continuous_const.mul
      (((continuous_const.sub (continuous_plaqCubeCellField hs_cont x)).abs).pow k)
  have hmono := ymExpect4D_mono G hs_cont β (cube4 M) hT_cont hF_cont hpt
  rw [ymExpect4D_const_mul G s β (cube4 M) ((3 : ℝ) ^ k)] at hmono
  have hunscaled : ymExpect4D G s β (cube4 M)
      (fun U ↦ |plaqStressTensorField s μ ν x U| ^ k) ≤
      Real.exp (25 * ((d : ℝ) ^ 2)) * (3 / ((d : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
    have hmul := (hmono.trans (mul_le_mul_of_nonneg_left hlfpm (by positivity)))
    rw [hs1, mul_one] at hmul
    have halg : (3 : ℝ) ^ k *
          (Real.exp (25 * ((d : ℝ) ^ 2)) * (1 / ((d : ℝ) * β)) ^ k * (k.factorial : ℝ)) =
        Real.exp (25 * ((d : ℝ) ^ 2)) * (3 / ((d : ℝ) * β)) ^ k * (k.factorial : ℝ) := by
      calc (3 : ℝ) ^ k *
            (Real.exp (25 * ((d : ℝ) ^ 2)) * (1 / ((d : ℝ) * β)) ^ k * (k.factorial : ℝ))
          = Real.exp (25 * ((d : ℝ) ^ 2)) * ((3 : ℝ) ^ k * (1 / ((d : ℝ) * β)) ^ k) *
              (k.factorial : ℝ) := by ring
        _ = Real.exp (25 * ((d : ℝ) ^ 2)) * (3 / ((d : ℝ) * β)) ^ k *
              (k.factorial : ℝ) := by rw [← mul_pow, mul_one_div]
    exact hmul.trans_eq halg
  refine ⟨hunscaled, ?_⟩
  have hfun : (fun U : Link4D (cube4 M) → G ↦
      |(z_s * β) * plaqStressTensorField s μ ν x U| ^ k) =
      fun U ↦ (|z_s| * β) ^ k * |plaqStressTensorField s μ ν x U| ^ k := by
    funext U
    rw [abs_mul, abs_mul, abs_of_pos hβ, mul_pow]
  rw [hfun, ymExpect4D_const_mul G s β (cube4 M) ((|z_s| * β) ^ k)]
  have hmul2 := mul_le_mul_of_nonneg_left hunscaled
    (pow_nonneg (mul_nonneg (abs_nonneg z_s) hβ.le) k)
  have halg2 : (|z_s| * β) ^ k *
      (Real.exp (25 * ((d : ℝ) ^ 2)) * (3 / ((d : ℝ) ^ 1 * β)) ^ k * (k.factorial : ℝ)) =
      Real.exp (25 * ((d : ℝ) ^ 2)) * (3 * |z_s| / (d : ℝ)) ^ k * (k.factorial : ℝ) := by
    rw [pow_one]
    have hbase : (|z_s| * β) * (3 / ((d : ℝ) * β)) = 3 * |z_s| / (d : ℝ) := by
      field_simp [hd_pos.ne', hβ.ne']
    calc (|z_s| * β) ^ k *
          (Real.exp (25 * ((d : ℝ) ^ 2)) * (3 / ((d : ℝ) * β)) ^ k * (k.factorial : ℝ))
        = Real.exp (25 * ((d : ℝ) ^ 2)) *
            (((|z_s| * β) * (3 / ((d : ℝ) * β))) ^ k) * (k.factorial : ℝ) := by
          rw [mul_pow]; ring
      _ = Real.exp (25 * ((d : ℝ) ^ 2)) * (3 * |z_s| / (d : ℝ)) ^ k * (k.factorial : ℝ) := by
          rw [hbase]
  rw [pow_one] at halg2
  exact hmul2.trans_eq halg2

/-- The six conjuncts of the bound of the separated annulus means of the subtracted words of the
tuned tower, in the window with the coupling alone, for every unitary carrier. -/
theorem carrier_subtractedPlaqCombo_subWeibull_mgf_evenBox (Rp : ContUnitaryRep G d)
    {n_side M : ℕ} [NeZero M] (hn2 : 2 ≤ n_side) (hM : M = 2 * n_side)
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
    let s := charPlaq G Rp
    let T := meanSubtractedTunedTower4D s M_lat a_lat β_G z_diag z_off z_tr
      ha_pos hβ_pos hzd_pos hzo_pos
    ∃ (G_joint : Set (Link4D (cube4 M) → G))
      (Y : Fin n → (Link4D (cube4 M) → G) → ℝ),
      MeasurableSet G_joint ∧
      (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
      (∀ i : Fin n, ∀ U ∈ G_joint,
        |annulusCondCentred G s β M R
            (displacedPlaqCombo s w (T.polyMix w m)) (σ i) U| ≤
          c_w * ((R : ℝ)⁻¹) ^ (4 * w.length) * (Y i U) ^ w.length) ∧
      Integrable
        (fun U ↦ wilsonBoltzmann4D s β U *
          G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
        (linkHaar4D G (cube4 M)) ∧
      ymExpect4D G s β (cube4 M)
        (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
          (2 + 4 * Real.exp (25 * ((d : ℝ) ^ 2))) ^ n ∧
      ymExpect4D G s β (cube4 M)
        (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 0 := by
  set s := charPlaq G Rp
  have hs_cont : Continuous s := continuous_charPlaq G Rp
  have hs_conj := charPlaq_conj G Rp
  have hs_inv := charPlaq_inv G Rp
  have hs1 : s 1 = (d : ℝ) := charPlaq_one_dim Rp
  have habs : ∀ u : G, |s u| ≤ s 1 := fun u ↦ by
    rw [hs1]; exact abs_charPlaq_le_dim G Rp u
  have hC1 : 1 ≤ Real.exp (25 * ((d : ℝ) ^ 2)) :=
    Real.one_le_exp (by positivity)
  have hwin1 : ((2 * n : ℕ) : ℝ) ^ w.length * (768 * (w.length : ℝ) ^ w.length) *
      (R : ℝ) ^ (4 * w.length) ≤ c_w * (1 * β) ^ w.length := by
    rwa [one_mul]
  exact (subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf hs_cont hs_conj hs_inv habs
    zero_lt_one hβ hC1 (fun p ↦ carrier_const_exp_cube Rp hn2 hM hβ p) hw1
    a_lat β_G z_diag z_off z_tr ha_pos hβ_pos hzd_pos hzo_pos M_lat m hβm hMm).2
    hR1 hn1 hcw_pos hwin1 σ

/-- The hypothesis `hexp_even` of `coldPair_mgf_of_radii_above_pure_linear_beta`, for every
faithful carrier, with `θ = 1` and `C_exp = exp (25 d²)`. -/
theorem carrier_hexp_even (F : FaithfulGaugeCarrier G d) :
    ∀ (n M : ℕ) [NeZero M], 2 ≤ n → M = 2 * n → ∀ {β : ℝ}, 0 < β →
      ∀ p : Plaquette4D (cube4 M), ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (1 * β *
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
        Real.exp (25 * ((d : ℝ) ^ 2)) := by
  intro n M _ hn hM β hβ p
  exact carrier_const_exp_cube F.rep hn hM hβ p

/-- The cold-pair bound of the annulus at every radius from the radii above the crossover
alone, for every faithful carrier. -/
theorem carrier_coldPair_mgf (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ)
    {η C_ann₀ M_mgf : ℝ} (hC₀ : 0 < C_ann₀)
    (hM : 4 * Real.exp (25 * ((d : ℝ) ^ 2)) ≤ M_mgf)
    (hlarge : ∀ (M₁ : ℕ) [NeZero M₁], 2 ≤ M₁ → ∀ (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 0 < β →
      swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
        F.c_R * C_ann₀ * (d : ℝ) * 1 * β < 2 * (R : ℝ) ^ 4 →
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
            (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) :
    ∀ (M₁ : ℕ) [NeZero M₁], 2 ≤ M₁ → ∀ (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 0 < β →
      swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
            (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  coldPair_mgf_of_radii_above_pure_linear_beta G F ε₀ hC₀ (θ := 1)
    (C_exp := Real.exp (25 * ((d : ℝ) ^ 2))) zero_lt_one
    (Real.one_le_exp (by positivity)) hM (carrier_hexp_even F) hlarge

end
end Aperanton.ConstantPrefactorPlaquetteBoundForEveryCarrierAndItsConsumers4D
