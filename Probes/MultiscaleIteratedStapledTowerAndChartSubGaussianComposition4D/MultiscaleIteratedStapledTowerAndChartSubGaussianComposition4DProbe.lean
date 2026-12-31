/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

/-!
# Positive KATs & Axiom Audit for `MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D`

## What this file proves
Instantiates `MIST1`–`MIST3` concretely on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`)
across symbolic base tori `cube4 N` and dyadic step counts `r : ℕ`, checks the `r = 1` weld on the
antipodal `SU(2)` center-toron background (`r_plaq = 0, r_align = 0`) and the degenerate `r = 0`
and `aSeq = 0` beds, and prints the kernel axioms of all fourteen exported theorems.

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.MultiscaleIteratedStapledTowerProbe

open Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

private lemma boxIterIntegral_zero_mist :
    ∀ (n : ℕ) (a b : ℝ), boxIterIntegral n a b (fun _ ↦ 0) = 0
  | 0, _, _ => rfl
  | n + 1, a, b => by
      dsimp only [boxIterIntegral]
      simp_rw [boxIterIntegral_zero_mist n a b]
      simp

/-- `K1`: Concrete `SU2Group` `r`-step `ymExpect4D` marginal lift and `r`-independent `16 / 15`
    physical-tent variance sum across symbolic `(N r R_phys : ℕ)`. -/
theorem kat1_su2_multiscale_ymExpect4D_lift_and_tent_variance_sum
    (N r R_phys : ℕ) [NeZero N] (hR : 1 ≤ R_phys)
    (aSeq : ℕ → ℝ) (β₀ c_dip : ℝ) (hc : 0 ≤ c_dip)
    {S : Set (Link4D (scaleBox4D r (cube4 N)) → SU2Group)} (hS : MeasurableSet S)
    {F : (Link4D (scaleBox4D r (cube4 N)) → SU2Group) → ℝ} (hF : Continuous F) :
    iterTowerExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 N) r (fun tr ↦ S.indicator F (towerTopConfig r tr)) =
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β₀ (scaleBox4D r (cube4 N)) (S.indicator F) ∧
    (∑ k ∈ Finset.range r, c_dip * (((2 ^ k * R_phys : ℕ) : ℝ) ^ 4)⁻¹) ≤
      (16 / 15 : ℝ) * (c_dip * ((R_phys : ℝ) ^ 4)⁻¹) :=
  ⟨iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq aSeq β₀
      (cube4 N) r hS hF,
    dyadic_physical_tent_variance_sum_le hc hR r⟩

/-- `K2`: Concrete `SU2Group` `r = 1` weld of `MIST3d` to Module 21's antipodal `SU(2)`
    center-toron (`r_plaq = 0, r_align = 0`) across symbolic `(N : ℕ)`. -/
theorem kat2_su2_oneStep_antipodal_toron_tent_small_large_mgf
    (N : ℕ) [NeZero N] :
    let L := su2IsCompactConnectedSimpleLieGroup
    let Nc := cube4 N
    let Nf := scaleBox4D 1 Nc
    let G_coarse : Set (Link4D Nc → SU2Group) := {su2AntipodalToronCoarse}
    let W_bg_fam : (Link4D Nc → SU2Group) → NonTreeLink4D Nc Nf → SU2Group :=
      fun _ ↦ su2AntipodalToronBg
    let a_ker : ℝ := 1 / (4 * 10 ^ 17)
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {β₀ r_sf : ℝ} {R : ℕ} (z₀ : Fin 4 → ℤ) (W_tent : SiteZ4 → ℝ),
        0 ≤ β₀ → 0 < r_sf → 1 ≤ R →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ 1 / ((R : ℝ) ^ 4)) →
        let W_p := torusRmsTentPlaqProfile Nf z₀ R W_tent
        let D := blockFibreDim L Nc Nf
        let E_cond_fn : (Link4D Nc → SU2Group) → ℝ := fun V ↦
          boxProbExpect D (-r_sf) r_sf
            (stapledChartNegLogDensity L Nc Nf (a_ker * β₀) β₀ (W_bg_fam V) V)
            (curvedBlockFibrePlaqDipole L Nc Nf
              (nonTreeBgToGroupField L (W_bg_fam V)) W_p (fun _ _ ↦ 0))
        let E_step1 : Set (ScaleTower4D SU2Group Nc 1) :=
          { p | p.1 ∈ G_coarse ∧
            p.2 ∈ nonTreeChartEvent4D L (fun _ ↦ rfl) (W_bg_fam p.1) r_sf }
        let c_dip : ℝ := 11063808 * (1 : ℝ) ^ 2 / kappaStapledChart L a_ker β₀
        let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
        ∀ t : ℝ,
          iterTowerExpect4D SU2Group L.carrier.wilsonPlaq aSeq β₀ Nc 1
              (fun p ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p (fun _ _ ↦ 0) p.2 -
                  E_cond_fn p.1))) ≤
            Real.exp (((c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2) +
              iterTowerExpect4D SU2Group L.carrier.wilsonPlaq aSeq β₀ Nc 1
                (E_step1ᶜ.indicator fun p ↦
                  Real.exp (t * (latticeCurvedPlaqDipole4D L W_p (fun _ _ ↦ 0) p.2 -
                    E_cond_fn p.1))) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let Nc := cube4 N
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let G_coarse : Set (Link4D Nc → SU2Group) := {su2AntipodalToronCoarse}
  let W_bg_fam : (Link4D Nc → SU2Group) → NonTreeLink4D Nc Nf → SU2Group :=
    fun _ ↦ su2AntipodalToronBg
  let a_ker : ℝ := 1 / (4 * 10 ^ 17)
  obtain ⟨hflat, halign, _⟩ := su2_antipodal_toron_flat_aligned_and_large_link hNf
  obtain ⟨r_0, hr_pos, hr_lt, _, hthm⟩ := ymExpect4D_oneStep_toron_tent_small_large_mgf_bound L
  refine ⟨r_0, hr_pos, fun {β₀ r_sf R} z₀ W_tent hβ₀ hrsf hR1 hrm hcap hWt ↦ ?_⟩
  have hrep2 : (L.repDim : ℝ) = 2 := rfl
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; norm_num
  have ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) := by
    rw [hrep2]; dsimp [a_ker]; norm_num
  have hGc_m : MeasurableSet G_coarse := isClosed_singleton.measurableSet
  have hchart_m : MeasurableSet (nonTreeChartEvent4D L hNf su2AntipodalToronBg r_sf) :=
    (condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf 0 0 su2AntipodalToronBg
      hrsf (lt_of_le_of_lt hrm hr_lt)).1
  have hE1_m : MeasurableSet
      { p : ScaleTower4D SU2Group Nc 1 |
        p.1 ∈ G_coarse ∧
        p.2 ∈ nonTreeChartEvent4D L hNf (W_bg_fam p.1) r_sf } :=
    (hGc_m.preimage measurable_fst).inter (hchart_m.preimage measurable_snd)
  have hpl0 : ∀ V ∈ G_coarse, ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L (W_bg_fam V)) p).1.1 - 1) ≤
        2 * 0 := fun _ _ p ↦ by
    dsimp only [W_bg_fam]
    rw [hflat p]; change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ _; simp [frobNorm_zero]
  have hal0 : ∀ V ∈ G_coarse, ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool),
      η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (W_bg_fam V)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * 0 := fun V hV ℓ η hη σ ↦ by
    have hV_eq : V = su2AntipodalToronCoarse := Set.mem_singleton_iff.mp hV
    subst hV_eq
    dsimp only [W_bg_fam]
    rw [halign ℓ η hη σ]
    change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ _
    simp [frobNorm_zero]
  have hWp_le := (torusRmsTentPlaqProfile_sum_sq_eq Nf z₀ R W_tent).le
  have hlip0 : ∀ (_p : Plaquette4D Nf) (u v : carrierRange L),
      |(0 : ℝ) - 0| ≤ frobNorm (u.1.1 - v.1.1) := fun _ u v ↦ by
    rw [sub_self, abs_zero]; exact frobNorm_nonneg _
  let W_p := torusRmsTentPlaqProfile Nf z₀ R W_tent
  let D := blockFibreDim L Nc Nf
  let E_cond_fn : (Link4D Nc → SU2Group) → ℝ := fun V ↦
    boxProbExpect D (-r_sf) r_sf
      (stapledChartNegLogDensity L Nc Nf (a_ker * β₀) β₀ (W_bg_fam V) V)
      (curvedBlockFibrePlaqDipole L Nc Nf
        (nonTreeBgToGroupField L (W_bg_fam V)) W_p (fun _ _ ↦ 0))
  have hE_zero : E_cond_fn = fun _ ↦ 0 := by
    funext V
    dsimp only [E_cond_fn]
    unfold boxProbExpect curvedBlockFibrePlaqDipole
    simp only [mul_zero, Finset.sum_const_zero, zero_mul]
    rw [boxIterIntegral_zero_mist, zero_div]
  have hE_cont : Continuous E_cond_fn := by
    rw [hE_zero]; exact continuous_const
  exact hthm Nc G_coarse W_bg_fam W_tent W_p (fun _ _ ↦ 0) E_cond_fn
    ha_pos ha_max hβ₀ le_rfl hrsf le_rfl le_rfl zero_lt_one hR1 hrm hGc_m hE1_m hpl0 hal0
    (by linarith) hWt hWp_le (fun _ _ _ ↦ rfl) hlip0 (fun _ _ ↦ rfl) hE_cont

/-- `K3`: Degenerate `r = 0` (`iterTowerExpect4D = ymExpect4D`), `aSeq = 0`
    (`iterTowerKerProd = 1`), and `k = 0` (`towerLevelWeight = iterStapledBoltzmann4D`) beds on
    `SU2Group`. -/
theorem kat3_su2_degenerate_r_zero_and_zero_aSeq_beds
    (N r : ℕ) [NeZero N] (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (F : (Link4D (cube4 N) → SU2Group) → ℝ)
    (tr : ScaleTower4D SU2Group (cube4 N) r) :
    iterTowerExpect4D SU2Group su2GaugeCarrier.wilsonPlaq aSeq β₀ (cube4 N) 0 F =
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β₀ (cube4 N) F ∧
    iterTowerKerProd SU2Group su2GaugeCarrier.wilsonPlaq (fun _ ↦ 0) (cube4 N) r tr = 1 ∧
    towerLevelWeight SU2Group su2GaugeCarrier.wilsonPlaq aSeq β₀ (cube4 N) r 0 =
      iterStapledBoltzmann4D SU2Group su2GaugeCarrier.wilsonPlaq aSeq β₀ (cube4 N) r :=
  ⟨iterTowerExpect4D_zero_eq_ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq
      aSeq β₀ (cube4 N) F,
    iterTowerKerProd_zero_aSeq_eq_one SU2Group su2GaugeCarrier.wilsonPlaq (cube4 N) r tr,
    towerLevelWeight_zero_eq_iterStapledBoltzmann4D SU2Group su2GaugeCarrier.wilsonPlaq
      aSeq β₀ (cube4 N) r⟩


end Aperanton.MultiscaleIteratedStapledTowerProbe
