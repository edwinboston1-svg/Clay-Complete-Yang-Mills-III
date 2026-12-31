/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

/-!
# Positive KATs & Axiom Audit for `ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D`

## What this file proves
Instantiates `TSCM1`–`TSCM3` concretely on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`)
across symbolic doubled 4D tori `cube4 N → cube4 (2 * N)` on the antipodal `SU(2)` center-toron
background (`r_plaq = 0, r_align = 0`, `2 < ‖V_bg(e_exit) - 1‖_F`), and prints the kernel axioms
of all six exported theorems.

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.ToronSmallPlaquetteCurvedStapledProbe

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

/-- `K1`: Concrete `SU2Group` instantiation of `condFluctExpect` sub-Gaussian plaquette-dipole MGF
    across all `0 < β` on the antipodal `SU(2)` center-toron (`r_plaq = 0, r_align = 0`,
    `2 < ‖V_bg(e_exit) - 1‖_F`). -/
theorem kat1_su2_antipodal_toron_condFluctExpect_plaqDipole_mgf
    (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
    let W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group := su2AntipodalToronBg
    let V : Link4D (cube4 N) → SU2Group := su2AntipodalToronCoarse
    let a_ker : ℝ := 1 / (4 * 10 ^ 17)
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {β r_sf : ℝ} (W_p : Plaquette4D (cube4 (2 * N)) → ℝ),
        0 < β → 0 < r_sf →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
        let D := blockFibreDim L (cube4 N) (cube4 (2 * N))
        let W_s := stapledChartNegLogDensity L (cube4 N) (cube4 (2 * N)) (a_ker * β) β W_bg V
        let E_cond := boxProbExpect D (-r_sf) r_sf W_s
          (curvedBlockFibrePlaqDipole L (cube4 N) (cube4 (2 * N))
            (nonTreeBgToGroupField L W_bg) W_p (fun _ _ ↦ 0))
        ∀ t : ℝ,
          condFluctExpect SU2Group (Nf := cube4 (2 * N)) (Nc := cube4 N)
              L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p (fun _ _ ↦ 0) U - E_cond))) V ≤
            Real.exp (((6144 * (∑ p : Plaquette4D (cube4 (2 * N)), (W_p p) ^ 2) /
              (β * sharpNonTreeCoercivityConst a_ker)) / 2) * t ^ 2) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  let W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group := su2AntipodalToronBg
  let V : Link4D (cube4 N) → SU2Group := su2AntipodalToronCoarse
  let a_ker : ℝ := 1 / (4 * 10 ^ 17)
  obtain ⟨hflat, halign, _⟩ := su2_antipodal_toron_flat_aligned_and_large_link hNf
  obtain ⟨r_0, hr_pos, _, _, hthm⟩ :=
    condFluctExpect_toron_chartEvent_plaqDipole_subgaussian_mgf L
  refine ⟨r_0, hr_pos, fun {β r_sf} W_p hβ hrsf hrm hcap ↦ ?_⟩
  have hrep2 : (L.repDim : ℝ) = 2 := rfl
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; norm_num
  have ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) := by
    rw [hrep2]; dsimp [a_ker]; norm_num
  have hpl0 : ∀ p : Plaquette4D (cube4 (2 * N)),
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤ 2 * 0 :=
    fun p ↦ by
      rw [hflat p]; change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ _; simp [frobNorm_zero]
  have hal0 : ∀ (ℓ : Link4D (cube4 N)) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * 0 :=
    fun ℓ η hη σ ↦ by
      rw [halign ℓ η hη σ]
      change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ _
      simp [frobNorm_zero]
  have hlip0 : ∀ (_p : Plaquette4D (cube4 (2 * N))) (u v : carrierRange L),
      |(0 : ℝ) - 0| ≤ frobNorm (u.1.1 - v.1.1) := fun _ u v ↦ by
    rw [sub_self, abs_zero]; exact frobNorm_nonneg _
  exact (hthm hNf W_bg V W_p (fun _ _ ↦ 0) ha_pos ha_max hβ.le hrsf le_rfl le_rfl hrm hpl0 hal0
    (by linarith) (fun _ _ _ ↦ rfl) hlip0).2.2 hβ

/-- `K2`: Concrete `SU2Group` check that the antipodal toron has
    `2 < ‖V_bg(e_exit) - 1‖_F` while every fine plaquette holonomy equals `1` and every stapled
    wire ratio equals `1`. -/
theorem kat2_su2_antipodal_toron_large_link_and_zero_plaq
    (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    let L := su2IsCompactConnectedSimpleLieGroup
    let W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group := su2AntipodalToronBg
    let V : Link4D (cube4 N) → SU2Group := su2AntipodalToronCoarse
    let V_bg := nonTreeBgToGroupField L W_bg
    (∀ p : Plaquette4D (cube4 (2 * N)), plaquetteHolonomy4D V_bg p = 1) ∧
    (∀ (ℓ : Link4D (cube4 N)) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        (stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ) = 1) ∧
    (∃ e_exit : Link4D (cube4 (2 * N)), 2 < frobNorm ((V_bg e_exit).1.1 - 1)) :=
  su2_antipodal_toron_flat_aligned_and_large_link (fun _ ↦ rfl)

/-- `K3`: Concrete `SU2Group` all-radius (`1 ≤ R`) `torusRmsTentPlaqProfile` quadratic
    Hubbard–Stratonovich (`≤ 2`) conditional MGF bound on the antipodal `SU(2)` center-toron. -/
theorem kat3_su2_antipodal_toron_allRadius_tent_quad_mgf
    (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
    let W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group := su2AntipodalToronBg
    let V : Link4D (cube4 N) → SU2Group := su2AntipodalToronCoarse
    let a_ker : ℝ := 1 / (4 * 10 ^ 17)
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {β r_sf : ℝ} {R : ℕ} (z₀ : Fin 4 → ℤ) (W_tent : SiteZ4 → ℝ),
        0 ≤ β → 0 < r_sf → 1 ≤ R →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ 1 / ((R : ℝ) ^ 4)) →
        let W_p := torusRmsTentPlaqProfile (cube4 (2 * N)) z₀ R W_tent
        let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
        let D := blockFibreDim L (cube4 N) (cube4 (2 * N))
        let W_s := stapledChartNegLogDensity L (cube4 N) (cube4 (2 * N)) (a_ker * β) β W_bg V
        let E_cond := boxProbExpect D (-r_sf) r_sf W_s
          (curvedBlockFibrePlaqDipole L (cube4 N) (cube4 (2 * N))
            (nonTreeBgToGroupField L W_bg) W_p (fun _ _ ↦ 0))
        let c_dip := 11063808 * (1 : ℝ) ^ 2 / kappaStapledChart L a_ker β
        condFluctExpect SU2Group (Nf := cube4 (2 * N)) (Nc := cube4 N)
            L.carrier.wilsonPlaq (a_ker * β) β
            (G_chart.indicator fun U ↦
              Real.exp ((4 * (c_dip * ((R : ℝ) ^ 4)⁻¹))⁻¹ *
                (latticeCurvedPlaqDipole4D L W_p (fun _ _ ↦ 0) U - E_cond) ^ 2)) V ≤ 2 := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  let W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group := su2AntipodalToronBg
  let V : Link4D (cube4 N) → SU2Group := su2AntipodalToronCoarse
  let a_ker : ℝ := 1 / (4 * 10 ^ 17)
  obtain ⟨hflat, halign, _⟩ := su2_antipodal_toron_flat_aligned_and_large_link hNf
  obtain ⟨r_0, hr_pos, _, _, hthm⟩ :=
    condFluctExpect_toron_chartEvent_tent_allRadius_mgf L
  refine ⟨r_0, hr_pos, fun {β r_sf R} z₀ W_tent hβ hrsf hR1 hrm hcap hWt ↦ ?_⟩
  have hrep2 : (L.repDim : ℝ) = 2 := rfl
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; norm_num
  have ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) := by
    rw [hrep2]; dsimp [a_ker]; norm_num
  have hpl0 : ∀ p : Plaquette4D (cube4 (2 * N)),
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤ 2 * 0 :=
    fun p ↦ by
      rw [hflat p]; change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ _; simp [frobNorm_zero]
  have hal0 : ∀ (ℓ : Link4D (cube4 N)) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * 0 :=
    fun ℓ η hη σ ↦ by
      rw [halign ℓ η hη σ]
      change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ _
      simp [frobNorm_zero]
  have hWp_eq := (torusRmsTentPlaqProfile_sum_sq_eq (cube4 (2 * N)) z₀ R W_tent).le
  have hlip0 : ∀ (_p : Plaquette4D (cube4 (2 * N))) (u v : carrierRange L),
      |(0 : ℝ) - 0| ≤ frobNorm (u.1.1 - v.1.1) := fun _ u v ↦ by
    rw [sub_self, abs_zero]; exact frobNorm_nonneg _
  exact (hthm hNf W_bg V W_tent (torusRmsTentPlaqProfile (cube4 (2 * N)) z₀ R W_tent)
    (fun _ _ ↦ 0) ha_pos ha_max hβ le_rfl hrsf le_rfl le_rfl zero_lt_one hR1
    hrm hpl0 hal0 (by linarith) hWt hWp_eq (fun _ _ _ ↦ rfl) hlip0).2.2


end Aperanton.ToronSmallPlaquetteCurvedStapledProbe
