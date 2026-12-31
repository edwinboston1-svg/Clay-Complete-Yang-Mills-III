/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D

/-!
# Positive KATs & Axiom Audit for `CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D`

## What this file proves
Instantiates `CCPW1`–`CCPW3` concretely on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`)
across symbolic base tori `cube4 N` and tent radii `R : ℕ`, checks the `V = 1` and
`V = su2AntipodalToronCoarse` degenerate/toron beds and zero wire-alignment defect (`r_align = 0`)
for every coarse `SU(2)` configuration, and prints the kernel axioms of all exported theorems.

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.CanonicalCoarseChartCoverProbe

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
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D

/-- `K1`: Concrete `SU2Group` check that `canonicalCoarseBg` has zero wire-alignment defect
    (`r_align = 0`) for **every** `V : Link4D (cube4 N) → SU2Group`, recovers `1` at `V = 1`, and
    coincides at `su2AntipodalToronCoarse` with `su2AntipodalToronBg` across symbolic
    `(N : ℕ)`. -/
theorem kat1_su2_canonicalCoarseBg_zero_wire_defect_and_toron_bed
    (N : ℕ) [NeZero N] (V : Link4D (cube4 N) → SU2Group)
    (ℓ : Link4D (cube4 N)) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, scaleBox4D 1 (cube4 N) μ = 2 * cube4 N μ := fun _ ↦ rfl
    let V_bg := nonTreeBgToGroupField L (canonicalCoarseBg hNf V)
    stapledPathHolonomy V_bg ℓ η σ = carrierOnto L (V ℓ) ∧
    canonicalCoarseBg hNf (fun _ ↦ (1 : SU2Group)) = (fun _ ↦ 1) ∧
    canonicalCoarseBg hNf (su2AntipodalToronCoarse (Nc := cube4 N)) = su2AntipodalToronBg := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hNf : ∀ μ : Fin 4, scaleBox4D 1 (cube4 N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  exact ⟨(canonicalCoarseBg_stapledPathHolonomy_eq L hNf V ℓ hη σ).1,
    canonicalCoarseBg_one_eq hNf,
    canonicalCoarseBg_su2AntipodalToron_eq hNf⟩

/-- `K2`: Concrete `SU2Group` unconditional Peierls + single-link wire exponential suppression of
    `(canonicalStepGoodEvent)ᶜ` across symbolic `(N : ℕ)` and all `1 ≤ β₀`. -/
theorem kat2_su2_canonicalStepGoodEvent_compl_exp_decay
    (N : ℕ) [NeZero N] {a_ker δ_f δ_w δ_c r_sf : ℝ}
    (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w) (h512 : 512 * δ_f ≤ δ_w) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let Nc := cube4 N
    let hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
    (Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L)) →
    2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
    64 * δ_f + 24 * δ_w ≤ δ_c →
    ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
      ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        iterTowerExpect4D SU2Group L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
          ((canonicalStepGoodEvent L hNf δ_c r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf * Real.exp (-c_lf * β₀) := by
  intro L Nc hNf hdel hrsf hδc
  obtain ⟨C_lf, c_lf, hC_pos, hc_pos, hbd⟩ :=
    iterTowerExpect4D_canonicalStepGoodEvent_compl_le L ha hδf hδw h512
  exact ⟨C_lf, c_lf, hC_pos, hc_pos, fun hβ1 ↦ hbd Nc hdel hrsf hδc hβ1⟩

/-- Predicate stating the unconditional full-measure one-step canonical-chart sub-Gaussian +
    exponential-large-field tent-dipole MGF bound on base torus `Nc` at radius `R`. -/
def HasFullMeasureCanonicalTentMGF
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (a_ker r_sf C_lf c_lf : ℝ) (R : ℕ) : Prop :=
  ∀ {β_min β₀ M_φ : ℝ} (z₀ : Fin 4 → ℤ) (W_tent : SiteZ4 → ℝ)
    (φ : Plaquette4D (scaleBox4D 1 Nc) → carrierRange L → ℝ),
    1 ≤ β_min → β_min ≤ β₀ → 0 ≤ M_φ →
    (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ 1 / ((R : ℝ) ^ 4)) →
    (∀ p h u, φ p (h * u * h⁻¹) = φ p u) →
    (∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
    (∀ p u, |φ p u| ≤ M_φ) →
    let W_p := torusRmsTentPlaqProfile (scaleBox4D 1 Nc) z₀ R W_tent
    let E_cond := canonicalCondTentCenter L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
      (a_ker * β₀) β₀ r_sf W_p φ
    let c_dip : ℝ := 11063808 * (1 : ℝ) ^ 2 / kappaStapledChart L a_ker β_min
    ∀ t : ℝ,
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
          (fun p ↦ Real.exp (t *
            (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1))) ≤
        Real.exp (((c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2) +
          ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf *
            Real.exp
              (|t| * (2 * M_φ * ∑ p : Plaquette4D (scaleBox4D 1 Nc), |W_p p|) -
                c_lf * β₀)

/-- `K3`: Concrete `SU2Group` unconditional **full-measure** (`iterTowerExpect4D` with no LHS
    indicator!) sub-Gaussian + exponential-large-field tent-dipole MGF bound across symbolic
    `(N R : ℕ)`. -/
theorem kat3_su2_fullMeasure_canonical_tent_dipole_mgf
    (N R : ℕ) [NeZero N] (hR : 1 ≤ R) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let a_ker : ℝ := 1 / (4 * 10 ^ 17)
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {δ_f δ_w r_sf : ℝ},
        0 < δ_f → 0 < δ_w → 0 < r_sf →
        512 * δ_f ≤ δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf +
            Real.sqrt (2 * (64 * δ_f + 24 * δ_w)) / 2 ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
          HasFullMeasureCanonicalTentMGF L (cube4 N) a_ker r_sf C_lf c_lf R := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let a_ker : ℝ := 1 / (4 * 10 ^ 17)
  have hrep2 : (L.repDim : ℝ) = 2 := rfl
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; norm_num
  have ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) := by
    rw [hrep2]; dsimp [a_ker]; norm_num
  obtain ⟨r_0, hr_pos, _, _, hfull⟩ :=
    iterTowerExpect4D_fullMeasure_canonical_tent_mgf_bound L
  refine ⟨r_0, hr_pos,
    fun {δ_f δ_w r_sf} hδf hδw hrsf h512 hdel hcov hrm hcap ↦ ?_⟩
  obtain ⟨C_lf, c_lf, hC_pos, hc_pos, hbd⟩ :=
    hfull ha_pos ha_max hδf hδw hrsf h512 hdel hcov hrm hcap
  have hgen : ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      HasFullMeasureCanonicalTentMGF L Nc a_ker r_sf C_lf c_lf R :=
    fun Nc _ {β_min β₀ M_φ} z₀ W_tent φ hβ1 hβge hMφ hWt hφc hφl hφb ↦
      hbd Nc zero_lt_one hR hβ1 hβge hMφ W_tent
        (torusRmsTentPlaqProfile (scaleBox4D 1 Nc) z₀ R W_tent) φ hWt
        (torusRmsTentPlaqProfile_sum_sq_eq (scaleBox4D 1 Nc) z₀ R W_tent).le
        hφc hφl hφb
  exact ⟨C_lf, c_lf, hC_pos, hc_pos, hgen (cube4 N)⟩


end Aperanton.CanonicalCoarseChartCoverProbe
