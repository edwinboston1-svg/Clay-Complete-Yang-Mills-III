/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.UVOctaveScales4D
import Aperanton.RungSchwingerLimit
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.UVPropagatorAndAnisotropySymanzik4D
import Aperanton.UVPlanarSquareCumulantDischarge4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Exact 1-Loop Cube-Field Short-Distance Constant `cAFCube`, Off-Diagonal (`4 * δ ≤ r`)
Elimination of `hv_floor`, and Thick-Annulus Sub-Exponential Moment Reduction
(`Aperanton.UVShortDistanceAFAndAnnulus4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 7,
rows `USAA1`–`USAA4` (staked at `4c30dd580d` before this file existed in `LEAN/`).

`W = 0` on classical 1-loop asymptotic-freedom normalization (Gross–Wilczek 1973, Politzer 1973),
Euclidean translation invariance on the discrete 4-torus, conditional probability oscillation
bounds, and elementary exponential Taylor bounds (`x^k / k! ≤ e^x`). Zero `sorry`, zero custom
`axiom`, zero `native_decide`.

## What this file holds

* **Re-exports from home modules (zero duplicate definitions):**
  `faithfulRescaledCubeField`, `faithfulRescaledCubeFam` (`FaithfulRescaledCubeField4D`),
  `killingCouplingRatio`, `uvOctaveScale`, `uvCoarseSide` (`UVOctaveScales4D`),
  `faithfulOneLoopSlope`, `faithfulTransmutedLambdaYM`, `faithfulTwoLoopBetaSchedule`
  (`GroundedYangMillsSimplyConnected4D`), `ballCondPartition`, `ballCondExpect`,
  `annulusCondCentred`, `uvAnnulusRadius` (`UVCompositeOperatorLocalization4D`), and
  `o4HaarIsoSchwinger` (`UVPropagatorAndAnisotropySymanzik4D`).
* **`USAA1` (`cAFCube`, `twoPointRadialAF`, `cAFCube_and_twoPointRadialAF_laws`,
  `twoPointRadialAF_window_lower_bound`, `shortDistanceAFClause_of_twoPointRadialAF`,
  `shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`):**
  Defines the `π⁴`-free rational 1-loop short-distance constant
  `cAFCube d c_R N_g := 48 * N_g / (121 * d^2 * c_R^4) > 0` (`= 9 / 7744 < 9 / π⁴` on `SU(2)`
  fundamental, `= 16 / 121` on `SO(3)` adjoint) of `canonicalCubeScale c_R a_m * centred
  plaqCubeCellField`, proves exact covariance `ρ^2 * cAFCube d_sc F_sc.c_R N_g =
  cAFCube L.repDim (killingRatio L) N_g` under the quadratic curvature amplitude ratio
  `ρ = (d_sc * F_sc.c_R^2) / (L.repDim * (killingRatio L)^2)`, proves the uniform positive window
  lower bound `(c_AF / 300) / (r^8 * (log (1 / r))^2) ≤ twoPointRadialAF c_AF u` across
  `u ∈ [(2 / 3) * r, (5 / 3) * r]` (`0 < r ≤ exp (-1)`), and constructs
  `ShortDistanceAsymptoticFreedomClause4D G L core` (`JW-2`) for any `0 < c_AF` from the
  off-diagonal (`4 * δ ≤ r`) lattice `siteCorr` asymptotic `hLat_af`.
* **`USAA2` (`afAlignedRefBump4D`, `deepUVAfAlignedBump4D`, `afAlignedRefBump4D_shift_alignment`,
  `hv_floor_of_offDiag_hLat_af_general`, `rescaled_hv_floor_of_offDiag_hLat_af`,
  `faithful_hv_floor_of_offDiag_hLat_af`):**
  Constructs the narrowed positive-time Schwartz packet `afAlignedRefBump4D r_uv hr_uv`
  (sup-radius `r_uv / 80` around `((3 / 40) * r_uv, 0, 0, 0)`, `t₀ = r_uv / 20`, `R = r_uv / 8`),
  proves that translating both points of any configuration in the support of `reflPairOffDiag` by
  the integer lattice vector `a * ![⌊(3 / 40) * r_uv / a⌋, 0, 0, 0]` (`0 < a ≤ r_uv / 400`) leaves
  `siteCorr` and `x 0 - x 1` identically invariant while landing inside `B(0, δ) × B(r e₀, δ)` at
  `r = (3 / 20) * r_uv` and `δ = (3 / 100) * r_uv` where `4 * δ ≤ r`, and proves that off-diagonal
  (`4 * δ ≤ r`) `hLat_af` **alone** discharges `hv_floor` (both pointwise on `reflPairOffDiag` and
  integrated on `latVar`) with zero separate `huv_prop` hypothesis.
* **`USAA3` (`ballCollarOsc`, `abs_annulusCondCentred_le_collar_osc_and_two`,
  `hann_uv_of_subexp_mgf_and_largeField_event`, `faithful_hoffB_of_subexp_annulus_and_largeField`,
  `faithful_rescaled_hrot_of_schedule`, `iterCoarseSiteCorr`,
  `latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse`):**
  Proves pointwise collar-oscillation and `≤ 2` bounds on `annulusCondCentred`, reduces the all-`k`
  thick-annulus moment hypothesis `hann_uv` of `UVCompositeOperatorLocalization4D` to one `k`-free
  sub-exponential MGF bound on a measurable small-field event plus one `k`-free large-field tail
  probability bound, generalizes `faithful_rescaled_hrot_of_simple` to arbitrary coupling schedules
  `β_sc : ℕ → ℝ` without an auxiliary quotient group, and proves exact preservation of `siteCorr`,
  `latticeSchwinger`, and `o4HaarIsoSchwinger` across `r` dyadic steps of `iterStapledBoltzmann4D`.
* **`USAA4` (`faithful_layer2A_bundle_of_three_uv_inputs`,
  `offDiag_delta_lt_r_coincidence_and_cAFCube_foils`):**
  Packages the reduced three-input Layer-2A faithful-cover bundle (`hann_uv`, `hsym_ge2`, and
  `4 * δ ≤ r` `hLat_af`, with zero `huv_prop` binder) and proves two-sided foils (`δ = (3 / 4) * r`
  diagonal coincidence `x 0 = x 1` refuting `δ < r`, `shortDistanceRefBump4D` `4 * δ_old > r` vs
  `afAlignedRefBump4D` `4 * δ_new ≤ r`, and `cAFCube 2 4 3 = 9 / 7744 < 9 / π⁴`).

## What this file does not prove

* `shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`,
  `hv_floor_of_offDiag_hLat_af_general`, `rescaled_hv_floor_of_offDiag_hLat_af`, and
  `faithful_hv_floor_of_offDiag_hLat_af` take the off-diagonal (`4 * δ ≤ r`) two-point
  asymptotic-freedom convergence `hLat_af` as an explicit hypothesis; `hLat_af` itself is not
  proved unconditionally from the lattice Wilson measure here.
* `hann_uv_of_subexp_mgf_and_largeField_event` and
  `faithful_hoffB_of_subexp_annulus_and_largeField` take the `k`-free small-field Laplace MGF bound
  `hmgf` and the `k`-free large-field tail probability bound `hlf` as explicit hypotheses;
  `faithful_rescaled_hrot_of_schedule` takes `hsym_ge2` as an explicit hypothesis; and
  `faithful_layer2A_bundle_of_three_uv_inputs` takes `(hann_uv, hsym_ge2, hLat_af)` as explicit
  hypotheses.
* `(UNB)` is not proved. Unconditional discharges of `hoffB`, `hrot`, `hv_floor`, or `hLat_af`
  from the bare 4D Wilson measure without the named UV hypotheses are not proved. The
  four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVShortDistanceAFAndAnnulus4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.L1Translates Aperanton.OffDiagL1
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.AnisotropyDim6Suppression4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RungSchwingerLimit
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)
export Aperanton.UVOctaveScales4D (killingCouplingRatio uvOctaveScale uvCoarseSide)
export Aperanton.GroundedYangMillsSimplyConnected4D
  (faithfulOneLoopSlope faithfulTransmutedLambdaYM faithfulTwoLoopBetaSchedule)
export Aperanton.UVCompositeOperatorLocalization4D
  (ballCondPartition ballCondExpect annulusCondCentred uvAnnulusRadius)
export Aperanton.UVPropagatorAndAnisotropySymanzik4D (o4HaarIsoSchwinger)

noncomputable section

/-! ## Section 1 (`USAA1`): Exact 1-Loop Cube-Field Constant `cAFCube`, Parametric
`twoPointRadialAF`, `killingAmplitudeRatio²` Covariance, and `JW-2` Builder -/

/-- Exact rational (`π⁴`-free) 1-loop short-distance constant
    `48 * N_g / (121 * d^2 * c_R^4)` of the rescaled 24-face hypercube observable
    `canonicalCubeScale c_R a_m * centred plaqCubeCellField`: `plaqCubeCellField` divides by
    `24 * d`, giving continuum curvature prefactor `-(1 / (12 * d * c_R)) * ∑_{μ<ν} ‖F_{μν}‖_F²`,
    whose 1-loop connected 2-point contraction `(12 * N_g) / (β(r)^2 * π^4 * r^8)` against
    `β(r) ~ (11 / (24 * π^2)) * c_R * log (1 / r)` cancels `π^4` identically. -/
def cAFCube (d : ℕ) (c_R : ℝ) (N_g : ℕ) : ℝ :=
  48 * (N_g : ℝ) / (121 * (d : ℝ) ^ 2 * c_R ^ 4)

/-- Parametric smooth, strictly positive, Landau-pole-free continuum short-distance radial
    two-point model `c_AF / (r^8 * (1 + (log (1 / r))^2))` on `r ∈ (0, ∞)`. -/
def twoPointRadialAF (c_AF r : ℝ) : ℝ :=
  c_AF / (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2))

/-- **USAA1a (`cAFCube_and_twoPointRadialAF_laws`):**
    Establishes positivity of `cAFCube` and the quadratic curvature amplitude ratio
    `ρ = (d_sc * F_sc.c_R^2) / (L.repDim * (killingRatio L)^2)`, exact rational pins on `SU(2)`
    fundamental (`9 / 7744 < 9 / π⁴ = c_AF_ym SU2Group ...`) and `SO(3)` adjoint (`16 / 121`,
    ratio `(32 / 3)^2`), universal `ρ^2` covariance between `(d_sc, F_sc.c_R)` and
    `(L.repDim, killingRatio L)`, judgmental compatibility `twoPointRadialAF (c_AF_ym G L) =
    twoPointAFModel G L`, positivity and continuity of `twoPointRadialAF c_AF` on `(0, ∞)`, and
    the `JW-2` short-distance scaling limit `r^8 * (log (1 / r))^2 * twoPointRadialAF c_AF r →
    c_AF` as `r → 0⁺`. -/
theorem cAFCube_and_twoPointRadialAF_laws
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {N_g : ℕ} (hNg : 0 < N_g)
    {c_AF : ℝ} (hc_AF : 0 < c_AF) :
    let ρ := ((d_sc : ℝ) * F_sc.c_R ^ 2) / ((L.repDim : ℝ) * (killingRatio L) ^ 2)
    0 < ρ ∧
    0 < cAFCube d_sc F_sc.c_R N_g ∧
    0 < cAFCube L.repDim (killingRatio L) N_g ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCube 3 1 3 = 16 / 121 ∧
    (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3 ∧
    cAFCube 2 4 3 < c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup ∧
    ρ ^ 2 * cAFCube d_sc F_sc.c_R N_g = cAFCube L.repDim (killingRatio L) N_g ∧
    twoPointRadialAF (c_AF_ym G L) = twoPointAFModel G L ∧
    (∀ r : ℝ, 0 < r → 0 < twoPointRadialAF c_AF r) ∧
    ContinuousOn (twoPointRadialAF c_AF) (Set.Ioi 0) ∧
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
  intro ρ
  have hd_sc : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hd_L : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hNg_r : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hNg
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    positivity
  have hc_sc : 0 < cAFCube d_sc F_sc.c_R N_g := by
    unfold cAFCube
    positivity
  have hc_G : 0 < cAFCube L.repDim (killingRatio L) N_g := by
    unfold cAFCube
    positivity
  have hsu2 : cAFCube 2 4 3 = 9 / 7744 := by unfold cAFCube; norm_num
  have hso3 : cAFCube 3 1 3 = 16 / 121 := by unfold cAFCube; norm_num
  have hrat32 : (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3 := by
    rw [hsu2, hso3]; norm_num
  have hlt_pi : cAFCube 2 4 3 < c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup := by
    have hsu2_ym :=
      (jw2_c_AF_ym_floor_and_su2_sharpness su2IsCompactConnectedSimpleLieGroup).2.2.2.1
    rw [hsu2, hsu2_ym]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi4_lt : Real.pi ^ 4 < 256 := by
      have h1 : Real.pi ^ 4 < (4 : ℝ) ^ 4 := pow_lt_pow_left₀ Real.pi_lt_four hpi_pos.le (by decide)
      norm_num at h1
      exact h1
    have h256_lt : (9 : ℝ) / 256 < 9 / Real.pi ^ 4 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hpi_pos 4) hpi4_lt
    linarith
  have hcov : ρ ^ 2 * cAFCube d_sc F_sc.c_R N_g = cAFCube L.repDim (killingRatio L) N_g := by
    dsimp only [ρ]
    unfold cAFCube
    field_simp [hd_sc.ne', hd_L.ne', hcR.ne', hkL.ne']
  have hpos_r : ∀ r : ℝ, 0 < r → 0 < twoPointRadialAF c_AF r := fun r hr ↦ by
    unfold twoPointRadialAF
    exact div_pos hc_AF (mul_pos (pow_pos hr 8) (by positivity))
  have hcont : ContinuousOn (twoPointRadialAF c_AF) (Set.Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hinv_cont : ContinuousAt (fun x : ℝ ↦ 1 / x) r :=
      continuousAt_const.div continuousAt_id hr0.ne'
    have h1r_ne : (1 : ℝ) / r ≠ 0 := (one_div_pos.mpr hr0).ne'
    have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) r :=
      (Real.continuousAt_log h1r_ne).comp hinv_cont
    have hden_cont : ContinuousAt (fun x : ℝ ↦ x ^ 8 * (1 + (Real.log (1 / x)) ^ 2)) r :=
      (continuousAt_id.pow 8).mul (continuousAt_const.add (hlog_cont.pow 2))
    have hden_ne : r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) ≠ 0 :=
      (mul_pos (pow_pos hr0 8) (by positivity)).ne'
    exact (continuousAt_const.div hden_cont hden_ne).continuousWithinAt
  have hlim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
    have hinv_top : Tendsto (fun r : ℝ ↦ 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.congr fun r ↦ (one_div r).symm
    have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    have hlog_inv_zero : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_top)
    have hden1 : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹ + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 + 1)) :=
      hlog_inv_zero.add tendsto_const_nhds
    rw [zero_add] at hden1
    have hquot : Tendsto (fun r : ℝ ↦ c_AF / (((Real.log (1 / r)) ^ 2)⁻¹ + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF / 1)) :=
      tendsto_const_nhds.div hden1 one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually (eventually_gt_atTop 0)] with r hr hlog_pos
    have hr_pos : 0 < r := hr
    have hr8_ne : r ^ 8 ≠ 0 := (pow_pos hr_pos 8).ne'
    have hlog2_ne : (Real.log (1 / r)) ^ 2 ≠ 0 := (pow_pos hlog_pos 2).ne'
    dsimp only [twoPointRadialAF]
    field_simp [hr8_ne, hlog2_ne]
  exact ⟨hρ_pos, hc_sc, hc_G, hsu2, hso3, hrat32, hlt_pi, hcov, rfl, hpos_r, hcont, hlim⟩

/-- **USAA1b (`twoPointRadialAF_window_lower_bound` — zero `Prop` binders beyond range):**
    Uniform short-distance window lower bound on `twoPointRadialAF c_AF u`: for every `0 < c_AF`,
    `0 < r ≤ exp (-1)` (`1 ≤ log (1 / r)`), and `(2 / 3) * r ≤ u ≤ (5 / 3) * r`,
    `0 < Real.log (1 / r)` and `(c_AF / 300) / (r ^ 8 * (Real.log (1 / r)) ^ 2) ≤
    twoPointRadialAF c_AF u`. -/
theorem twoPointRadialAF_window_lower_bound
    {c_AF r u : ℝ} (hc_AF : 0 < c_AF) (hr_pos : 0 < r) (hr_exp : r ≤ Real.exp (-1))
    (hu_lo : (2 / 3 : ℝ) * r ≤ u) (hu_hi : u ≤ (5 / 3 : ℝ) * r) :
    1 ≤ Real.log (1 / r) ∧
    (c_AF / 300) / (r ^ 8 * (Real.log (1 / r)) ^ 2) ≤ twoPointRadialAF c_AF u := by
  have hexp_m1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1r_ge : Real.exp 1 ≤ 1 / r := by
    have hinv : (Real.exp (-1))⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hexp_m1_pos hr_pos).mpr hr_exp
    rwa [← Real.exp_neg, neg_neg, ← one_div] at hinv
  have hlog_r_ge1 : 1 ≤ Real.log (1 / r) := by
    have h := Real.log_le_log (Real.exp_pos 1) h1r_ge
    rwa [Real.log_exp] at h
  refine ⟨hlog_r_ge1, ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_m1_le_half : Real.exp (-1) ≤ 1 / 2 := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) zero_lt_two).mpr h2_le_e
    rwa [← Real.exp_neg, ← one_div] at h
  have hu_lt1 : u < 1 := by linarith
  have hlog_u_pos : 0 < Real.log (1 / u) := Real.log_pos (one_lt_one_div hu_pos hu_lt1)
  have h1u_le : 1 / u ≤ Real.exp 1 * (1 / r) := by
    have h1 : 1 / u ≤ 1 / ((2 / 3 : ℝ) * r) :=
      one_div_le_one_div_of_le (by positivity) hu_lo
    have h2 : 1 / ((2 / 3 : ℝ) * r) = (3 / 2 : ℝ) * (1 / r) := by ring
    have h3 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hlog_u_le : Real.log (1 / u) ≤ 2 * Real.log (1 / r) := by
    have h := Real.log_le_log (one_div_pos.mpr hu_pos) h1u_le
    rw [Real.log_mul (Real.exp_pos 1).ne' (one_div_pos.mpr hr_pos).ne', Real.log_exp] at h
    linarith
  have hlog_r_sq_ge1 : 1 ≤ (Real.log (1 / r)) ^ 2 := by nlinarith
  have hlog_u_sq_le : (Real.log (1 / u)) ^ 2 ≤ 4 * (Real.log (1 / r)) ^ 2 := by
    have h := pow_le_pow_left₀ hlog_u_pos.le hlog_u_le 2
    linarith
  have h1_add_le : 1 + (Real.log (1 / u)) ^ 2 ≤ 5 * (Real.log (1 / r)) ^ 2 := by linarith
  have hu8_le : u ^ 8 ≤ 60 * r ^ 8 := by
    have h1 : u ^ 8 ≤ ((5 / 3 : ℝ) * r) ^ 8 := pow_le_pow_left₀ hu_pos.le hu_hi 8
    have h2 : ((5 / 3 : ℝ) * r) ^ 8 = (5 / 3 : ℝ) ^ 8 * r ^ 8 := mul_pow _ _ 8
    have h3 : (5 / 3 : ℝ) ^ 8 * r ^ 8 ≤ 60 * r ^ 8 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr_pos.le 8)
    exact h1.trans (h2.trans_le h3)
  have hden_le : u ^ 8 * (1 + (Real.log (1 / u)) ^ 2) ≤
      300 * (r ^ 8 * (Real.log (1 / r)) ^ 2) := by
    calc u ^ 8 * (1 + (Real.log (1 / u)) ^ 2)
        ≤ (60 * r ^ 8) * (5 * (Real.log (1 / r)) ^ 2) :=
          mul_le_mul hu8_le h1_add_le (by positivity) (by positivity)
      _ = 300 * (r ^ 8 * (Real.log (1 / r)) ^ 2) := by ring
  have hden_u_pos : 0 < u ^ 8 * (1 + (Real.log (1 / u)) ^ 2) :=
    mul_pos (pow_pos hu_pos 8) (by positivity)
  have hdiv := div_le_div_of_nonneg_left hc_AF.le hden_u_pos hden_le
  have hrew : (c_AF / 300) / (r ^ 8 * (Real.log (1 / r)) ^ 2) =
      c_AF / (300 * (r ^ 8 * (Real.log (1 / r)) ^ 2)) := by ring
  rw [hrew]
  exact hdiv

/-- **USAA1c-1 (`shortDistanceAFClause_of_twoPointRadialAF`):**
    Parametric generalization of `SDV3d` (`shortDistanceAFClause_of_twoPointAFModel`) constructing
    `ShortDistanceAsymptoticFreedomClause4D G L core` for **any** `0 < c_AF` (in particular
    `cAFCube L.repDim (killingRatio L) (simpleLieDim L)`) from asymptotic matching to
    `twoPointRadialAF c_AF`. -/
def shortDistanceAFClause_of_twoPointRadialAF
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        core.β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * core.a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * core.a_lat m))))
      atTop (𝓝 0))
    (hSchwinger1_zero : ∀ f : OffDiagSchwartzSubmodule 1, core.schwinger 1 f = 0)
    (twoPointRadial : ℝ → ℝ)
    (hRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0))
    (hRadial_rep : ∀ F : OffDiagSchwartzSubmodule 2,
      core.schwinger 2 F =
        ∫ x : SpacetimeN 2, F.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ))
    (hModel_diff : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        (twoPointRadial r - twoPointRadialAF c_AF r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ShortDistanceAsymptoticFreedomClause4D G L core :=
  have hmodel_lim :=
    (cAFCube_and_twoPointRadialAF_laws (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup one_pos hc_AF).2.2.2.2.2.2.2.2.2.2.2
  have hAF_lim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
    have hsum := hModel_diff.add hmodel_lim
    rw [zero_add] at hsum
    exact hsum.congr fun r ↦ by ring
  buildAsymptoticFreedomClause4D hΛ_pos hc_AF hTwoLoop 0
    (fun f ↦ by rw [hSchwinger1_zero f, zero_mul])
    twoPointRadial hRadial_cont
    (fun F ↦ by rw [zero_pow two_ne_zero, zero_mul, sub_zero]; exact hRadial_rep F)
    hAF_lim

/-- **USAA1c-2 (`shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`):**
    Upgrades `MultiChannelContinuumDischarges4D.shortDistanceAF_of_lattice_siteCorr_model` in two
    essential ways:
    1. Replaces the fixed constant `c_AF_ym G L` by any `0 < c_AF` (in particular `cAFCube`);
    2. Replaces the diagonal-vulnerable `δ < r` quantifier by the strictly off-diagonal separation
       condition `4 * δ ≤ r` (`mem_shellS_of_near` already chooses `4 * δ_k ≤ r`). -/
def shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * a_lat m))))
      atTop (𝓝 0))
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ShortDistanceAsymptoticFreedomClause4D G L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
        hEuclid hgap) :=
  let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
  let rad := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
  have hmod_cont : ContinuousOn (twoPointRadialAF c_AF) (Set.Ioi 0) :=
    (cAFCube_and_twoPointRadialAF_laws (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup one_pos hc_AF).2.2.2.2.2.2.2.2.2.2.1
  have hModel_diff : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * (rad r - twoPointRadialAF c_AF r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨r₀, hr₀_pos, hr₀_af⟩ := hLat_af (ε / 2) (half_pos hε)
    refine ⟨min r₀ (1 / 2), lt_min hr₀_pos (by norm_num), fun {r} hr_oi hr_dist ↦ ?_⟩
    replace hr_oi : 0 < r := hr_oi
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_oi] at hr_dist
    have hr_le : r ≤ r₀ := hr_dist.le.trans (min_le_left _ _)
    let x_r : SpacetimeN 2 := ![0, ![r, 0, 0, 0]]
    have hnorm_xr : euclidNorm4 (x_r 0 - x_r 1) = r := by
      unfold euclidNorm4; rw [euclidNormSq4_eq]
      have hsq : ((x_r 0 - x_r 1) 0) ^ 2 + ((x_r 0 - x_r 1) 1) ^ 2 + ((x_r 0 - x_r 1) 2) ^ 2 +
          ((x_r 0 - x_r 1) 3) ^ 2 = r ^ 2 := by
        simp [x_r]
      rw [hsq, Real.sqrt_sq hr_oi.le]
    have hx_r_sep : ∀ i j : Fin 2, i ≠ j → r ^ 2 ≤ euclidNormSq4 (x_r i - x_r j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · rw [euclidNormSq4_eq]; simp [x_r]
      · rw [euclidNormSq4_eq]; simp [x_r]
      · exact (hij rfl).elim
    let W_r : ℝ := 1 + r ^ 8 * (Real.log (1 / r)) ^ 2
    have hW_r_pos : 0 < W_r := by dsimp [W_r]; positivity
    let D_rad : ℝ → ℝ := fun s ↦ rad s - twoPointRadialAF c_AF s
    have hD_cont_on : ContinuousOn D_rad (Set.Ioi 0) :=
      (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal).sub hmod_cont
    have hnorm_cont : Continuous (fun x : SpacetimeN 2 ↦ euclidNorm4 (x 0 - x 1)) := by
      unfold euclidNorm4
      exact Real.continuous_sqrt.comp (continuous_euclidNormSq4.comp
        ((continuous_apply 0).sub (continuous_apply 1)))
    have hcomp_cont_at : ContinuousAt (fun x : SpacetimeN 2 ↦ D_rad (euclidNorm4 (x 0 - x 1)))
        x_r := by
      have hd_at : ContinuousAt D_rad (euclidNorm4 (x_r 0 - x_r 1)) :=
        hD_cont_on.continuousAt (Ioi_mem_nhds (by rwa [hnorm_xr]))
      exact ContinuousAt.comp (g := D_rad) (f := fun x : SpacetimeN 2 ↦ euclidNorm4 (x 0 - x 1))
        (x := x_r) hd_at hnorm_cont.continuousAt
    obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp hcomp_cont_at
      ((ε / 4) / W_r) (div_pos (by positivity) hW_r_pos)
    obtain ⟨k, hk⟩ := exists_pow_half_le (lt_min (by positivity : 0 < r / 8) (half_pos hr_b))
    let δ_k : ℝ := (1 / 2 : ℝ) ^ k
    have hδ_k_pos : 0 < δ_k := pow_half_pos k
    have h4δ_r : 4 * δ_k ≤ r := by linarith [hk.trans (min_le_left _ _)]
    have hδ_lt_rb : δ_k < r_b := by linarith [hk.trans (min_le_right _ _), hr_b]
    let gk := trS x_r (prodBump δ_k hδ_k_pos 2)
    have hmem_gk : gk ∈ OffDiagSchwartzSubmodule 2 :=
      (mem_shellS.mp (mem_shellS_of_near hr_oi hδ_k_pos h4δ_r hx_r_sep
        (fun x hx i ↦ near_of_trS_prodBump_ne_zero hδ_k_pos hx i))).1
    let G_k : OffDiagSchwartzSubmodule 2 := ⟨gk, hmem_gk⟩
    have hgk_int1 : ∫ x : SpacetimeN 2, gk x = 1 :=
      (integral_sub_right_eq_self (fun x ↦ prodBump δ_k hδ_k_pos 2 x) x_r).trans
        (integral_prodBump _ _ 2)
    have hgk_norm1 : ∫ x : SpacetimeN 2, ‖gk x‖ = 1 :=
      (integral_sub_right_eq_self (fun x ↦ ‖prodBump δ_k hδ_k_pos 2 x‖) x_r).trans
        (integral_norm_prodBump _ _ 2)
    have hint_rad := integrable_offDiag2_mul_radial G_k
      (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal)
    have hint_mod := integrable_offDiag2_mul_radial G_k hmod_cont
    let fac_r : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2
    have hfac_nn : 0 ≤ fac_r := by dsimp [fac_r]; positivity
    have hlat_tend : Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        fac_r * ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 gk -
          ∫ x : SpacetimeN 2, gk x * (twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)) : ℂ)‖)
        atTop (𝓝 (fac_r * ‖(∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
          ∫ x : SpacetimeN 2,
            gk x * (twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)) : ℂ)‖)) := by
      have hconv_rad : Tendsto (fun m : ℕ ↦
          have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (a_lat m) (φ_lat m) 2 gk)
          atTop (𝓝 (∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ))) := by
        rw [← schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal G_k]
        exact hLattice_origin 2 G_k
      exact ((hconv_rad.sub tendsto_const_nhds).norm).const_mul fac_r
    have hev_af : ∀ᶠ m : ℕ in atTop,
        (have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        fac_r * ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 gk -
          ∫ x : SpacetimeN 2, gk x * (twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)) : ℂ)‖) ≤
          ε / 2 := by
      filter_upwards [hr₀_af r hr_oi hr_le hδ_k_pos h4δ_r] with m hm
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      dsimp only
      rw [latticeSchwinger_apply_siteCorr]
      have hint_sc : Integrable (fun x : SpacetimeN 2 ↦ gk x *
          ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 x : ℝ) : ℂ)) volume := by
        have heq_sc : siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 = latticeMixedSiteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (a_lat m) 2 (fun _ ↦ φ_lat m) := rfl
        rw [heq_sc]
        exact (gk.integrable (μ := volume)).mul_of_top_left
          (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq
            (β_lat m) (cube4 (N_lat m)) (a_lat m) 2 (fun _ ↦ φ_lat m))
      rw [← integral_sub hint_sc hint_mod]
      by_cases hfac0 : fac_r = 0
      · rw [hfac0, zero_mul]; positivity
      · have hfac_pos : 0 < fac_r := lt_of_le_of_ne hfac_nn (Ne.symm hfac0)
        have hpt_m : ∀ x : SpacetimeN 2,
            ‖gk x * ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (φ_lat m) 2 x : ℝ) : ℂ) -
              gk x * (twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)) : ℂ)‖ ≤
              ‖gk x‖ * ((ε / 2) / fac_r) := by
          intro x
          by_cases hgx : gk x = 0
          · simp [hgx]
          · have hn0 := near_of_trS_prodBump_ne_zero hδ_k_pos hgx 0
            have hn1 := near_of_trS_prodBump_ne_zero hδ_k_pos hgx 1
            have hx0_sq : euclidNormSq4 (x 0) ≤ δ_k ^ 2 :=
              le_of_lt (by simpa [x_r] using hn0)
            have hx1_sq : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ_k ^ 2 :=
              le_of_lt (by simpa [x_r] using hn1)
            have hbd_m := hm x hx0_sq hx1_sq
            have hdiv : |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (φ_lat m) 2 x - twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤
                (ε / 2) / fac_r :=
              (le_div_iff₀' hfac_pos).mpr hbd_m
            rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
        have hle_i := norm_integral_le_of_norm_le
          ((gk.integrable (μ := volume)).norm.mul_const ((ε / 2) / fac_r))
          (Eventually.of_forall hpt_m)
        rw [integral_mul_const, hgk_norm1, one_mul] at hle_i
        calc fac_r * ‖∫ x : SpacetimeN 2, (gk x * _ - gk x * _)‖
            ≤ fac_r * ((ε / 2) / fac_r) := mul_le_mul_of_nonneg_left hle_i hfac_nn
          _ = ε / 2 := mul_div_cancel₀ (ε / 2) hfac_pos.ne'
    have hlim_le : fac_r * ‖∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)‖ ≤
        ε / 2 := by
      have hsub_eq : (∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
          (∫ x : SpacetimeN 2,
            gk x * (twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)) : ℂ)) =
          ∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ) := by
        rw [← integral_sub hint_rad hint_mod]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [D_rad]; push_cast; ring
      rw [← hsub_eq]
      exact le_of_tendsto hlat_tend hev_af
    have hint_D : Integrable (fun x : SpacetimeN 2 ↦ gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ))
        volume := by
      refine (hint_rad.sub hint_mod).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, D_rad, rad, G_k, Complex.ofReal_sub]
      ring
    have hint_Dc : Integrable (fun x : SpacetimeN 2 ↦ gk x * (D_rad r : ℂ)) volume :=
      (gk.integrable (μ := volume)).mul_const (D_rad r : ℂ)
    have hc_D : ∫ x : SpacetimeN 2, gk x * (D_rad r : ℂ) = (D_rad r : ℂ) := by
      rw [integral_mul_const, hgk_int1, one_mul]
    have hosc_le : ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
        (D_rad r : ℂ)‖ ≤ (ε / 4) / W_r := by
      rw [← hc_D, ← integral_sub hint_D hint_Dc]
      have hpt_osc : ∀ x : SpacetimeN 2,
          ‖gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ) - gk x * (D_rad r : ℂ)‖ ≤
            ‖gk x‖ * ((ε / 4) / W_r) := by
        intro x
        by_cases hx : ‖x - x_r‖ ≤ δ_k
        · have hd : dist x x_r < r_b := by rw [dist_eq_norm]; linarith
          have hlt := hball hd
          rw [Real.dist_eq, hnorm_xr] at hlt
          rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        · have hgk0 : gk x = 0 := prodBump_eq_zero_of_lt_norm hδ_k_pos (not_le.mp hx)
          simp only [hgk0, zero_mul, sub_self, norm_zero, le_refl]
      have hle_o := norm_integral_le_of_norm_le
        ((gk.integrable (μ := volume)).norm.mul_const ((ε / 4) / W_r))
        (Eventually.of_forall hpt_osc)
      rwa [integral_mul_const, hgk_norm1, one_mul] at hle_o
    have hfac_osc : fac_r * ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
        (D_rad r : ℂ)‖ ≤ ε / 4 := by
      have hfac_le_W : fac_r ≤ W_r := by dsimp [W_r]; linarith
      calc fac_r * ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
              (D_rad r : ℂ)‖
          ≤ W_r * ((ε / 4) / W_r) :=
            mul_le_mul hfac_le_W hosc_le (norm_nonneg _) hW_r_pos.le
        _ = ε / 4 := mul_div_cancel₀ (ε / 4) hW_r_pos.ne'
    rw [Real.dist_eq, sub_zero]
    have htri : |D_rad r| ≤
        ‖∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)‖ +
        ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) - (D_rad r : ℂ)‖ := by
      have hn : |D_rad r| = ‖(D_rad r : ℂ)‖ := (Complex.norm_real (D_rad r)).symm
      rw [hn]
      simpa [sub_sub_cancel] using
        norm_sub_le (∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ))
          ((∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) - (D_rad r : ℂ))
    have hmul_tri := mul_le_mul_of_nonneg_left htri hfac_nn
    rw [mul_add] at hmul_tri
    rw [abs_mul, abs_of_nonneg hfac_nn]
    linarith
  shortDistanceAFClause_of_twoPointRadialAF (core := core) hΛ_pos hc_AF hTwoLoop
    (fun f ↦ (hSchw1_zero f).trans (zero_mul _)) rad
    (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal)
    (fun F ↦ schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal F)
    hModel_diff

/-! ## Section 2 (`USAA2`): `afAlignedRefBump4D`, Integer Lattice-Shift Alignment, and
Unconditional Elimination of `(2A.3)` `huv_prop` from `(2A.4)` `4 * δ ≤ r` `hLat_af` -/

/-- Narrowed positive-time Schwartz bump of sup-radius `r_uv / 80` around
    `shortDistanceRefCentre r_uv = ((3 / 40) * r_uv, 0, 0, 0)`, supported inside `t₀ = r_uv / 20`
    and `R = r_uv / 8`. Shifting reflected pairs by `a * ![⌊(3 / 40) * r_uv / a⌋, 0, 0, 0]`
    aligns them inside `B(0, δ) × B(r e₀, δ)` at `r = (3 / 20) * r_uv` and `δ = (3 / 100) * r_uv`
    with `4 * δ = (12 / 100) * r_uv ≤ (15 / 100) * r_uv = r`. -/
def afAlignedRefBump4D (r_uv : ℝ) (hr_uv : 0 < r_uv) : TimePositiveSchwartz4D :=
  let w := r_uv / 80
  have hw : 0 < w := div_pos hr_uv (by norm_num)
  let c := shortDistanceRefCentre r_uv
  { R := r_uv / 8
    t₀ := r_uv / 20
    hR := div_pos hr_uv (by norm_num)
    ht₀ := div_pos hr_uv (by norm_num)
    f := cubeBump4D w hw c
    hf_bdd := fun v hv ↦ by
      have hc : ∀ μ : Fin 4, |v μ - c μ| < w := cubeBump4DRaw_coord_lt_of_ne_zero hw hv
      have h0 := abs_lt.mp (hc 0)
      have h1 := abs_lt.mp (hc 1)
      have h2 := abs_lt.mp (hc 2)
      have h3 := abs_lt.mp (hc 3)
      simp only [c, shortDistanceRefCentre, ↓reduceIte,
        (by decide : (1 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 0),
        (by decide : (3 : Fin 4) ≠ 0), sub_zero] at h0 h1 h2 h3
      dsimp only [w] at h0 h1 h2 h3
      rw [euclidNormSq4_eq]
      have hs0 : (v 0) ^ 2 ≤ (7 * r_uv / 80) ^ 2 := by nlinarith [h0.1, h0.2]
      have hs1 : (v 1) ^ 2 ≤ (r_uv / 80) ^ 2 := by nlinarith [h1.1, h1.2]
      have hs2 : (v 2) ^ 2 ≤ (r_uv / 80) ^ 2 := by nlinarith [h2.1, h2.2]
      have hs3 : (v 3) ^ 2 ≤ (r_uv / 80) ^ 2 := by nlinarith [h3.1, h3.2]
      nlinarith [sq_pos_of_pos hr_uv]
    hf_pos := fun v hv ↦ by
      have h0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hw hv 0)
      simp only [c, shortDistanceRefCentre, ↓reduceIte] at h0
      dsimp only [w] at h0
      linarith [h0.1]
    hf_im := cubeBump4D_im_eq_zero w hw c
    hf_re_nonneg := cubeBump4D_re_nonneg w hw c
    hf_int_pos := cubeBump_integral_re_pos w hw c }

/-- Deep-UV octave (`r_uv = uvOctaveScale ℓ_conf s₀ = 2^{-s₀} * ℓ_conf`) specialization of
    `afAlignedRefBump4D`. -/
def deepUVAfAlignedBump4D (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (s₀ : ℕ) : TimePositiveSchwartz4D :=
  afAlignedRefBump4D (uvOctaveScale ℓ_conf s₀) (mul_pos (pow_pos (by norm_num) s₀) hℓ)

/-- Integer lattice shift vector `![⌊(3 / 40) * r_uv / a⌋, 0, 0, 0] : Fin 4 → ℤ` centering
    reflected pairs of `afAlignedRefBump4D r_uv` onto `B(0, δ) × B(r e₀, δ)`. -/
def afAlignedShiftInt (r_uv a : ℝ) : Fin 4 → ℤ :=
  fun μ ↦ if μ = 0 then ⌊(3 / 40 : ℝ) * r_uv / a⌋ else 0

private lemma sq_le_sq_of_symm_bounds {t w : ℝ} (hlo : -w ≤ t) (hhi : t ≤ w) :
    t ^ 2 ≤ w ^ 2 := by
  nlinarith

private lemma sq_ge_sq_of_pos_le {a b : ℝ} (ha : 0 ≤ a) (hle : a ≤ b) :
    a ^ 2 ≤ (-b) ^ 2 := by
  nlinarith

private lemma sep_four_sq_le {s0 s1 s2 s3 r_uv : ℝ}
    (h0 : s0 ≤ (7 * r_uv / 40) ^ 2) (h1 : s1 ≤ (r_uv / 40) ^ 2)
    (h2 : s2 ≤ (r_uv / 40) ^ 2) (h3 : s3 ≤ (r_uv / 40) ^ 2) :
    s0 + s1 + s2 + s3 ≤ ((5 / 3 : ℝ) * ((3 / 20 : ℝ) * r_uv)) ^ 2 := by
  have hr2 : 0 ≤ r_uv ^ 2 := sq_nonneg r_uv
  linarith

private lemma ball_four_sq_le {s0 s1 s2 s3 r_uv : ℝ}
    (h0 : s0 ≤ (6 * r_uv / 400) ^ 2) (h1 : s1 ≤ (5 * r_uv / 400) ^ 2)
    (h2 : s2 ≤ (5 * r_uv / 400) ^ 2) (h3 : s3 ≤ (5 * r_uv / 400) ^ 2) :
    s0 + s1 + s2 + s3 ≤ ((3 / 100 : ℝ) * r_uv) ^ 2 := by
  have hr2 : 0 ≤ r_uv ^ 2 := sq_nonneg r_uv
  linarith

/-- **USAA2a (`afAlignedRefBump4D_shift_alignment` — zero open `Prop` binders):**
    For every `0 < r_uv`, `0 < a ≤ r_uv / 400`, shift-covariant observable `φ`, and configuration
    `x : SpacetimeN 2` in the support of `reflPairOffDiag` of `afAlignedRefBump4D r_uv hr_uv`,
    translating both slots by `a * afAlignedShiftInt r_uv a` (`y := x + ...`) preserves
    `y 0 - y 1 = x 0 - x 1` and `siteCorr s β N a φ 2 y = siteCorr s β N a φ 2 x` while placing
    `(y 0, y 1)` inside `B(0, δ) × B(![r, 0, 0, 0], δ)` at `r = (3 / 20) * r_uv` and
    `δ = (3 / 100) * r_uv` (`4 * δ ≤ r`, `(2 / 3) * r ≤ euclidNorm4 (x 0 - x 1) ≤ (5 / 3) * r`). -/
theorem afAlignedRefBump4D_shift_alignment
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {r_uv a : ℝ} (hr_uv : 0 < r_uv) (ha_pos : 0 < a) (ha_le : a ≤ r_uv / 400)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (z v : Site4D N) (U : Link4D N → G), φ (z + v) (shiftConfig v U) = φ z U) :
    let B := afAlignedRefBump4D r_uv hr_uv
    let r := (3 / 20 : ℝ) * r_uv
    let δ := (3 / 100 : ℝ) * r_uv
    B.t₀ = r_uv / 20 ∧
    B.R = r_uv / 8 ∧
    0 < ((∫ v : Spacetime4, B.f v).re) ^ 2 ∧
    0 < r ∧
    0 < δ ∧
    4 * δ ≤ r ∧
    ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      let k_m := afAlignedShiftInt r_uv a
      let y : SpacetimeN 2 := x + fun _ : Fin 2 ↦ fun μ : Fin 4 ↦ a * (k_m μ : ℝ)
      (2 / 3 : ℝ) * r ≤ euclidNorm4 (x 0 - x 1) ∧
      euclidNorm4 (x 0 - x 1) ≤ (5 / 3 : ℝ) * r ∧
      y 0 - y 1 = x 0 - x 1 ∧
      euclidNormSq4 (y 0) ≤ δ ^ 2 ∧
      euclidNormSq4 (y 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 ∧
      siteCorr s β N a φ 2 y = siteCorr s β N a φ 2 x := by
  intro B r δ
  refine ⟨rfl, rfl, sq_pos_of_pos B.hf_int_pos, by dsimp [r]; positivity,
    by dsimp [δ]; positivity, by dsimp [r, δ]; linarith, fun x hx ↦ ?_⟩
  intro k_m y
  rw [reflPair_apply] at hx
  have hx0_ne : B.f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hx1_ne : B.f (x 1) ≠ 0 := fun h1 ↦ hx (by simp [h1])
  have hw_pos : 0 < r_uv / 80 := div_pos hr_uv (by norm_num)
  have hc0 : ∀ μ : Fin 4, |timeReflEquiv4 (x 0) μ - shortDistanceRefCentre r_uv μ| < r_uv / 80 :=
    cubeBump4DRaw_coord_lt_of_ne_zero hw_pos hx0_ne
  have hc1 : ∀ μ : Fin 4, |x 1 μ - shortDistanceRefCentre r_uv μ| < r_uv / 80 :=
    cubeBump4DRaw_coord_lt_of_ne_zero hw_pos hx1_ne
  clear hx hx0_ne hx1_ne B
  have hx0_0 := abs_lt.mp (hc0 0)
  have hx0_1 := abs_lt.mp (hc0 1)
  have hx0_2 := abs_lt.mp (hc0 2)
  have hx0_3 := abs_lt.mp (hc0 3)
  have hx1_0 := abs_lt.mp (hc1 0)
  have hx1_1 := abs_lt.mp (hc1 1)
  have hx1_2 := abs_lt.mp (hc1 2)
  have hx1_3 := abs_lt.mp (hc1 3)
  clear hc0 hc1
  have hrefl0 : timeReflEquiv4 (x 0) 0 = -(x 0 0) := rfl
  have hrefl1 : timeReflEquiv4 (x 0) 1 = x 0 1 := rfl
  have hrefl2 : timeReflEquiv4 (x 0) 2 = x 0 2 := rfl
  have hrefl3 : timeReflEquiv4 (x 0) 3 = x 0 3 := rfl
  rw [hrefl0] at hx0_0; rw [hrefl1] at hx0_1; rw [hrefl2] at hx0_2; rw [hrefl3] at hx0_3
  simp only [shortDistanceRefCentre, ↓reduceIte,
    (by decide : (1 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 0),
    (by decide : (3 : Fin 4) ≠ 0), sub_zero] at hx0_0 hx0_1 hx0_2 hx0_3 hx1_0 hx1_1 hx1_2 hx1_3
  have hlo_sq : ((2 / 3 : ℝ) * r) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := by
    have hgap0 : (2 / 3 : ℝ) * r ≤ x 1 0 - x 0 0 := by dsimp [r]; linarith
    have hsq0 : ((2 / 3 : ℝ) * r) ^ 2 ≤ (x 0 0 - x 1 0) ^ 2 := by
      have hneg : -(x 1 0 - x 0 0) = x 0 0 - x 1 0 := by ring
      rw [← hneg]
      exact sq_ge_sq_of_pos_le (by dsimp [r]; positivity) hgap0
    exact hsq0.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ ((x 0 - x 1) μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hhi_sq : euclidNormSq4 (x 0 - x 1) ≤ ((5 / 3 : ℝ) * r) ^ 2 := by
    rw [euclidNormSq4_eq]
    simp only [Pi.sub_apply]
    exact sep_four_sq_le
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
  have hsep_lo : (2 / 3 : ℝ) * r ≤ euclidNorm4 (x 0 - x 1) := by
    unfold euclidNorm4
    rw [← Real.sqrt_sq (by dsimp [r]; positivity : 0 ≤ (2 / 3 : ℝ) * r)]
    exact Real.sqrt_le_sqrt hlo_sq
  have hsep_hi : euclidNorm4 (x 0 - x 1) ≤ (5 / 3 : ℝ) * r := by
    unfold euclidNorm4
    rw [← Real.sqrt_sq (by dsimp [r]; positivity : 0 ≤ (5 / 3 : ℝ) * r)]
    exact Real.sqrt_le_sqrt hhi_sq
  have hdiff_eq : y 0 - y 1 = x 0 - x 1 := by
    funext μ
    change (x 0 μ + a * (k_m μ : ℝ)) - (x 1 μ + a * (k_m μ : ℝ)) = x 0 μ - x 1 μ
    ring
  set u_a : ℝ := (3 / 40 : ℝ) * r_uv / a
  have hfl_le : a * (⌊u_a⌋ : ℝ) ≤ (3 / 40 : ℝ) * r_uv := by
    have hm := mul_le_mul_of_nonneg_left (Int.floor_le u_a) ha_pos.le
    have hc : a * u_a = (3 / 40 : ℝ) * r_uv := mul_div_cancel₀ _ ha_pos.ne'
    rwa [hc] at hm
  have hfl_gt : (3 / 40 : ℝ) * r_uv - a < a * (⌊u_a⌋ : ℝ) := by
    have hm := mul_lt_mul_of_pos_left (Int.lt_floor_add_one u_a) ha_pos
    have hc : a * u_a = (3 / 40 : ℝ) * r_uv := mul_div_cancel₀ _ ha_pos.ne'
    rw [hc, mul_add, mul_one] at hm
    linarith
  have hk0 : a * (k_m 0 : ℝ) = a * (⌊u_a⌋ : ℝ) := by
    change a * ((if (0 : Fin 4) = 0 then ⌊(3 / 40 : ℝ) * r_uv / a⌋ else 0 : ℤ) : ℝ) =
      a * (⌊u_a⌋ : ℝ)
    simp only [↓reduceIte, u_a]
  have hk1 : a * (k_m 1 : ℝ) = 0 := by
    change a * ((if (1 : Fin 4) = 0 then ⌊(3 / 40 : ℝ) * r_uv / a⌋ else 0 : ℤ) : ℝ) = 0
    simp only [(by decide : (1 : Fin 4) ≠ 0), ↓reduceIte, Int.cast_zero, mul_zero]
  have hk2 : a * (k_m 2 : ℝ) = 0 := by
    change a * ((if (2 : Fin 4) = 0 then ⌊(3 / 40 : ℝ) * r_uv / a⌋ else 0 : ℤ) : ℝ) = 0
    simp only [(by decide : (2 : Fin 4) ≠ 0), ↓reduceIte, Int.cast_zero, mul_zero]
  have hk3 : a * (k_m 3 : ℝ) = 0 := by
    change a * ((if (3 : Fin 4) = 0 then ⌊(3 / 40 : ℝ) * r_uv / a⌋ else 0 : ℤ) : ℝ) = 0
    simp only [(by decide : (3 : Fin 4) ≠ 0), ↓reduceIte, Int.cast_zero, mul_zero]
  have hy0_sq : euclidNormSq4 (y 0) ≤ δ ^ 2 := by
    rw [euclidNormSq4_eq]
    change (x 0 0 + a * (k_m 0 : ℝ)) ^ 2 + (x 0 1 + a * (k_m 1 : ℝ)) ^ 2 +
        (x 0 2 + a * (k_m 2 : ℝ)) ^ 2 + (x 0 3 + a * (k_m 3 : ℝ)) ^ 2 ≤
      ((3 / 100 : ℝ) * r_uv) ^ 2
    rw [hk0, hk1, hk2, hk3, add_zero, add_zero, add_zero]
    exact ball_four_sq_le
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
  have hy1_sq : euclidNormSq4 (y 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 := by
    rw [euclidNormSq4_eq]
    change (x 1 0 + a * (k_m 0 : ℝ) - r) ^ 2 + (x 1 1 + a * (k_m 1 : ℝ) - 0) ^ 2 +
        (x 1 2 + a * (k_m 2 : ℝ) - 0) ^ 2 + (x 1 3 + a * (k_m 3 : ℝ) - 0) ^ 2 ≤
      ((3 / 100 : ℝ) * r_uv) ^ 2
    rw [hk0, hk1, hk2, hk3]
    dsimp only [r]
    exact ball_four_sq_le
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
      (sq_le_sq_of_symm_bounds (by linarith) (by linarith))
  exact ⟨hsep_lo, hsep_hi, hdiff_eq, hy0_sq, hy1_sq,
    siteCorr_add_lattice s β N φ hφ 2 k_m x⟩

/-- **USAA2b-1 (`hv_floor_of_offDiag_hLat_af_general`):**
    Unconditional derivation of the positive-time reflected variance floor `hv_floor` (both
    pointwise on `reflPairOffDiag` and integrated on `latVar`) from off-diagonal (`4 * δ ≤ r`)
    short-distance two-point asymptotic-freedom convergence `hLat_af` to `twoPointRadialAF c_AF`
    (`0 < c_AF`), with **zero** separate `huv_prop` hypothesis. -/
theorem hv_floor_of_offDiag_hLat_af_general
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {ℓ_conf c_R c_AF : ℝ} (hℓ : 0 < ℓ_conf) (hc_AF : 0 < c_AF)
    (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (aff (canonicalCubeScale c_R a_lat m)
                (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
                (plaqCubeCellField s)) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
          siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
          latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField s) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af (c_AF / 600) (div_pos hc_AF (by norm_num))
  have htarget_pos : 0 < min r₀ (Real.exp (-1)) / ((3 / 20 : ℝ) * ℓ_conf) :=
    div_pos (lt_min hr₀_pos (Real.exp_pos (-1))) (by positivity)
  obtain ⟨s₀, hs₀⟩ := exists_pow_half_le htarget_pos
  set r_uv := uvOctaveScale ℓ_conf s₀
  have hr_uv_pos : 0 < r_uv := mul_pos (pow_pos (by norm_num) s₀) hℓ
  set r := (3 / 20 : ℝ) * r_uv
  set δ := (3 / 100 : ℝ) * r_uv
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h4δ : 4 * δ ≤ r := by dsimp [r, δ]; linarith
  have hr_le_min : r ≤ min r₀ (Real.exp (-1)) := by
    have hm := (le_div_iff₀ (by positivity : 0 < (3 / 20 : ℝ) * ℓ_conf)).mp hs₀
    calc r = (1 / 2 : ℝ) ^ s₀ * ((3 / 20 : ℝ) * ℓ_conf) := by
            dsimp [r, r_uv, uvOctaveScale]; ring
      _ ≤ min r₀ (Real.exp (-1)) := hm
  have hr_le_r₀ : r ≤ r₀ := hr_le_min.trans (min_le_left _ _)
  have hr_le_exp : r ≤ Real.exp (-1) := hr_le_min.trans (min_le_right _ _)
  have hlog_ge1 : 1 ≤ Real.log (1 / r) :=
    (twoPointRadialAF_window_lower_bound hc_AF hr_pos hr_le_exp
      (by linarith : (2 / 3 : ℝ) * r ≤ r) (by linarith : r ≤ (5 / 3 : ℝ) * r)).1
  set fac_r : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2
  have hfac_pos : 0 < fac_r := mul_pos (pow_pos hr_pos 8) (by nlinarith)
  set c_uv : ℝ := (c_AF / 600) / fac_r
  have hc_uv_pos : 0 < c_uv := div_pos (div_pos hc_AF (by norm_num)) hfac_pos
  set B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_ev : ∀ᶠ m : ℕ in atTop, a_lat m ≤ r_uv / 400 :=
    ha_zero.eventually (eventually_le_nhds (div_pos hr_uv_pos (by norm_num)))
  have hwin : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      c_uv ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) 2 x := by
    filter_upwards [hr₀ r hr_pos hr_le_r₀ hδ_pos h4δ, ha_ev] with m hm_af hm_a x hx
    set φ_aff := aff (canonicalCubeScale c_R a_lat m)
      (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) (plaqCubeCellField s)
    have hφ_shift : ∀ (z v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        φ_aff (z + v) (shiftConfig v U) = φ_aff z U := fun z v U ↦ by
      dsimp only [φ_aff, aff]
      rw [plaqCubeCellField_shift]
    have halign := (afAlignedRefBump4D_shift_alignment s (β_lat m) (cube4 (N_lat m))
      hr_uv_pos (ha_pos m) hm_a φ_aff hφ_shift).2.2.2.2.2.2 x hx
    rcases halign with ⟨hu_lo, hu_hi, hdiff_eq, hy0_sq, hy1_sq, hcorr_eq⟩
    have haf_y := hm_af _ hy0_sq hy1_sq
    rw [hcorr_eq, hdiff_eq] at haf_y
    have herr : |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_aff 2 x -
        twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ c_uv :=
      (le_div_iff₀' hfac_pos).mpr haf_y
    have hmod_lb := (twoPointRadialAF_window_lower_bound hc_AF hr_pos hr_le_exp hu_lo hu_hi).2
    have h2c_uv : 2 * c_uv = (c_AF / 300) / fac_r := by dsimp [c_uv]; ring
    rw [← h2c_uv] at hmod_lb
    have haff_eq : siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_aff 2 x =
        (canonicalCubeScale c_R a_lat m) ^ 2 *
          siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) 2 x := by
      unfold siteCorr siteCorrSites
      set σ := fun i : Fin 2 ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x i)
      have hpt : (fun U ↦ ∏ i : Fin 2, φ_aff (σ i) U) =
          fun U ↦ (canonicalCubeScale c_R a_lat m) ^ 2 *
            ∏ i : Fin 2,
              centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) (σ i) U := by
        funext U
        simp only [Fin.prod_univ_two, φ_aff, aff, centred]
        ring
      rw [hpt]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m)
        (cube4 (N_lat m)) _ _
    rw [← haff_eq]
    linarith [(abs_le.mp herr).1]
  -- Integrate `hwin` against the non-negative real packet `reflPairOffDiag` (`latVar_eq_centred`)!
  set v₀ := c_uv * ((∫ v : Spacetime4, B.f v).re) ^ 2
  have hv₀_pos : 0 < v₀ := mul_pos hc_uv_pos (sq_pos_of_pos B.hf_int_pos)
  refine ⟨s₀, c_uv, v₀, hc_uv_pos, hv₀_pos, hwin, ?_⟩
  set P := (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1
  have hP_re : ∀ x : SpacetimeN 2, P x = ((P x).re : ℂ) := fun x ↦ by
    have him0 : (P x).im = 0 := by
      dsimp [P]; rw [reflPair_apply]
      have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
      have h1 : (B.f (x 1)).im = 0 := B.hf_im _
      rw [Complex.conj_eq_iff_im.mpr h0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
    exact Complex.ext rfl (by simp [him0])
  have hP_nn : ∀ x : SpacetimeN 2, 0 ≤ (P x).re := fun x ↦ by
    dsimp [P]; rw [reflPair_apply]
    have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
    have h1 : (B.f (x 1)).im = 0 := B.hf_im _
    rw [Complex.conj_eq_iff_im.mpr h0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
    exact mul_nonneg (B.hf_re_nonneg _) (B.hf_re_nonneg _)
  have hP_int_eq : (∫ x : SpacetimeN 2, (P x).re) = ((∫ v : Spacetime4, B.f v).re) ^ 2 := by
    have h1 := integral_reflPair B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
    have hf_int_im : (∫ v : Spacetime4, B.f v).im = 0 := by
      have him_comm := (Complex.imCLM.integral_comp_comm (B.f.integrable (μ := volume))).symm
      change (∫ v : Spacetime4, B.f v).im = ∫ v : Spacetime4, (B.f v).im at him_comm
      rw [him_comm]; simp [B.hf_im]
    have hre_pull : (∫ x : SpacetimeN 2, P x).re = ∫ x : SpacetimeN 2, (P x).re :=
      (Complex.reCLM.integral_comp_comm (P.integrable (μ := volume))).symm
    rw [← hre_pull]; dsimp [P]
    rw [h1, Complex.conj_eq_iff_im.mpr hf_int_im, Complex.mul_re, hf_int_im, mul_zero, sub_zero,
      sq]
  have hP_re_int : Integrable (fun x : SpacetimeN 2 ↦ (P x).re) volume :=
    Complex.reCLM.integrable_comp (P.integrable (μ := volume))
  filter_upwards [hwin] with m hm
  rw [latVar_eq_centred hs (β_lat m) (a_lat m)
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun z v U ↦ plaqCubeCellField_shift s z v U),
    latticeSchwinger_apply_siteCorr]
  set Z2 := (canonicalCubeScale c_R a_lat m) ^ 2
  set corr := siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) 2
  have hmem : MemLp (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ)) ⊤ volume :=
    memLp_siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) _ 2
  have hprod_swap : Integrable (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ) * P x) volume :=
    (P.integrable (μ := volume)).bdd_mul hmem.aestronglyMeasurable
      (c := siteCorrBound s (β_lat m) (cube4 (N_lat m)) _ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_siteCorr_le _ _ _ _ _ 2 x)
  have hprod_c : Integrable (fun x : SpacetimeN 2 ↦ P x * ((corr x : ℝ) : ℂ)) volume :=
    hprod_swap.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hpt_re : ∀ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re = (P x).re * corr x :=
    fun x ↦ by
      conv_lhs => rw [hP_re x]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hreal_int : (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
      ∫ x : SpacetimeN 2, (P x).re * corr x := by
    have hcomm := (Complex.reCLM.integral_comp_comm hprod_c).symm
    change (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
      ∫ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re at hcomm
    rw [hcomm]
    exact integral_congr_ae (Eventually.of_forall hpt_re)
  change v₀ ≤ Z2 * (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re
  rw [hreal_int, ← integral_const_mul]
  have hcorr_int : Integrable (fun x : SpacetimeN 2 ↦ Z2 * ((P x).re * corr x)) volume := by
    have hre_p : Integrable (fun x : SpacetimeN 2 ↦ (P x * ((corr x : ℝ) : ℂ)).re) volume :=
      Complex.reCLM.integrable_comp hprod_c
    have hrew : (fun x : SpacetimeN 2 ↦ Z2 * ((P x).re * corr x)) =
        fun x ↦ Z2 * (P x * ((corr x : ℝ) : ℂ)).re :=
      funext fun x ↦ by rw [hpt_re x]
    rw [hrew]
    exact hre_p.const_mul Z2
  calc v₀ = ∫ x : SpacetimeN 2, c_uv * (P x).re := by
          dsimp [v₀]; rw [← hP_int_eq, integral_const_mul]
    _ ≤ ∫ x : SpacetimeN 2, Z2 * ((P x).re * corr x) := by
          refine integral_mono (hP_re_int.const_mul c_uv) hcorr_int fun x ↦ ?_
          by_cases hx0 : P x = 0
          · simp [hx0]
          · calc c_uv * (P x).re ≤ (Z2 * corr x) * (P x).re :=
                  mul_le_mul_of_nonneg_right (hm x hx0) (hP_nn x)
              _ = Z2 * ((P x).re * corr x) := by ring

/-- **USAA2b-2 (`rescaled_hv_floor_of_offDiag_hLat_af`):**
    Two-loop continuum trajectory specialization of `hv_floor_of_offDiag_hLat_af_general` for any
    compact connected simple Lie group `(G, L)` (`rescaledCubeField L.carrier`). -/
theorem rescaled_hv_floor_of_offDiag_hLat_af
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf c_AF : ℝ} (hℓ : 0 < ℓ_conf) (hc_AF : 0 < c_AF)
    {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (centred L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀
            B.f B.hf_bdd B.hf_pos) := by
  have ha := twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₀))
  exact hv_floor_of_offDiag_hLat_af_general L.carrier.continuous_wilsonPlaq
    (twoLoopTorusSide M₀ K) hℓ hc_AF (twoLoopSpacing ℓ_conf M₀) β_lat ha.1 ha.2.2.2 hLat_af

/-- **USAA2b-3 (`faithful_hv_floor_of_offDiag_hLat_af`):**
    Faithful-carrier (`F : FaithfulGaugeCarrier G d`, covering reducible `Spin(4k)` Dirac carriers
    `S_+ ⊕ S_-`) specialization of `hv_floor_of_offDiag_hLat_af_general` eliminating `(2A.3)`
    `huv_prop_sc` completely in favor of `(2A.4)` `4 * δ ≤ r` `hLat_af_sc`. -/
theorem faithful_hv_floor_of_offDiag_hLat_af
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf c_AF : ℝ} (hℓ : 0 < ℓ_conf) (hc_AF : 0 < c_AF)
    {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (centred F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          latVar F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (plaqCubeCellField F.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  have ha := twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₀))
  exact hv_floor_of_offDiag_hLat_af_general (continuous_charPlaq G F.rep)
    (twoLoopTorusSide M₀ K) hℓ hc_AF (twoLoopSpacing ℓ_conf M₀) β_lat ha.1 ha.2.2.2 hLat_af

/-! ## Section 3 (`USAA3`): Thick-Annulus Collar Oscillation, `k`-Free Sub-Exponential MGF +
Large-Field Event Reduction of `hann_uv`, Schedule-General `hrot`, and `iterStapledBoltzmann4D`
Coarse Rotational Pushforward -/

/-- Collar oscillation of `ballCondExpect G s β M r z Φ` across all pairs of exterior link
    configurations `(W₁, W₂)` on `cube4 M`. -/
def ballCollarOsc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  sSup (Set.range fun p : (Link4D (cube4 M) → G) × (Link4D (cube4 M) → G) ↦
    |ballCondExpect G s β M r z Φ p.1 - ballCondExpect G s β M r z Φ p.2|)

/-- **USAA3a (`abs_annulusCondCentred_le_collar_osc_and_two` — zero open `Prop` binders):**
    1. `0 ≤ ballCollarOsc G s β M r z Φ`, and for every shift-covariant continuous site field `ψ`
       and exterior configuration `W`, `|ballCondExpect G s β M r z (ψ z) W -
       fieldMean s β (cube4 M) ψ| ≤ ballCollarOsc G s β M r z (ψ z)` and
       `|annulusCondCentred G s β M R ψ z W| ≤ (1 / R) * ∑ j : Fin R, ballCollarOsc ...`
       (so interior self-contractions and local defects decoupled from `∂B(z, R + j)` cancel
       identically);
    2. Whenever `∀ u, |s u| ≤ s 1` and `0 < s 1` (in particular `C.wilsonPlaq` and `F.wilsonPlaq`),
       `|annulusCondCentred G s β M R (plaqCubeCellField s) z W| ≤ 2` for every `R : ℕ` and `W`. -/
theorem abs_annulusCondCentred_le_collar_osc_and_two
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R r : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ x, Continuous (ψ x))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (W : Link4D (cube4 M) → G) :
    0 ≤ ballCollarOsc G s β M r z (ψ z) ∧
    |ballCondExpect G s β M r z (ψ z) W - fieldMean s β (cube4 M) ψ| ≤
      ballCollarOsc G s β M r z (ψ z) ∧
    |annulusCondCentred G s β M R ψ z W| ≤
      (1 / (R : ℝ)) * ∑ j : Fin R, ballCollarOsc G s β M (R + j.1) z (ψ z) ∧
    ((∀ u : G, |s u| ≤ s 1) → 0 < s 1 →
      |annulusCondCentred G s β M R (plaqCubeCellField s) z W| ≤ 2) := by
  have hdiff_le : ∀ (r' : ℕ) (W₁ W₂ : Link4D (cube4 M) → G),
      |ballCondExpect G s β M r' z (ψ z) W₁ - ballCondExpect G s β M r' z (ψ z) W₂| ≤
        ballCollarOsc G s β M r' z (ψ z) := fun r' W₁ W₂ ↦ by
    have hcont_c := (continuous_ballCondExpect G hs β M r' z (hψ_cont z)).2
    have hcont_d : Continuous
        (fun p : (Link4D (cube4 M) → G) × (Link4D (cube4 M) → G) ↦
          |ballCondExpect G s β M r' z (ψ z) p.1 - ballCondExpect G s β M r' z (ψ z) p.2|) :=
      ((hcont_c.comp continuous_fst).sub (hcont_c.comp continuous_snd)).abs
    exact le_csSup (isCompact_range hcont_d).bddAbove (Set.mem_range_self (W₁, W₂))
  have hosc_nn : 0 ≤ ballCollarOsc G s β M r z (ψ z) := by
    have h0 := hdiff_le r W W
    rwa [sub_self, abs_zero] at h0
  have hrad_le : ∀ r' : ℕ,
      |ballCondExpect G s β M r' z (ψ z) W - fieldMean s β (cube4 M) ψ| ≤
        ballCollarOsc G s β M r' z (ψ z) := fun r' ↦ by
    have hmean_z : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ z) :=
      (mean_site (G := G) β hψ_shift z).symm
    have htower : ymExpect4D G s β (cube4 M) (ψ z) =
        ymExpect4D G s β (cube4 M) (ballCondExpect G s β M r' z (ψ z)) := by
      have hm := ymExpect4D_mul_ballCondExpect_eq G hs β (r := r') z
        (G_ext := fun _ ↦ (1 : ℝ)) continuous_const (hψ_cont z) (fun _ _ _ ↦ rfl)
      simpa only [one_mul] using hm
    rw [hmean_z, htower]
    set C_W := ballCondExpect G s β M r' z (ψ z) W
    set E_r := ballCondExpect G s β M r' z (ψ z)
    have hE_cont := (continuous_ballCondExpect G hs β M r' z (hψ_cont z)).2
    have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
    have hrewrite : C_W - ymExpect4D G s β (cube4 M) E_r =
        ymExpect4D G s β (cube4 M) (fun W' ↦ C_W - E_r W') := by
      unfold ymExpect4D wilsonPartition4D
      have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
      have hint1 : Integrable (fun W' ↦ wilsonBoltzmann4D s β W' * C_W) (linkHaar4D G (cube4 M)) :=
        (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun W' ↦ wilsonBoltzmann4D s β W' * E_r W')
          (linkHaar4D G (cube4 M)) :=
        (hB_cont.mul hE_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub_pt : (fun W' ↦ wilsonBoltzmann4D s β W' * (C_W - E_r W')) =
          fun W' ↦ wilsonBoltzmann4D s β W' * C_W - wilsonBoltzmann4D s β W' * E_r W' := by
        funext W'; ring
      rw [hsub_pt, integral_sub hint1 hint2, integral_mul_const]
      change C_W - (∫ W', wilsonBoltzmann4D s β W' * E_r W' ∂linkHaar4D G (cube4 M)) /
          wilsonPartition4D G s β (cube4 M) =
        (wilsonPartition4D G s β (cube4 M) * C_W -
          ∫ W', wilsonBoltzmann4D s β W' * E_r W' ∂linkHaar4D G (cube4 M)) /
          wilsonPartition4D G s β (cube4 M)
      field_simp [hZ_pos.ne']
    rw [hrewrite]
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
    have hf_cont : Continuous
        (fun W' : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β W' * (C_W - E_r W')) :=
      hB_cont.mul ((continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ C_W).sub hE_cont)
    set B_osc := ballCollarOsc G s β M r' z (ψ z)
    calc |∫ W', wilsonBoltzmann4D s β W' * (C_W - E_r W') ∂linkHaar4D G (cube4 M)|
        ≤ ∫ W', ‖wilsonBoltzmann4D s β W' * (C_W - E_r W')‖ ∂linkHaar4D G (cube4 M) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ W', wilsonBoltzmann4D s β W' * B_osc ∂linkHaar4D G (cube4 M) := by
          refine integral_mono
            (hf_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun W' ↦ ?_
          have hw_pos : 0 < wilsonBoltzmann4D s β W' := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left (hdiff_le r' W W') hw_pos.le
      _ = B_osc * wilsonPartition4D G s β (cube4 M) := by
          rw [integral_mul_const, mul_comm]; rfl
  have hann_osc : |annulusCondCentred G s β M R ψ z W| ≤
      (1 / (R : ℝ)) * ∑ j : Fin R, ballCollarOsc G s β M (R + j.1) z (ψ z) := by
    unfold annulusCondCentred
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (R : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hrad_le (R + j.1))
  refine ⟨hosc_nn, hrad_le r, hann_osc, fun habs hs1 ↦ ?_⟩
  rcases eq_or_ne R 0 with rfl | hR_ne
  · unfold annulusCondCentred
    simp
  · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR_ne)
    have hplaq_le1 : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        |plaqCubeCellField s x U| ≤ 1 :=
      fun x U ↦ abs_plaqCubeCellField_le s habs hs1 x U
    have hmean_le1 : |fieldMean s β (cube4 M) (plaqCubeCellField s)| ≤ 1 := by
      unfold fieldMean ymExpect4D
      have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
      rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
      have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
      have hf_cont := hB_cont.mul (continuous_plaqCubeCellField hs (0 : Site4D (cube4 M)))
      calc |∫ U, wilsonBoltzmann4D s β U * plaqCubeCellField s 0 U ∂linkHaar4D G (cube4 M)|
          ≤ ∫ U, ‖wilsonBoltzmann4D s β U * plaqCubeCellField s 0 U‖ ∂linkHaar4D G (cube4 M) :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ U, wilsonBoltzmann4D s β U * 1 ∂linkHaar4D G (cube4 M) := by
            refine integral_mono
              (hf_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun U ↦ ?_
            have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
            exact mul_le_mul_of_nonneg_left (hplaq_le1 0 U) hw_pos.le
        _ = wilsonPartition4D G s β (cube4 M) := by simp [wilsonPartition4D]
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
    have hterm_le2 : ∀ j : Fin R,
        |ballCondExpect G s β M (R + j.1) z (plaqCubeCellField s z) W -
          fieldMean s β (cube4 M) (plaqCubeCellField s)| ≤ 2 := fun j ↦ by
      have hb := abs_ballCondExpect_le G hs β M (R + j.1) z (continuous_plaqCubeCellField hs z)
        (hplaq_le1 z) W
      exact (abs_sub _ _).trans (by linarith)
    calc (1 / (R : ℝ)) * |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) z
            (plaqCubeCellField s z) W - fieldMean s β (cube4 M) (plaqCubeCellField s))|
        ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le2 j)
      _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hR_pos.ne']

/-- **USAA3b-1 (`hann_uv_of_subexp_mgf_and_largeField_event`):**
    Reduces the universally quantified `∀ k ≥ 2` thick-annulus moment hypothesis `hann_uv` of
    `UVCompositeOperatorLocalization4D` to **one `k`-independent sub-exponential MGF bound** on a
    measurable small-field event `G_good m R` plus **one `k`-independent large-field tail
    probability bound** on `(G_good m R)ᶜ`. -/
theorem hann_uv_of_subexp_mgf_and_largeField_event
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R C_ann₀ M_mgf C_lf κ δ_uv : ℝ}
    (hcR : 0 < c_R) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (a_lat β_lat : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (N_lat m)) → G))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G s (β_lat m) (N_lat m) R (plaqCubeCellField s) 0 U|))) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤ C_lf * Real.exp (-(κ * (R : ℝ)))) :
    let C_ann := M_mgf * C_ann₀
    1 ≤ C_ann ∧
    ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
            (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R
              (plaqCubeCellField s) 0 U| ^ k) ≤
          (c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(κ * (R : ℝ))) := by
  intro C_ann
  have hC_ann_ge1 : 1 ≤ C_ann := one_le_mul_of_one_le_of_one_le hM_mgf hC₀
  refine ⟨hC_ann_ge1, fun k hk2 ↦ ⟨(2 : ℝ) ^ k * C_lf, ?_⟩⟩
  filter_upwards [hmgf, hlf] with m hm_mgf hm_lf R hR1 hRa
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
  set X : (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    annulusCondCentred G s (β_lat m) (N_lat m) R (plaqCubeCellField s) 0
  have hX_cont : Continuous X :=
    continuous_annulusCondCentred G hs (β_lat m) (M := N_lat m) (R := R)
      (ψ := plaqCubeCellField s) (fun z ↦ continuous_plaqCubeCellField hs z) 0
  have hX_le2 : ∀ U, |X U| ≤ 2 := fun U ↦
    (abs_annulusCondCentred_le_collar_osc_and_two G hs (β_lat m) (N_lat m) R 0 0
      (plaqCubeCellField s) (fun z ↦ continuous_plaqCubeCellField hs z)
      (fun x v W ↦ plaqCubeCellField_shift s x v W) U).2.2.2 habs hs1
  set E := G_good m R
  have hE : MeasurableSet E := hG_meas m R
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 (N_lat m)) hs (β_lat m)
  have hZ_pos := wilsonPartition4D_pos G hs (β_lat m) (cube4 (N_lat m))
  set μ := linkHaar4D G (cube4 (N_lat m))
  set f_mom : (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun U ↦ wilsonBoltzmann4D s (β_lat m) U * |X U| ^ k
  have hf_mom_int : Integrable f_mom μ :=
    (hB_cont.mul (hX_cont.abs.pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set lam : ℝ := (c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr (mul_pos hcR (by linarith))) (pow_pos hR_pos 4)
  set f_exp : (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun U ↦ wilsonBoltzmann4D s (β_lat m) U * Real.exp (lam * |X U|)
  have hf_exp_int : Integrable f_exp μ :=
    (hB_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul hX_cont.abs))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_one_int : Integrable (fun U ↦ wilsonBoltzmann4D s (β_lat m) U * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦ |X U| ^ k) =
      (∫ U, Set.indicator E f_mom U ∂μ) / wilsonPartition4D G s (β_lat m) (cube4 (N_lat m)) +
      (∫ U, Set.indicator Eᶜ f_mom U ∂μ) / wilsonPartition4D G s (β_lat m) (cube4 (N_lat m)) := by
    unfold ymExpect4D
    rw [← add_div]
    congr 1
    change (∫ U, f_mom U ∂μ) = (∫ U, Set.indicator E f_mom U ∂μ) +
      (∫ U, Set.indicator Eᶜ f_mom U ∂μ)
    have hsum_pt : f_mom = fun U ↦ Set.indicator E f_mom U + Set.indicator Eᶜ f_mom U := by
      funext U
      exact (congrFun (Set.indicator_self_add_compl E f_mom) U).symm
    conv_lhs => rw [hsum_pt]
    exact integral_add (hf_mom_int.indicator hE) (hf_mom_int.indicator hE.compl)
  rw [hsplit]
  set S_k : ℝ := (c_R * C_ann₀) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k)
  have hSk_pos : 0 < S_k := by
    dsimp only [S_k]
    have hf_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hgood_le : (∫ U, Set.indicator E f_mom U ∂μ) /
      wilsonPartition4D G s (β_lat m) (cube4 (N_lat m)) ≤
      (c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
    have hind_eq : (fun U ↦ S_k * Set.indicator E f_exp U) =
        fun U ↦ S_k * (wilsonBoltzmann4D s (β_lat m) U *
          Set.indicator E (fun W ↦ Real.exp (lam * |X W|)) U) := by
      funext U
      by_cases hU : U ∈ E <;> simp [f_exp, hU]
    have hpt_good : ∀ U, Set.indicator E f_mom U ≤ S_k * Set.indicator E f_exp U := fun U ↦ by
      by_cases hU : U ∈ E
      · simp only [Set.indicator_of_mem hU, f_mom, f_exp]
        have hw_pos : 0 < wilsonBoltzmann4D s (β_lat m) U := Real.exp_pos _
        have hexp_ge := Real.pow_div_factorial_le_exp (lam * |X U|)
          (mul_nonneg hlam_pos.le (abs_nonneg _)) k
        have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hpow_le : (lam * |X U|) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (lam * |X U|) := by
          have hm := (div_le_iff₀ hfac_pos).mp hexp_ge
          linarith
        have hlam_inv : S_k * lam ^ k = (Nat.factorial k : ℝ) := by
          dsimp only [S_k, lam]
          have hcR_ne : c_R ≠ 0 := hcR.ne'
          have hC₀_ne : C_ann₀ ≠ 0 := by linarith
          have hR_ne : (R : ℝ) ≠ 0 := hR_pos.ne'
          have hR_can : ((R : ℝ)⁻¹) ^ (4 * k) * ((R : ℝ) ^ 4) ^ k = 1 := by
            rw [← pow_mul, inv_pow]
            exact inv_mul_cancel₀ (pow_ne_zero (4 * k) hR_ne)
          have hcC_can : (c_R * C_ann₀) ^ k * ((c_R * C_ann₀)⁻¹) ^ k = 1 := by
            rw [inv_pow]
            exact mul_inv_cancel₀ (pow_ne_zero k (mul_ne_zero hcR_ne hC₀_ne))
          calc (c_R * C_ann₀) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) *
                (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ^ k)
              = (Nat.factorial k : ℝ) *
                  ((c_R * C_ann₀) ^ k * ((c_R * C_ann₀)⁻¹) ^ k) *
                  (((R : ℝ)⁻¹) ^ (4 * k) * ((R : ℝ) ^ 4) ^ k) := by
                rw [mul_pow]; ring
            _ = (Nat.factorial k : ℝ) := by rw [hcC_can, hR_can]; ring
        have hxk_le : |X U| ^ k ≤ S_k * Real.exp (lam * |X U|) := by
          have hm := mul_le_mul_of_nonneg_left hpow_le hSk_pos.le
          have hlhs : S_k * (lam * |X U|) ^ k = (Nat.factorial k : ℝ) * |X U| ^ k := by
            rw [mul_pow, ← mul_assoc, hlam_inv]
          rw [hlhs] at hm
          have hrhs : S_k * ((Nat.factorial k : ℝ) * Real.exp (lam * |X U|)) =
              (Nat.factorial k : ℝ) * (S_k * Real.exp (lam * |X U|)) := by ring
          rw [hrhs] at hm
          exact le_of_mul_le_mul_left hm hfac_pos
        calc wilsonBoltzmann4D s (β_lat m) U * |X U| ^ k
            ≤ wilsonBoltzmann4D s (β_lat m) U * (S_k * Real.exp (lam * |X U|)) :=
              mul_le_mul_of_nonneg_left hxk_le hw_pos.le
          _ = S_k * (wilsonBoltzmann4D s (β_lat m) U * Real.exp (lam * |X U|)) := by ring
      · simp [hU]
    have hint_mono := integral_mono (hf_mom_int.indicator hE)
      ((hf_exp_int.indicator hE).const_mul S_k) hpt_good
    rw [hind_eq, integral_const_mul] at hint_mono
    have hdiv_le := div_le_div_of_nonneg_right hint_mono hZ_pos.le
    have hrew_mgf : (S_k * ∫ U, wilsonBoltzmann4D s (β_lat m) U *
          Set.indicator E (fun W ↦ Real.exp (lam * |X W|)) U ∂μ) /
        wilsonPartition4D G s (β_lat m) (cube4 (N_lat m)) =
        S_k * ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (Set.indicator E (fun W ↦ Real.exp (lam * |X W|))) := by
      unfold ymExpect4D; ring
    rw [hrew_mgf] at hdiv_le
    have hM_le_pow : M_mgf ≤ M_mgf ^ k := by
      have hk1 : 1 ≤ k := by omega
      simpa only [pow_one] using pow_le_pow_right₀ hM_mgf hk1
    calc (∫ U, Set.indicator E f_mom U ∂μ) /
            wilsonPartition4D G s (β_lat m) (cube4 (N_lat m))
        ≤ S_k * M_mgf := hdiv_le.trans (mul_le_mul_of_nonneg_left (hm_mgf R hR1 hRa) hSk_pos.le)
      _ ≤ S_k * M_mgf ^ k := mul_le_mul_of_nonneg_left hM_le_pow hSk_pos.le
      _ = (c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
          dsimp only [S_k, C_ann]; ring
  have hbad_le : (∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
      wilsonPartition4D G s (β_lat m) (cube4 (N_lat m)) ≤
      ((2 : ℝ) ^ k * C_lf) * Real.exp (-(κ * (R : ℝ))) := by
    have hind_eq : (fun U ↦ (2 : ℝ) ^ k * Set.indicator Eᶜ
          (fun W ↦ wilsonBoltzmann4D s (β_lat m) W * (1 : ℝ)) U) =
        fun U ↦ (2 : ℝ) ^ k * (wilsonBoltzmann4D s (β_lat m) U *
          Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) := by
      funext U
      by_cases hU : U ∈ Eᶜ <;> simp [hU]
    have hpt_bad : ∀ U, Set.indicator Eᶜ f_mom U ≤
        (2 : ℝ) ^ k * Set.indicator Eᶜ
          (fun W ↦ wilsonBoltzmann4D s (β_lat m) W * (1 : ℝ)) U := fun U ↦ by
      by_cases hU : U ∈ Eᶜ
      · simp only [Set.indicator_of_mem hU, f_mom, mul_one]
        have hw_pos : 0 < wilsonBoltzmann4D s (β_lat m) U := Real.exp_pos _
        have hxk_le : |X U| ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) (hX_le2 U) k
        calc wilsonBoltzmann4D s (β_lat m) U * |X U| ^ k
            ≤ wilsonBoltzmann4D s (β_lat m) U * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hxk_le hw_pos.le
          _ = (2 : ℝ) ^ k * wilsonBoltzmann4D s (β_lat m) U := mul_comm _ _
      · simp [hU]
    have hint_mono := integral_mono (hf_mom_int.indicator hE.compl)
      ((hf_one_int.indicator hE.compl).const_mul ((2 : ℝ) ^ k)) hpt_bad
    rw [hind_eq, integral_const_mul] at hint_mono
    have hdiv_le := div_le_div_of_nonneg_right hint_mono hZ_pos.le
    have hrew_lf : ((2 : ℝ) ^ k * ∫ U, wilsonBoltzmann4D s (β_lat m) U *
          Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U ∂μ) /
        wilsonPartition4D G s (β_lat m) (cube4 (N_lat m)) =
        (2 : ℝ) ^ k * ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) := by
      unfold ymExpect4D; ring
    rw [hrew_lf] at hdiv_le
    calc (∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
            wilsonPartition4D G s (β_lat m) (cube4 (N_lat m))
        ≤ (2 : ℝ) ^ k * (C_lf * Real.exp (-(κ * (R : ℝ)))) :=
          hdiv_le.trans (mul_le_mul_of_nonneg_left (hm_lf R hR1 hRa) (by positivity))
      _ = ((2 : ℝ) ^ k * C_lf) * Real.exp (-(κ * (R : ℝ))) := by ring
  exact add_le_add hgood_le hbad_le

/-- **USAA3b-2 (`faithful_hoffB_of_subexp_annulus_and_largeField`):**
    Composes `hann_uv_of_subexp_mgf_and_largeField_event` directly with
    `UVCompositeOperatorLocalization4D.faithful_rescaled_hoffB_linear_factorial_of_simple` on
    `F : FaithfulGaugeCarrier G d` to produce both linear-`k!` and `(k!)^2` `hoffB` across all
    `k : ℕ` and all `0 < δ < ∞`. -/
theorem faithful_hoffB_of_subexp_annulus_and_largeField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann₀ M_mgf C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hs1 : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G F.rep u| ≤ charPlaq G F.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep u
  have hann := hann_uv_of_subexp_mgf_and_largeField_event G (continuous_charPlaq G F.rep)
    habs hs1 (twoLoopTorusSide M₀ K) F.hc_R_pos hC₀ hM_mgf
    (twoLoopSpacing ℓ_conf M₀) β_lat G_good hG_meas hmgf hlf
  have hlin := faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hann.1 huv_pos huv_le1
    hK_top β_lat hann.2
  refine ⟨hlin.1, hlin.2, fun k {δ} hδ ↦ ?_⟩
  filter_upwards [hlin.2 k hδ] with m hm y hy_sh hy_bl
  have h1 := hm y hy_sh hy_bl
  have hfac_sq : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast Nat.le_mul_self k.factorial
  have hC_nn : 0 ≤ (2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
    pow_nonneg (by linarith [hlin.1]) k
  have hsh_nn : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
    linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_sq hC_nn) hsh_nn)

/-- **USAA3c-1 (`faithful_rescaled_hrot_of_schedule`):**
    Schedule-general upgrade of `faithful_rescaled_hrot_of_simple`
    for **any** `F : FaithfulGaugeCarrier G d` and **any** coupling sequence `β_sc : ℕ → ℝ`
    (in particular `faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁` or Hasenfratz-shifted schedules),
    requiring no auxiliary quotient group `L`. -/
theorem faithful_rescaled_hrot_of_schedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  intro k F_s
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
        (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0 F_s).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      obtain ⟨C₁, p₁, h₁⟩ := hsym_ge2 hk2 (offDiagO4N (k₂ + 2) R₃₅ F_s)
      obtain ⟨C₂, p₂, h₂⟩ := hsym_ge2 hk2 F_s
      set C_m := max C₁ 0 + max C₂ 0
      set p_m := max p₁ p₂
      have ha_props := twoLoopSpacing_properties hℓ hM₀
      have hbnd : ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (schwartzO4N (k₂ + 2) R₃₅ F_s.1) -
            latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1‖ ≤
            C_m * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_m := by
        filter_upwards [h₁, h₂] with m hm₁ hm₂
        have htri := (o4HaarIsoSchwinger_invariant_and_defect_le F.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2
        have hbase_ge1 : (1 : ℝ) ≤ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| := by
          linarith [abs_nonneg (Real.log (twoLoopSpacing ℓ_conf M₀ m))]
        have hp₁ : (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ ≤
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m :=
          pow_le_pow_right₀ hbase_ge1 (le_max_left p₁ p₂)
        have hp₂ : (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ ≤
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m :=
          pow_le_pow_right₀ hbase_ge1 (le_max_right p₁ p₂)
        have hu₁ : C₁ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ ≤
            max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by
          have hnn : 0 ≤ (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ := by positivity
          calc C₁ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁
              ≤ max C₁ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hnn
            _ ≤ max C₁ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp₁ (sq_nonneg _)) (le_max_right C₁ 0)
            _ = max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by ring
        have hu₂ : C₂ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ ≤
            max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by
          have hnn : 0 ≤ (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ := by positivity
          calc C₂ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂
              ≤ max C₂ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hnn
            _ ≤ max C₂ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp₂ (sq_nonneg _)) (le_max_right C₂ 0)
            _ = max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by ring
        exact (htri.trans (add_le_add (hm₁.trans hu₁) (hm₂.trans hu₂))).trans_eq
          (by dsimp only [C_m]; ring)
      have hrate := (dim6_canonicalScale_and_log_suppression F.c_R ha_props.1 ha_props.2.2.2
        C_m p_m).2
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hrate)

/-- `r`-step coarse `k`-point site correlator on `(ℝ^4)^k` weighted by `iterStapledBoltzmann4D`. -/
def iterCoarseSiteCorr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (a : ℝ) (φ : Site4D (scaleBox4D r Nc) → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (k : ℕ) (x : SpacetimeN k) : ℝ :=
  iterCoarseExpect G s aSeq β₀ Nc r
    (iterCondExpect G s aSeq β₀ Nc r
      (fun U ↦ ∏ i : Fin k, φ (idxSite (scaleBox4D r Nc) (cellIdx a k x i)) U))

/-- **USAA3c-2 (`latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse` — zero `Prop` binders):**
    Exact `r`-step `iterStapledBoltzmann4D` pushforward of `siteCorr`, `latticeSchwinger`,
    `o4HaarIsoSchwinger`, and the smeared Symanzik rotational defect
    `latticeSchwinger - o4HaarIsoSchwinger` on `scaleBox4D r Nc`. -/
theorem latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (a : ℝ)
    (φ : Site4D (scaleBox4D r Nc) → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (k : ℕ) (F_s : SchwartzMap (SpacetimeN k) ℂ) :
    (∀ x : SpacetimeN k,
      siteCorr s β₀ (scaleBox4D r Nc) a φ k x =
        iterCoarseSiteCorr G s aSeq β₀ Nc r a φ k x) ∧
    latticeSchwinger s β₀ (scaleBox4D r Nc) a φ k F_s =
      (∫ x : SpacetimeN k, F_s x * ((iterCoarseSiteCorr G s aSeq β₀ Nc r a φ k x : ℝ) : ℂ)) ∧
    o4HaarIsoSchwinger s β₀ (scaleBox4D r Nc) a φ k F_s =
      (∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
        (∫ x : SpacetimeN k,
          (schwartzO4N k Q⁻¹ F_s) x *
            ((iterCoarseSiteCorr G s aSeq β₀ Nc r a φ k x : ℝ) : ℂ))
        ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))) := by
  have hpt : ∀ x : SpacetimeN k,
      siteCorr s β₀ (scaleBox4D r Nc) a φ k x =
        iterCoarseSiteCorr G s aSeq β₀ Nc r a φ k x := fun x ↦ by
    unfold siteCorr siteCorrSites iterCoarseSiteCorr
    have hp_cont : Continuous
        (fun U : Link4D (scaleBox4D r Nc) → G ↦
          ∏ i : Fin k, φ (idxSite (scaleBox4D r Nc) (cellIdx a k x i)) U) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont _
    rw [ymExpect4D_eq_iterStapled_expect G hs aSeq β₀ Nc r hp_cont,
      iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    rfl
  have hschw : ∀ G_f : SchwartzMap (SpacetimeN k) ℂ,
      latticeSchwinger s β₀ (scaleBox4D r Nc) a φ k G_f =
        ∫ x : SpacetimeN k,
          G_f x * ((iterCoarseSiteCorr G s aSeq β₀ Nc r a φ k x : ℝ) : ℂ) := fun G_f ↦ by
    rw [latticeSchwinger_apply_siteCorr]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hpt x])
  refine ⟨hpt, hschw F_s, ?_⟩
  unfold o4HaarIsoSchwinger
  exact integral_congr_ae (Eventually.of_forall fun Q ↦ hschw (schwartzO4N k Q⁻¹ F_s))

/-! ## Section 4 (`USAA4`): Reduced Three-Input Layer-2A Faithful Cover Bundle and Two-Sided
Off-Diagonal / `cAFCube` Foils -/

/-- **USAA4a (`faithful_layer2A_bundle_of_three_uv_inputs`):**
    Turnkey Layer-2A bundle on `(L_sc : IsCompactConnectedSimpleLieGroup G_sc)` and
    `(F_sc : FaithfulGaugeCarrier G_sc d_sc)` along `β_sc : ℕ → ℝ` (in particular
    `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁`), taking **only three** UV inputs —
    `hann_uv` (`0 < δ_uv ≤ 1`), `hsym_ge2` (`2 ≤ k`), and `4 * δ ≤ r` `hLat_af` at
    `c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)` — and delivering `hoffB_F` (both
    linear-`k!` and `(k!)^2`), `hrot_F`, `s₀`, `deepUVAfAlignedBump4D`, `c_uv > 0`, and `hv_floor_F`
    (`v₀ > 0`) with **zero** separate `huv_prop` binder. -/
theorem faithful_layer2A_bundle_of_three_uv_inputs
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let C₀_F := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    0 < c_AF_sc ∧
    1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (plaqCubeCellField F_sc.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  have hdim_pos : 0 < simpleLieDim L_sc := by
    have h3 : 3 ≤ simpleLieDim L_sc := three_le_finrank_lieTangent L_sc
    omega
  have hc_AF_sc : 0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) :=
    (cAFCube_and_twoPointRadialAF_laws F_sc L_sc hdim_pos one_pos).2.1
  have hlin := faithful_rescaled_hoffB_linear_factorial_of_simple F_sc hℓ hC_ann huv_pos huv_le1
    hK_top β_sc hann_uv
  have hoffB_sq : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k *
            (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    intro k δ hδ
    filter_upwards [hlin.2 k hδ] with m hm y hy_sh hy_bl
    have h1 := hm y hy_sh hy_bl
    have hfac_sq : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.le_mul_self k.factorial
    have hC_nn : 0 ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
      pow_nonneg (by linarith [hlin.1]) k
    have hsh_nn : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_sq hC_nn) hsh_nn)
  exact ⟨hc_AF_sc, hlin.1, hoffB_sq,
    faithful_rescaled_hrot_of_schedule F_sc hℓ β_sc K hsym_ge2,
    faithful_hv_floor_of_offDiag_hLat_af F_sc hℓ hc_AF_sc K β_sc hLat_af⟩

/-- **USAA4b (`offDiag_delta_lt_r_coincidence_and_cAFCube_foils` — zero open `Prop` binders):**
    Two-sided foils certifying why every structural choice in `USAA1`–`USAA2` is sharp:
    1. **Diagonal coincidence under `δ < r` (`δ = (3 / 4) * r`):** For every `0 < r`,
       `δ_bad := (3 / 4) * r` satisfies `0 < δ_bad < r` yet violates `4 * δ_bad ≤ r`, and the
       coincident pair `x_diag := fun _ ↦ ![r / 2, 0, 0, 0]` satisfies BOTH
       `euclidNormSq4 (x_diag 0) ≤ δ_bad ^ 2` AND
       `euclidNormSq4 (x_diag 1 - ![r, 0, 0, 0]) ≤ δ_bad ^ 2` while `x_diag 0 = x_diag 1`
       (`euclidNorm4 (x_diag 0 - x_diag 1) = 0`, `twoPointRadialAF c_AF 0 = 0`, whereas diagonal
       `siteCorr ... (aff Z (fieldMean ...) φ) 2 x_diag = Z ^ 2 * fieldVar ... > 0` for any
       faithful carrier `F` at `β = 0` — blowing up as `Z_m ^ 2 ~ a_m^{-8} → +∞`);
    2. **`shortDistanceRefBump4D` vs `afAlignedRefBump4D`:** At `r = (3 / 20) * r_uv` (`0 < r_uv`),
       `δ_old = r_uv / 20` fails `4 * δ_old ≤ r`, whereas `δ_new = (3 / 100) * r_uv` satisfies
       `4 * δ_new ≤ r`;
    3. **Non-unit `SU(2)` vs `SO(3)` `cAFCube` contrast:** `cAFCube 2 4 3 ≠ cAFCube 3 1 3` and
       `cAFCube 2 4 3 ≠ c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup`. -/
theorem offDiag_delta_lt_r_coincidence_and_cAFCube_foils
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β Z a c_AF : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    {r r_uv : ℝ} (hr : 0 < r) (hr_uv : 0 < r_uv) :
    let δ_bad := (3 / 4 : ℝ) * r
    let x_diag : SpacetimeN 2 := fun _ ↦ ![r / 2, 0, 0, 0]
    0 < δ_bad ∧
    δ_bad < r ∧
    ¬ (4 * δ_bad ≤ r) ∧
    euclidNormSq4 (x_diag 0) ≤ δ_bad ^ 2 ∧
    euclidNormSq4 (x_diag 1 - ![r, 0, 0, 0]) ≤ δ_bad ^ 2 ∧
    euclidNorm4 (x_diag 0 - x_diag 1) = 0 ∧
    twoPointRadialAF c_AF (euclidNorm4 (x_diag 0 - x_diag 1)) = 0 ∧
    siteCorr s β N a (aff Z (fieldMean s β N φ) φ) 2 x_diag = Z ^ 2 * fieldVar s β N φ ∧
    ¬ (4 * (r_uv / 20) ≤ (3 / 20 : ℝ) * r_uv) ∧
    4 * ((3 / 100 : ℝ) * r_uv) ≤ (3 / 20 : ℝ) * r_uv ∧
    cAFCube 2 4 3 ≠ cAFCube 3 1 3 ∧
    cAFCube 2 4 3 ≠ c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup := by
  intro δ_bad x_diag
  have hx0_sq : euclidNormSq4 (x_diag 0) ≤ δ_bad ^ 2 := by
    rw [euclidNormSq4_eq]
    dsimp only [x_diag, δ_bad]
    have h0 : (![r / 2, 0, 0, 0] : Spacetime4) 0 = r / 2 := rfl
    have h1 : (![r / 2, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
    have h2 : (![r / 2, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
    have h3 : (![r / 2, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
    rw [h0, h1, h2, h3]
    nlinarith [sq_pos_of_pos hr]
  have hx1_sq : euclidNormSq4 (x_diag 1 - ![r, 0, 0, 0]) ≤ δ_bad ^ 2 := by
    rw [euclidNormSq4_eq]
    dsimp only [x_diag, Pi.sub_apply, δ_bad]
    have h0 : (![r / 2, 0, 0, 0] : Spacetime4) 0 = r / 2 := rfl
    have h1 : (![r / 2, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
    have h2 : (![r / 2, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
    have h3 : (![r / 2, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
    have k0 : (![r, 0, 0, 0] : Spacetime4) 0 = r := rfl
    have k1 : (![r, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
    have k2 : (![r, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
    have k3 : (![r, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
    rw [h0, h1, h2, h3, k0, k1, k2, k3]
    nlinarith [sq_pos_of_pos hr]
  have hnorm0 : euclidNorm4 (x_diag 0 - x_diag 1) = 0 := by
    have hsub0 : x_diag 0 - x_diag 1 = 0 := sub_self _
    rw [hsub0]
    unfold euclidNorm4
    rw [euclidNormSq4_eq]
    simp
  have hrad0 : twoPointRadialAF c_AF (euclidNorm4 (x_diag 0 - x_diag 1)) = 0 := by
    rw [hnorm0]
    unfold twoPointRadialAF
    simp
  have hdiag_var : siteCorr s β N a (aff Z (fieldMean s β N φ) φ) 2 x_diag =
      Z ^ 2 * fieldVar s β N φ := by
    unfold siteCorr siteCorrSites
    have hsame : idxSite N (cellIdx a 2 x_diag 1) = idxSite N (cellIdx a 2 x_diag 0) := rfl
    set σ₀ := idxSite N (cellIdx a 2 x_diag 0)
    have hpt : (fun U : Link4D N → G ↦
          ∏ i : Fin 2, aff Z (fieldMean s β N φ) φ (idxSite N (cellIdx a 2 x_diag i)) U) =
        fun U ↦ Z ^ 2 * (φ σ₀ U - fieldMean s β N φ) ^ 2 := by
      funext U
      rw [Fin.prod_univ_two, hsame]
      dsimp only [aff, σ₀]
      ring
    rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N,
      var_site (G := G) β hcov σ₀]
  have hc_laws := cAFCube_and_twoPointRadialAF_laws
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup one_pos one_pos
  have hc_ne_so3 : cAFCube 2 4 3 ≠ cAFCube 3 1 3 := by
    rw [hc_laws.2.2.2.1, hc_laws.2.2.2.2.1]; norm_num
  exact ⟨by dsimp [δ_bad]; positivity, by dsimp [δ_bad]; linarith,
    by dsimp [δ_bad]; linarith, hx0_sq, hx1_sq, hnorm0, hrad0, hdiag_var,
    by linarith, by linarith, hc_ne_so3, hc_laws.2.2.2.2.2.2.1.ne⟩

end

end Aperanton.UVShortDistanceAFAndAnnulus4D
