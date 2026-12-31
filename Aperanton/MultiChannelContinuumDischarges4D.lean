/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D
import Aperanton.RadialTwoPointAndStressWard4D
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.MultiChannelOffDiagExtraction4D
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.ShortDistanceVarianceFloor4D
import Aperanton.TwoLoopRescaledSchedule4D

/-!
# Multi-Channel Continuum Discharges, Forward-Tube Identity Bridges, and Two-Loop Jaffe–Witten
# Reconstruction in Four Dimensions (`Aperanton.MultiChannelContinuumDischarges4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
§1.3 (`MCR6`), §1.4 (`RSW3`–`RSW6`), and §4.2.

## Overview

1. **Centered Renormalization Towers, `SO(4, ℂ)` Tensor Continuation, and Unpacked `JW-1..JW-4` /
   `CP-10` Constructors (`MCD1`):**
   Builds `canonicalCenteredRenormTower4D` via recursive sublist centering, transfers `SO⁺(1, 3)`
   forward-tube tensor covariance to `boundedImBoundaryWightman` (`boundedIm_tensor_lorentz_of_tube`
   and `pseudoscalar_stress_curvQuad_lorentz_of_wick_so4`), and constructs `(jw1, cp10)`, `jw2`,
   `jw3`, and `jw4` without intermediate wrapper structures.

2. **Simultaneous Cantor Diagonalization, Finite-Torus Reflection Positivity, and `[1/2, 1]`
   Schwartz-Ball Loop Rescaling (`MCD2`):**
   Extracts a simultaneous multi-channel Cantor subsequence `ν' = ν ∘ μ` along the Caswell–Jones
   `51 / 121` two-loop schedule while preserving the scalar limit `S` and `transmutedLambdaYM`,
   proves `MCOffDiagOSHyp` from finite-torus Osterwalder–Seiler site reflection positivity, and
   rescales `Z_loopPoly` post-extraction via `schwartz_ball_rescaling_pin`.

3. **Forward-Tube Identity Principle and Unconditional Algebraic, Parity, Anomaly, `T_{00} ≠ 0`,
   and Radial Asymptotic-Freedom Discharges (`MCD3`):**
   Establishes `eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero`,
   `ext_of_mixedState_inner_eq`, and `ext_of_mcGNSState_inner_eq`, discharging `hCurvQuad_*`,
   `hW_symm`, `hc_trace_anom_ne_zero`, `hQuantum_trace_anomaly`, `hExcited_scalar0pp`,
   `hStress00_nonzero`, `hParity_orthog`, `mcOffDiag_hasMassGap_of_mesh_limit`, and short-distance
   radial asymptotic freedom (`c_AF = c_AF_ym G L > 0`).

4. **Unpacked and Two-Loop Synthesis Bridges (`MCD4`):**
   Exports `nonempty_clayComplete_and_faithful_of_unpacked_euclidean` and
   `nonempty_clayComplete_and_faithful_of_glaser_and_uv_inputs` inhabiting both
   `ClayCompleteYangMills4D G L` and `ClayCompleteFaithfulYangMills4D G F_faith`.

## Attribution (`W = 0`) vs III-Original Formalization

Classical Osterwalder–Schrader reconstruction (1973/1975), Jost edge-of-the-wedge continuation
(1957), Caswell–Jones two-loop scaling (1974), Collins–Duncan–Joglekar trace anomaly (1977), and
Wilson operator product expansions carry `W = 0`. All 4D Lean 4 constructions and lattice-to-
continuum discharges here are proved constructively from Mathlib foundations alone.

## What this file does not prove

* No theorem of this file is free of hypotheses on the continuum limit. The two theorems of
  Section 4 conclude `Nonempty (ClayCompleteYangMills4D G L)` and the faithful form FROM
  hypotheses, and those hypotheses are open statements of the development. By name:
  the existence of the limits (`hLattice_origin` or `hconv_G`, `hLat_mix`);
  the off-diagonal bounds (the field `l1` of `hlaws`, `hM_shell`, the shell field of `hmc_os`);
  the gap (`hgap`, `hgap_mc`);
  the holomorphy and the polynomial bound of the tube functions and their bridges to the
  Schwinger functions (`hTube_mixed_holo_on`, `hTube_mixed_poly`, `hTube_scalar_eq`,
  `hTube_mixed_schwinger_bridge`);
  the positivity of the Wightman form (`hpos_W`);
  the invariance under rotations and Lorentz transformations (`ho4`, `hSO3_sp`, `hL_form`,
  `hPseudo_so4`, `hStress_so4`, `hCurv_so4`);
  a model of the two-point function at short distance (`hAF_lim` or `hLat_af`);
  the Ward identity, the plateau, and the two bounds of the operator product expansion (`hW_div`,
  `hWeak_plateau`, `hWilsonC_power_log_bound`, `hOPE_remainder`);
  the Euclidean axioms, the reality and the vanishing one-point function of the limit family
  (`hEuclid`, `hreal`, `hSchw1_zero`);
  the non-vanishing of its fourth cumulant (`hUrs`);
  the locality of the mixed boundary distributions (`hLocality_mixed`);
  the laws of the Lorentz action `L_alg` and of the isometry `J_os`, which are themselves handed
  to the theorems as data (`hL_one`, `hL_mul`, `hL_vac`, `hL_shift`, `hL_scalar`, `hJ_vac`,
  `hJ_time`);
  the excitations of the channels that are not scalar and of the composite fields, their norm
  bounds, and the independence of the dimensions (`hExcited_curvQuad_weyl`,
  `hExcited_pseudoscalar0mp`, `hExcited_stress01`, `hPoly_excited`, `hLoopPoly_norm_upper`,
  `hLoopPoly_norm_lower`, `hDim_filtration_unbounded`).
  The family `S`, the mixed family `S_mix` and the tube functions `tubeFn_mixed` are data of
  the theorems too: no statement of this file constructs them from the lattice.
* "Discharges" in Section 3 means that one slot of a clause is derived from the others.
  `mcOffDiagOSHyp_of_lattice_cellRefl0` proves the reflection-positivity field of `MCOffDiagOSHyp`
  from the lattice and takes the other fields as hypotheses (`hLat_mix`, `hZero`, `hShift`,
  `hShell`). `mcOffDiag_hasMassGap_of_mesh_limit` concludes a gap from a uniform exponential
  clustering of the approximants (`hgapE`), which is itself a hypothesis of the kind of a gap.
* Two hypotheses of statements are not used by their proofs: `hWickPhase_inr_norm` in
  `curvQuad_channelState_symmetries_of_renorm` and `ha_zero` in
  `mcOffDiagOSHyp_of_lattice_cellRefl0`.
* No hypothesis of this file is a cold box, and none is named `hoffB`, `hrot` or `hUrsell4_lb`:
  the file neither uses nor proves them. The continuum statement that the lattice bound
  `hUrsell4_lb` is for, the non-vanishing of the fourth cumulant of the limit family, IS a
  hypothesis of both theorems of Section 4, under the name `hUrs`.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelContinuumDischarges4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.ContinuumRungBridge4D
  (reflLinkConfig0 isNegHalfLink ymExpect4D_site_reflection_positive)
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4 (reflAxis reflAxis_perm)
open Aperanton.ClaySpecFieldAlgebra4D (timeVec)
open Aperanton.ClaySpecLatticeVariance4D (aff cont_aff cov_aff readsCell_aff fieldMean)

noncomputable section

/-!
## Section 1 (`MCD1`): Centered Renormalization Towers, `SO(4, ℂ)` Tensor Continuation, and
Unpacked `JW-1..JW-4` / `CP-10` Constructors
-/

section UnpackedBuilders

/-- Countability of the disjoint four-summand observable index `FullChannelIdx4D`. -/
instance instCountableFullChannelIdx4D : Countable FullChannelIdx4D := by
  have : Finite CurvatureChannelTag4D := Finite.of_fintype CurvatureChannelTag4D
  infer_instance

/-- **Canonical Sublist-Centered Lattice Renormalization Tower (`canonicalCenteredRenormTower4D`):**
    Populates `polyMix`, `c_poly`, `loopPolyMix`, `c_loopPoly`, `auxLoopMix`, `c_auxLoop`, and
    `r_mix := fixedChannelRadius` concretely via `plaqCenteredMix`, `plaqCenteredConst`,
    `loopCenteredMix`, and `loopCenteredConst`. -/
def canonicalCenteredRenormTower4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (β_lat : ℕ → ℝ)
    (Z_0mp : ℕ → ℝ) (hZ_0mp_pos : ∀ m : ℕ, 0 < Z_0mp m)
    (Z_2pp_diag : ℕ → ℝ) (hZ_2pp_diag_pos : ∀ m : ℕ, 0 < Z_2pp_diag m)
    (Z_2pp_off : ℕ → ℝ) (hZ_2pp_off_pos : ∀ m : ℕ, 0 < Z_2pp_off m)
    (Z_trace_mix c_trace_sub : ℕ → ℝ)
    (Z_curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ_curvQuad_pos : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z_curvQuad i j k l m)
    (curvQuadMix : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_curvQuad_trace c_curvQuad_sub : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (Z_poly : DisplacedPlaqMonomial4D → ℕ → ℝ)
    (hZ_poly_pos : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), 0 < Z_poly w m)
    (Z_loopPoly : ClosedLoopPoly4D → ℕ → ℝ)
    (hZ_loopPoly_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_loopPoly p m)
    (Z_auxLoop : ClosedLoopPoly4D → ℕ → ℝ)
    (hZ_auxLoop_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_auxLoop p m) :
    CurvatureRenormTower4D :=
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
  { r_mix := fixedChannelRadius
    Z_0mp := Z_0mp
    hZ_0mp_pos := hZ_0mp_pos
    Z_2pp_diag := Z_2pp_diag
    hZ_2pp_diag_pos := hZ_2pp_diag_pos
    Z_2pp_off := Z_2pp_off
    hZ_2pp_off_pos := hZ_2pp_off_pos
    Z_trace_mix := Z_trace_mix
    c_trace_sub := c_trace_sub
    Z_curvQuad := Z_curvQuad
    hZ_curvQuad_pos := hZ_curvQuad_pos
    curvQuadMix := curvQuadMix
    c_curvQuad_trace := c_curvQuad_trace
    c_curvQuad_sub := c_curvQuad_sub
    Z_poly := Z_poly
    hZ_poly_pos := hZ_poly_pos
    polyMix := fun w m ↦ plaqCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w
    hPolyMix_len := fun w m q hq ↦
      ((displacedPlaq_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w).2 q
          hq).2.2.1
    hPolyMix_rad := fun w m q hq ↦
      ((displacedPlaq_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w).2 q
          hq).2.2.2.1
    c_poly := fun w m ↦ plaqCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w
    Z_loopPoly := Z_loopPoly
    hZ_loopPoly_pos := hZ_loopPoly_pos
    loopPolyMix := fun p m ↦ loopCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p
    hLoopPolyMix_rad := fun p m q hq ↦
      ((closedLoop_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p).2
          q hq).2.2.2.1
    c_loopPoly := fun p m ↦ loopCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p
    Z_auxLoop := Z_auxLoop
    hZ_auxLoop_pos := hZ_auxLoop_pos
    auxLoopMix := fun p m ↦ loopCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p
    hAuxLoopMix_rad := fun p m q hq ↦
      ((closedLoop_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p).2
          q hq).2.2.2.1
    c_auxLoop := fun p m ↦ loopCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p }

/-- **Exact Centered-Product Factorization (`canonicalCenteredRenormTower4D_factorization`):**
    Under `canonicalCenteredRenormTower4D`, every displaced-plaquette word `w`, primary closed-loop
    polynomial `p`, and auxiliary closed-loop polynomial `p` evaluates at every lattice site `x`
    and link configuration `U` to `Z * ∏ (factor - ymExpect4D factor)`. -/
theorem canonicalCenteredRenormTower4D_factorization
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (Z_0mp : ℕ → ℝ) (hZ_0mp_pos : ∀ m : ℕ, 0 < Z_0mp m)
    (Z_2pp_diag : ℕ → ℝ) (hZ_2pp_diag_pos : ∀ m : ℕ, 0 < Z_2pp_diag m)
    (Z_2pp_off : ℕ → ℝ) (hZ_2pp_off_pos : ∀ m : ℕ, 0 < Z_2pp_off m)
    (Z_trace_mix c_trace_sub : ℕ → ℝ)
    (Z_curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ_curvQuad_pos : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z_curvQuad i j k l m)
    (curvQuadMix : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_curvQuad_trace c_curvQuad_sub : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (Z_poly : DisplacedPlaqMonomial4D → ℕ → ℝ)
    (hZ_poly_pos : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), 0 < Z_poly w m)
    (Z_loopPoly : ClosedLoopPoly4D → ℕ → ℝ)
    (hZ_loopPoly_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_loopPoly p m)
    (Z_auxLoop : ClosedLoopPoly4D → ℕ → ℝ)
    (hZ_auxLoop_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_auxLoop p m) :
    let P := canonicalCenteredRenormTower4D G C R_aux N_lat hN_pos β_lat
      Z_0mp hZ_0mp_pos Z_2pp_diag hZ_2pp_diag_pos Z_2pp_off hZ_2pp_off_pos
      Z_trace_mix c_trace_sub Z_curvQuad hZ_curvQuad_pos curvQuadMix
      c_curvQuad_trace c_curvQuad_sub Z_poly hZ_poly_pos Z_loopPoly hZ_loopPoly_pos
      Z_auxLoop hZ_auxLoop_pos
    (∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedPoly4D w) m x U =
        Z_poly w m * (w.map fun item ↦
          singlePlaqObs C.wilsonPlaq item x U -
            ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (singlePlaqObs C.wilsonPlaq item x)).prod) ∧
    (∀ (p : ClosedLoopPoly4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedLoopPoly4D p) m x U =
        Z_loopPoly p m * (p.map fun item ↦
          singleLoopObs C.rep item x U -
            ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (singleLoopObs C.rep item x)).prod) ∧
    (∀ (p : ClosedLoopPoly4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedAuxLoopPoly4D p) m x U =
        Z_auxLoop p m * (p.map fun item ↦
          singleLoopObs R_aux item x U -
            ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (singleLoopObs R_aux item x)).prod) := by
  intro P
  refine ⟨fun w m x U ↦ ?_, fun p m x U ↦ ?_, fun p m x U ↦ ?_⟩
  · have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    change Z_poly w m *
        (displacedPlaqCombo C.wilsonPlaq w
          (plaqCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w) x U -
          plaqCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w) = _
    rw [(displacedPlaq_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w).1 x U]
  · have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    change Z_loopPoly p m *
        (closedLoopPolyCombo C.rep p
          (loopCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p) x U -
          loopCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p) = _
    rw [(closedLoop_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p).1
        x U]
  · have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    change Z_auxLoop p m *
        (closedLoopPolyCombo R_aux p
          (loopCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p) x U -
          loopCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p) = _
    rw [(closedLoop_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p).1
        x U]

private lemma one_add_pow_le_two_pow_one_add {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (1 + u) ^ n ≤ (2 : ℝ) ^ n * (1 + u ^ n) := by
  by_cases h1 : u ≤ 1
  · calc (1 + u) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ (2 : ℝ) ^ n * (1 + u ^ n) := by
          have hp : 0 ≤ u ^ n := pow_nonneg hu n
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  · have hge : 1 ≤ u := le_of_not_ge h1
    calc (1 + u) ^ n ≤ (2 * u) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * u ^ n := mul_pow 2 u n
      _ ≤ (2 : ℝ) ^ n * (1 + u ^ n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma mcd_continuous_minkowskiTubeDiff (m : ℕ) (η : Spacetime4) (ε : ℝ) :
    Continuous (minkowskiTubeDiff m η ε) := by
  refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
  unfold minkowskiTubeDiff
  fun_prop

private lemma mcd_integrable_one_add_norm_spacetimeN (n : ℕ) :
    Integrable (fun x : SpacetimeN n ↦ (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)))
      (volume : Measure (SpacetimeN n)) := by
  refine integrable_one_add_norm ?_
  have hfr : Module.finrank ℝ (SpacetimeN n) = 4 * n := by
    simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
    ring
  rw [hfr]
  push_cast
  linarith

private lemma integrable_boundedIm_tubePairing_small_eps {m : ℕ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasBoundedImTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε * ‖η‖ ≤ 1)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Integrable (fun y : SpacetimeN (m + 1) ↦ F y * T (minkowskiTubeDiff m η ε y)) volume := by
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly 1 one_pos
  let deg : ℕ := 4 * (m + 1) + 1
  let K : ℕ := m * M
  let N_sem : ℕ := deg + K
  have hcont : Continuous (fun y : SpacetimeN (m + 1) ↦ F y * T (minkowskiTubeDiff m η ε y)) :=
    F.continuous.mul (hT_holo.continuousOn.comp_continuous
      (mcd_continuous_minkowskiTubeDiff m η ε) (fun y j ↦ imVec4_minkowskiTubeDiff hη hε0 y j))
  let P_gap : ℝ := ∏ _j : Fin m, (coneGap4D (ε • η)) ^ (-(p : ℤ))
  have hcone_ε : ε • η ∈ ForwardCone4D :=
    ⟨mul_pos hε0 hη.1, by
      have : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by
        unfold minkowskiSq4; dsimp; ring
      rw [this]; exact mul_pos (sq_pos_of_pos hε0) hη.2⟩
  have hP_nn : 0 ≤ P_gap := Finset.prod_nonneg fun _ _ ↦
    zpow_nonneg (coneGap4D_pos hcone_ε).le _
  let C_T : ℝ := C * (3 : ℝ) ^ K * P_gap
  let S_F : ℝ := (2 : ℝ) ^ N_sem *
    (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ N_sem 0 F)
  have hint_dom : Integrable
      (fun y : SpacetimeN (m + 1) ↦ (C_T * S_F) * (1 + ‖y‖) ^ (-(deg : ℝ))) volume :=
    (mcd_integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  refine hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hmem : minkowskiTubeDiff m η ε y ∈ ForwardTubeSet m :=
    fun j ↦ imVec4_minkowskiTubeDiff hη hε0 y j
  have him_eq : ∀ j : Fin m, imVec4 (minkowskiTubeDiff m η ε y j) = ε • η := fun j ↦ by
    ext μ; simp [imVec4, minkowskiTubeDiff]
  have him_le : ∀ j : Fin m, ‖imVec4 (minkowskiTubeDiff m η ε y j)‖ ≤ 1 := fun j ↦ by
    rw [him_eq j, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    exact hε1
  have h1_norm : ∀ j : Fin m, 1 + ‖minkowskiTubeDiff m η ε y j‖ ≤ 3 * (1 + ‖y‖) := fun j ↦ by
    have hj_le : ‖minkowskiTubeDiff m η ε y j‖ ≤ 2 * ‖y‖ + 1 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro μ
      change ‖((y j.succ μ - y j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖ ≤ _
      have h1 : ‖((y j.succ μ - y j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖ ≤
          |y j.succ μ - y j.castSucc μ| + ε * |η μ| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos hε0]
      have h2 : |y j.succ μ - y j.castSucc μ| ≤ 2 * ‖y‖ := by
        have ha : |y j.succ μ| ≤ ‖y‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (y j.succ) μ).trans (norm_le_pi_norm y j.succ)
        have hb : |y j.castSucc μ| ≤ ‖y‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (y j.castSucc) μ).trans
            (norm_le_pi_norm y j.castSucc)
        linarith [abs_sub (y j.succ μ) (y j.castSucc μ)]
      have h3 : ε * |η μ| ≤ 1 := by
        have hημ : |η μ| ≤ ‖η‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm η μ
        exact (mul_le_mul_of_nonneg_left hημ hε0.le).trans hε1
      linarith
    linarith [norm_nonneg y]
  have hprod_le : (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε y j‖) ^ M) ≤
      (3 : ℝ) ^ K * (1 + ‖y‖) ^ K := by
    calc (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε y j‖) ^ M)
        ≤ ∏ _j : Fin m, (3 * (1 + ‖y‖)) ^ M :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
            pow_le_pow_left₀ (by positivity) (h1_norm j) M
      _ = (3 : ℝ) ^ K * (1 + ‖y‖) ^ K := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow]
          dsimp only [K]
          rw [Nat.mul_comm M m]
  have hT_le : ‖T (minkowskiTubeDiff m η ε y)‖ ≤ C_T * (1 + ‖y‖) ^ K := by
    have h0 := hB _ hmem him_le
    simp_rw [him_eq] at h0
    calc ‖T (minkowskiTubeDiff m η ε y)‖
        ≤ C * ((3 : ℝ) ^ K * (1 + ‖y‖) ^ K) * P_gap :=
          h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hC) hP_nn)
      _ = C_T * (1 + ‖y‖) ^ K := by dsimp [C_T]; ring
  have hF_sem : (1 + ‖y‖) ^ N_sem * ‖F y‖ ≤ S_F := by
    have hp := one_add_pow_le_two_pow_one_add (norm_nonneg y) N_sem
    have hs0 : ‖F y‖ ≤ SchwartzMap.seminorm ℂ 0 0 F := by
      simpa using SchwartzMap.le_seminorm ℂ 0 0 F y
    have hsN : ‖y‖ ^ N_sem * ‖F y‖ ≤ SchwartzMap.seminorm ℂ N_sem 0 F := by
      simpa using SchwartzMap.le_seminorm ℂ N_sem 0 F y
    calc (1 + ‖y‖) ^ N_sem * ‖F y‖
        ≤ ((2 : ℝ) ^ N_sem * (1 + ‖y‖ ^ N_sem)) * ‖F y‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = (2 : ℝ) ^ N_sem * (‖F y‖ + ‖y‖ ^ N_sem * ‖F y‖) := by ring
      _ ≤ S_F := mul_le_mul_of_nonneg_left (add_le_add hs0 hsN) (by positivity)
  have h1y_pos : 0 < (1 + ‖y‖) ^ deg := pow_pos (by positivity) deg
  have hFK : ‖F y‖ * (1 + ‖y‖) ^ K ≤ S_F * (1 + ‖y‖) ^ (-(deg : ℝ)) := by
    have hrpow : (1 + ‖y‖) ^ (-(deg : ℝ)) = ((1 + ‖y‖) ^ deg)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ h1y_pos]
    have hpow_add : ‖F y‖ * (1 + ‖y‖) ^ K * (1 + ‖y‖) ^ deg = (1 + ‖y‖) ^ N_sem * ‖F y‖ := by
      dsimp [N_sem]; rw [pow_add]; ring
    rw [hpow_add]
    exact hF_sem
  rw [norm_mul]
  calc ‖F y‖ * ‖T (minkowskiTubeDiff m η ε y)‖
      ≤ ‖F y‖ * (C_T * (1 + ‖y‖) ^ K) := mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
    _ = C_T * (‖F y‖ * (1 + ‖y‖) ^ K) := by ring
    _ ≤ C_T * (S_F * (1 + ‖y‖) ^ (-(deg : ℝ))) :=
        mul_le_mul_of_nonneg_left hFK (by dsimp [C_T]; positivity)
    _ = (C_T * S_F) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by ring

/-- **Bounded-Imaginary Boundary Wightman Tensor Lorentz Transfer
    (`boundedIm_tensor_lorentz_of_tube`):**
    Transfers `global_so13_tensor_tube_covariance` directly onto `boundedImBoundaryWightman`
    for any finite tensor multiplet `[Fintype ι]` satisfying `HasBoundedImTubePolyBound`. -/
theorem boundedIm_tensor_lorentz_of_tube {ι : Type*} [Fintype ι] {m : ℕ}
    (T : ι → (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : ∀ a : ι, DifferentiableOn ℂ (T a) (ForwardTubeSet m))
    (hT_poly : ∀ a : ι, HasBoundedImTubePolyBound m (T a))
    (C_mat : ProperOrthochronousLorentz4 → ι → ι → ℂ)
    (hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m →
      ∀ a : ι, T a (lorentzTubeAct m Λ⁻¹ ζ) = ∑ b : ι, C_mat Λ b a * T b ζ)
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (Λ : ProperOrthochronousLorentz4) (a : ι)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    boundedImBoundaryWightman (T a) (hT_holo a) (hT_poly a) η₀ hη₀
        (schwartzLorentzN (m + 1) Λ F) =
      ∑ b : ι, C_mat Λ b a *
        boundedImBoundaryWightman (T b) (hT_holo b) (hT_poly b) η₀ hη₀ F := by
  let η₁ : Spacetime4 := Matrix.mulVec Λ.mat η₀
  have hη₁ : η₁ ∈ ForwardCone4D := mem_forwardCone4D_mulVec Λ hη₀
  have hLHS := tendsto_boundedIm_boundary (T a) (hT_holo a) (hT_poly a) η₀ hη₀
    (schwartzLorentzN (m + 1) Λ F)
  have hRHS_each : ∀ b : ι,
      Tendsto (fun ε : ℝ ↦ C_mat Λ b a * tubePairing m (T b) η₁ ε F)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (C_mat Λ b a *
          boundedImBoundaryWightman (T b) (hT_holo b) (hT_poly b) η₀ hη₀ F)) := fun b ↦ by
    rw [← boundedImBoundaryWightman_indep_eta (T b) (hT_holo b) (hT_poly b) η₀ η₁ hη₀ hη₁]
    exact (tendsto_boundedIm_boundary (T b) (hT_holo b) (hT_poly b) η₁ hη₁ F).const_mul _
  have hRHS := tendsto_finsetSum (Finset.univ : Finset ι) fun b _ ↦ hRHS_each b
  have hpos_den : 0 < 1 + ‖η₁‖ := by positivity
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      tubePairing m (T a) η₀ ε (schwartzLorentzN (m + 1) Λ F) =
        ∑ b : ι, C_mat Λ b a * tubePairing m (T b) η₁ ε F := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hpos_den))] with ε hε0 hε_lt
    replace hε0 : 0 < ε := hε0
    have hε1 : ε * ‖η₁‖ ≤ 1 := by
      have hm := (lt_div_iff₀ hpos_den).mp hε_lt
      nlinarith [norm_nonneg η₁]
    unfold tubePairing
    have hmp := Aperanton.ClaySpecTrivialCore4D.measurePreserving_lorentzEquivN (m + 1) Λ⁻¹
    rw [← MeasurePreserving.integral_comp'
      (f := (lorentzEquivN (m + 1) Λ⁻¹).toHomeomorph.toMeasurableEquiv) hmp]
    have hpt : ∀ y : SpacetimeN (m + 1),
        (schwartzLorentzN (m + 1) Λ F) (lorentzEquivN (m + 1) Λ⁻¹ y) *
          T a (minkowskiTubeDiff m η₀ ε (lorentzEquivN (m + 1) Λ⁻¹ y)) =
        ∑ b : ι, C_mat Λ b a * (F y * T b (minkowskiTubeDiff m η₁ ε y)) := by
      intro y
      have hF_eq : (schwartzLorentzN (m + 1) Λ F) (lorentzEquivN (m + 1) Λ⁻¹ y) = F y := by
        change F (lorentzEquivN (m + 1) Λ (lorentzEquivN (m + 1) Λ⁻¹ y)) = F y
        congr 1; ext k μ
        change Matrix.mulVec Λ.mat (Matrix.mulVec Λ⁻¹.mat (y k)) μ = y k μ
        rw [Matrix.mulVec_mulVec]
        change Matrix.mulVec (Λ.mat * Λ.invMat) (y k) μ = y k μ
        rw [Λ.hmul_inv, Matrix.one_mulVec]
      have hdiff_eq : minkowskiTubeDiff m η₀ ε (lorentzEquivN (m + 1) Λ⁻¹ y) =
          lorentzTubeAct m Λ⁻¹ (minkowskiTubeDiff m η₁ ε y) := by
        have hη_inv : Matrix.mulVec Λ⁻¹.mat η₁ = η₀ := by
          dsimp [η₁]; rw [Matrix.mulVec_mulVec]
          change Matrix.mulVec (Λ.invMat * Λ.mat) η₀ = η₀
          rw [Λ.hinv_mul, Matrix.one_mulVec]
        ext j μ
        have hl_app : ∀ k : Fin (m + 1),
            lorentzEquivN (m + 1) Λ⁻¹ y k = Matrix.mulVec Λ⁻¹.mat (y k) := fun _ ↦ rfl
        unfold minkowskiTubeDiff lorentzTubeAct
        rw [hl_app, hl_app, ← hη_inv]
        simp only [Matrix.mulVec, dotProduct]
        push_cast
        rw [← mul_assoc Complex.I, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ ↦ by ring
      have hmem_tube : minkowskiTubeDiff m η₁ ε y ∈ ForwardTubeSet m :=
        fun j ↦ imVec4_minkowskiTubeDiff hη₁ hε0 y j
      rw [hF_eq, hdiff_eq, hT_lorentz Λ _ hmem_tube a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ hpt y)) ?_
    have hint_each : ∀ b : ι,
        Integrable (fun y : SpacetimeN (m + 1) ↦
          C_mat Λ b a * (F y * T b (minkowskiTubeDiff m η₁ ε y))) volume := fun b ↦
      (integrable_boundedIm_tubePairing_small_eps
        (hT_holo b) (hT_poly b) hη₁ hε0 hε1 F).const_mul _
    rw [integral_finsetSum Finset.univ (fun b _ ↦ hint_each b)]
    refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

private lemma mcd_sum_mul_sum_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → ℂ) (g : β → ℂ) :
    (∑ x, f x) * (∑ y, g y) = ∑ q : α × β, f q.1 * g q.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Rank-2 Kronecker-product `ComplexSO4` matrix representation
    `(α, β), (μ, ν) ↦ wickConjMat g α μ * wickConjMat g β ν`. -/
def wickConjMat2 : ComplexSO4 →* Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ where
  toFun g p q := wickConjMat g p.1 q.1 * wickConjMat g p.2 q.2
  map_one' := by
    ext ⟨α, β⟩ ⟨μ, ν⟩
    simp only [map_one, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : α = μ <;> by_cases h2 : β = ν <;> simp [h1, h2]
  map_mul' g₁ g₂ := by
    ext ⟨α, β⟩ ⟨μ, ν⟩
    change wickConjMat (g₁ * g₂) α μ * wickConjMat (g₁ * g₂) β ν =
      ∑ q : Fin 4 × Fin 4, (wickConjMat g₁ α q.1 * wickConjMat g₁ β q.2) *
        (wickConjMat g₂ q.1 μ * wickConjMat g₂ q.2 ν)
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, mcd_sum_mul_sum_prod]
    exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Rank-4 Kronecker-product `ComplexSO4` matrix representation for curvature bilinears
    `Tr(F_{ij} F_{kl})`. -/
def wickConjMat4 :
    ComplexSO4 →* Matrix (Fin 4 × Fin 4 × Fin 4 × Fin 4) (Fin 4 × Fin 4 × Fin 4 × Fin 4) ℂ where
  toFun g p q :=
    wickConjMat g p.1 q.1 * wickConjMat g p.2.1 q.2.1 *
      wickConjMat g p.2.2.1 q.2.2.1 * wickConjMat g p.2.2.2 q.2.2.2
  map_one' := by
    ext ⟨a, b, c, d⟩ ⟨i, j, k, l⟩
    simp only [map_one, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = i <;> by_cases h2 : b = j <;>
      by_cases h3 : c = k <;> by_cases h4 : d = l <;> simp [h1, h2, h3, h4]
  map_mul' g₁ g₂ := by
    ext ⟨a, b, c, d⟩ ⟨i, j, k, l⟩
    change wickConjMat (g₁ * g₂) a i * wickConjMat (g₁ * g₂) b j *
        wickConjMat (g₁ * g₂) c k * wickConjMat (g₁ * g₂) d l =
      ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (wickConjMat g₁ a q.1 * wickConjMat g₁ b q.2.1 * wickConjMat g₁ c q.2.2.1 *
            wickConjMat g₁ d q.2.2.2) *
          (wickConjMat g₂ q.1 i * wickConjMat g₂ q.2.1 j * wickConjMat g₂ q.2.2.1 k *
            wickConjMat g₂ q.2.2.2 l)
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      mul_assoc, mul_assoc, mcd_sum_mul_sum_prod, mcd_sum_mul_sum_prod, mcd_sum_mul_sum_prod]
    exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- **Global `SO⁺(1, 3)` Lorentz Covariance of `0^{-+}`, `2^{++}`, and `Tr(F_{ij} F_{kl})` from
    Euclidean `SO(4, ℝ)` Wick Covariance (`pseudoscalar_stress_curvQuad_lorentz_of_wick_so4`):**
    Promotes Euclidean `SO(4, ℝ)` Wick covariance on time-ordered differences to global
    `ProperOrthochronousLorentz4` covariance across all `boundaryDistOfTubeMixed` distributions. -/
theorem pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x)) :
    (∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n
          (fun _ ↦ embedTag4D .pseudoscalar0mp) (schwartzLorentzN n Λ F) =
        boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n
          (fun _ ↦ embedTag4D .pseudoscalar0mp) F) ∧
    (∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ i : Fin n, γs i = embedTag4D .scalar0pp ∨ γs i = embedTag4D .pseudoscalar0mp) →
      ∀ (μ ν : Fin 4) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN (n + 1)) ℂ),
        boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (n + 1)
            (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (schwartzLorentzN (n + 1) Λ F) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            (Λ.mat α μ : ℂ) * (Λ.mat β ν : ℂ) *
              boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (n + 1)
                (Fin.cons (embedTag4D (.stress2pp α β)) γs) F) ∧
    (∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (i j k l : Fin 4) (Λ : ProperOrthochronousLorentz4)
        (F : SchwartzMap (SpacetimeN (n + 1)) ℂ),
        boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (n + 1)
            (Fin.cons (embedTag4D (.curvQuad i j k l)) γs) (schwartzLorentzN (n + 1) Λ F) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d' l : ℂ) *
              boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (n + 1)
                (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n Λ F
    rcases n with _ | m
    · have h0 : schwartzLorentzN 0 Λ F = F := by
        ext x; exact congrArg F (Subsingleton.elim (lorentzEquivN 0 Λ x) x)
      rw [h0]
    · let M_unit : ComplexSO4 →* Matrix Unit Unit ℂ :=
        { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (Matrix.mul_one 1).symm }
      have htube := global_so13_tensor_tube_covariance
        (fun _ : Unit ↦ tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp))
        M_unit (fun _ ↦ hHolo m _) (fun _ _ ↦ differentiable_const _)
        (fun R x hx hRx _ ↦ by
          rw [Fintype.sum_unique]; change _ = 1 * _; rw [one_mul]
          exact hPseudo_so4 m R x hx hRx)
      have hbdry := boundedIm_tensor_lorentz_of_tube
        (fun _ : Unit ↦ tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp))
        (fun _ ↦ hHolo m _) (fun _ ↦ hPoly m _)
        (fun g a b ↦ M_unit (embedLorentzWick g) a b)
        htube timeAxisEta timeAxisEta_mem_forwardCone4D Λ () F
      rw [Fintype.sum_unique] at hbdry
      change boundedImBoundaryWightman (tubeFn_mixed m fun _ ↦ embedTag4D .pseudoscalar0mp)
          (hHolo m _) (hPoly m _) timeAxisEta timeAxisEta_mem_forwardCone4D
          (schwartzLorentzN (m + 1) Λ F) =
        boundedImBoundaryWightman (tubeFn_mixed m fun _ ↦ embedTag4D .pseudoscalar0mp)
          (hHolo m _) (hPoly m _) timeAxisEta timeAxisEta_mem_forwardCone4D F
      simpa [M_unit] using hbdry
  · intro n γs hγs μ ν Λ F
    have htube := global_so13_tensor_tube_covariance
      (fun p : Fin 4 × Fin 4 ↦ tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs))
      wickConjMat2 (fun p ↦ hHolo n _)
      (fun p q ↦ (differentiable_wickConjMat_rot01 q.1 p.1).mul
        (differentiable_wickConjMat_rot01 q.2 p.2))
      (fun R x hx hRx ⟨a₁, a₂⟩ ↦ hStress_so4 n γs hγs R x hx hRx a₁ a₂)
    have hbdry := boundedIm_tensor_lorentz_of_tube
      (fun p : Fin 4 × Fin 4 ↦ tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs))
      (fun p ↦ hHolo n _) (fun p ↦ hPoly n _)
      (fun g p q ↦ wickConjMat2 (embedLorentzWick g) p q)
      htube timeAxisEta timeAxisEta_mem_forwardCone4D Λ (μ, ν) F
    change boundedImBoundaryWightman
        (tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp (μ, ν).1 (μ, ν).2)) γs))
        (hHolo n _) (hPoly n _) timeAxisEta timeAxisEta_mem_forwardCone4D
        (schwartzLorentzN (n + 1) Λ F) = _
    rw [hbdry, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    change (wickConjMat (embedLorentzWick Λ) α μ * wickConjMat (embedLorentzWick Λ) β ν) * _ = _
    rw [wickConjMat_embedLorentzWick, wickConjMat_embedLorentzWick]
    rfl
  · intro n γs hγs i j k l Λ F
    have htube := global_so13_tensor_tube_covariance
      (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
        tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs))
      wickConjMat4 (fun p ↦ hHolo n _)
      (fun p q ↦ (((differentiable_wickConjMat_rot01 q.1 p.1).mul
        (differentiable_wickConjMat_rot01 q.2.1 p.2.1)).mul
        (differentiable_wickConjMat_rot01 q.2.2.1 p.2.2.1)).mul
        (differentiable_wickConjMat_rot01 q.2.2.2 p.2.2.2))
      (fun R x hx hRx ⟨a₁, a₂, a₃, a₄⟩ ↦ hCurv_so4 n γs hγs R x hx hRx a₁ a₂ a₃ a₄)
    have hbdry := boundedIm_tensor_lorentz_of_tube
      (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
        tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs))
      (fun p ↦ hHolo n _) (fun p ↦ hPoly n _)
      (fun g p q ↦ wickConjMat4 (embedLorentzWick g) p q)
      htube timeAxisEta timeAxisEta_mem_forwardCone4D Λ (i, j, k, l) F
    change boundedImBoundaryWightman
        (tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad (i, j, k, l).1 (i, j, k, l).2.1
          (i, j, k, l).2.2.1 (i, j, k, l).2.2.2)) γs))
        (hHolo n _) (hPoly n _) timeAxisEta timeAxisEta_mem_forwardCone4D
        (schwartzLorentzN (n + 1) Λ F) = _
    rw [hbdry, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    change (wickConjMat (embedLorentzWick Λ) a i * wickConjMat (embedLorentzWick Λ) b j *
        wickConjMat (embedLorentzWick Λ) c k * wickConjMat (embedLorentzWick Λ) d' l) * _ = _
    rw [wickConjMat_embedLorentzWick, wickConjMat_embedLorentzWick,
      wickConjMat_embedLorentzWick, wickConjMat_embedLorentzWick]
    rfl

/-- **Multi-Channel Euclidean-to-Wightman and `CP-10` Reconstruction with General Loop Wick
    Phases (`reconstruct_jw1_and_cp10_with_wickPhase`):**
    Constructs `(jw1 : MultiChannelCurvatureFieldSystem4D G L core)` together with
    `ForwardTubeHolomorphyClause4D G L core jw1` (`CP-10`) for any unit-norm closed-loop Wick
    phase assignment `wickPhase_inr` on
    `DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D`. -/
def reconstruct_jw1_and_cp10_with_wickPhase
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
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (renorm : CurvatureRenormTower4D)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (hWickPhase_inr_norm : ∀ s, ‖wickPhase_inr s‖ = 1)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm (αs i) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm (αs i) m) y| ≤
            M_shell n αs δ)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hTube_mixed_holo_on : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hTube_mixed_poly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hTube_scalar_eq : ∀ m : ℕ,
      tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) =
        (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
          hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
          r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
          hEuclid hgap).tubeFn m)
    (hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hLocality_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
      (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
          (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
          (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n αs F)
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (hpos_W : MCBorchersPosDef
      (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly))
    (L_alg : ProperOrthochronousLorentz4 →
      (MCBorchersAlg FullChannelIdx4D →ₗ[ℂ] MCBorchersAlg FullChannelIdx4D))
    (hL_one : L_alg 1 = LinearMap.id)
    (hL_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4,
      L_alg (Λ₁ * Λ₂) = (L_alg Λ₁).comp (L_alg Λ₂))
    (hL_vac : ∀ Λ : ProperOrthochronousLorentz4,
      L_alg Λ (DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0) =
        DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0)
    (hL_shift : ∀ (Λ : ProperOrthochronousLorentz4) (a : Spacetime4)
      (φ : MCBorchersAlg FullChannelIdx4D),
      L_alg Λ (mcBorchersShift a φ) = mcBorchersShift (Matrix.mulVec Λ.mat a) (L_alg Λ φ))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg FullChannelIdx4D),
      mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          (L_alg Λ φ) (L_alg Λ ψ) =
        mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          φ ψ)
    (hL_scalar : ∀ (Λ : ProperOrthochronousLorentz4) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      L_alg Λ (DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ F) =
        DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ (schwartzLorentzN n Λ⁻¹ F))
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    {θ_sign : FullChannelIdx4D → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full)
    (J_os : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W →ₗᵢ[ℂ]
      Aperanton.OSRealTime.OSHilbertC (mcOSData hmc_os))
    (hJ_vac : J_os (mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W) =
      Aperanton.OSRealTime.osVacuumC (mcOSData hmc_os))
    (hJ_time : ∀ (t : ℝ) (v : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W),
      J_os (mcGNSPoincare
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W
          (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hTube_mixed_holo_on
              hTube_mixed_poly).2.2
          L_alg hL_form ⟨![t, 0, 0, 0], 1⟩ v) =
        Aperanton.OSRealTime.osRealTime (mcOSData hmc_os) (-t) (J_os v))
    (hCurvQuad_antisymm_left : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad j i k l)) =
        -mcGNSChannelState
            (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
            hpos_W (embedTag4D (.curvQuad i j k l)))
    (hCurvQuad_antisymm_right : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad i j l k)) =
        -mcGNSChannelState
            (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
            hpos_W (embedTag4D (.curvQuad i j k l)))
    (hCurvQuad_pair_symm : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad k l i j)) =
        mcGNSChannelState
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad i j k l)))
    (hExcited_curvQuad_weyl :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • ch (embedTag4D (.stress2pp μ ν)) f)
    (hParity_orthog :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ f g : SchwartzMap Spacetime4 ℂ,
        ⟪ch (embedTag4D .scalar0pp) f, ch (embedTag4D .pseudoscalar0mp) g⟫_ℂ = 0)
    (hExcited_scalar0pp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .scalar0pp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .scalar0pp) f ≠ 0)
    (hExcited_pseudoscalar0mp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) :
    let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
      hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
      r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
    Σ' jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      ForwardTubeHolomorphyClause4D G L core jw1 := by
  intro core
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
  have hobs_laws := fun α m ↦ latticeChannelObs4D_laws L.carrier R_aux N_lat φ_lat r_loc
    hφ_gauge_inv hφ_shift_cov hφ_local hφ_cont renorm α m
  have hex_lim := exists_subseq_mixed_offDiag_limit N_lat a_lat β_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop L.carrier.continuous_wilsonPlaq
    (latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm)
    (fun α m ↦ (hobs_laws α m).2.2.2) (fun α m ↦ (hobs_laws α m).2.1)
    M_shell (fun n αs {δ} hδ ↦ hM_shell n αs hδ)
  have hS_mix_shift : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
      (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagShiftN n a F) = S_mix n αs F := by
    obtain ⟨ν_sub, hν_sub, S_sub, hconv_sub, hsh_sub, _, _, _, _⟩ := hex_lim
    have hS_eq : S_mix = S_sub := by
      funext n αs
      ext F
      exact tendsto_nhds_unique ((hLat_mix n αs F).comp hν_sub.tendsto_atTop) (hconv_sub n αs F)
    rw [hS_eq]
    exact hsh_sub
  have hS_scal : ∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n :=
    mixed_offDiag_scalar_consistency N_lat a_lat β_lat L.carrier.wilsonPlaq
      (latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm)
      (embedTag4D .scalar0pp) id S_mix S
      (fun n F ↦ hLat_mix n (fun _ ↦ embedTag4D .scalar0pp) F) hLattice_origin
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed
    hTube_mixed_holo_on hTube_mixed_poly
  have hW_scal : ∀ n : ℕ, W_mix n (fun _ ↦ embedTag4D .scalar0pp) = core.wightman n := fun n ↦ by
    ext F
    cases n with
    | zero => exact (hbdry.1 _ F).trans (core.hWightman_zero F).symm
    | succ m =>
        have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
          timeAxisEta_mem_forwardCone4D F
        rw [hTube_scalar_eq m] at h1
        exact tendsto_nhds_unique h1
          (core.hTube_wightman_boundary m timeAxisEta timeAxisEta_mem_forwardCone4D F)
  let H_full : SeparableComplexHilbert := mcSeparableHilbert W_mix hpos_W
  let Ω_full : H_full := mcGNSVacuum W_mix hpos_W
  have hΩ_norm : ‖Ω_full‖ = 1 := mcGNSVacuum_norm W_mix hpos_W hbdry.1
  have hex_iota := exists_mcGNSIotaCore W_mix hpos_W (embedTag4D .scalar0pp)
    hW_scal core.hWightman_shift core.hWightman_lorentz
    core.Ω core.wightmanState core.hState_zero core.hState_dense
    (fun r s F G_fn ↦ wightmanGNSState_inner_general
      (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r s F G_fn)
  let iotaCore : core.H →ₗᵢ[ℂ] H_full := Classical.choose hex_iota
  have hiota_spec := Classical.choose_spec hex_iota
  let U_full := mcGNSPoincare W_mix hpos_W hbdry.2.2 L_alg hL_form
  have hU_laws := mcGNSPoincare_laws W_mix hpos_W hbdry.2.2 L_alg
    hL_one hL_mul hL_vac hL_shift hL_form
  have hU_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
      U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ) := by
    intro g
    let M_L : core.H →L[ℂ] H_full := (U_full g).comp iotaCore.toContinuousLinearMap
    let M_R : core.H →L[ℂ] H_full := iotaCore.toContinuousLinearMap.comp (core.U_poincare g)
    have hgen_eq : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
        M_L (core.wightmanState r F) = M_R (core.wightmanState r F) := fun r F ↦ by
      change U_full g (iotaCore (core.wightmanState r F)) =
        iotaCore (core.U_poincare g (core.wightmanState r F))
      rw [← hiota_spec.2 r F, core.hState_poincare r g.a g.Λ F, ← hiota_spec.2 r _]
      change U_full g (mcGNSEmbed W_mix hpos_W
          (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩ F)) =
        mcGNSEmbed W_mix hpos_W (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩
          (schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)))
      rw [mcGNSPoincare_embed, hL_scalar g.Λ r F, mcBorchersShift_single]
    have hspan : ∀ x ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (core.wightmanState r)),
        M_L x = M_R x := fun x hx ↦
      Submodule.span_induction (p := fun y _ ↦ M_L y = M_R y)
        (fun v hv ↦ by
          rcases Set.mem_iUnion.mp hv with ⟨r, F, rfl⟩
          exact hgen_eq r F)
        (by rw [map_zero, map_zero])
        (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hx
    intro ψ
    exact (isClosed_eq M_L.continuous M_R.continuous).closure_subset_iff.mpr hspan
      (core.hState_dense ψ)
  have hboch := bochnerMomMeasure_cone_and_shell_of_osIsometry
    (mcOSData hmc_os) (mcOS_hcont hmc_os) hgap_mc Ω_full hΩ_norm
    U_full hU_laws.1 hU_laws.2.1 hU_laws.2.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    J_os hJ_vac hJ_time
  let U_tube_full := poincareTubeOp U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
  have htube_laws := poincareTubeOp_laws_and_cp10 Ω_full U_full
    hU_laws.1 hU_laws.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    hΔ_full_pos (fun v ↦ (hboch.1 v).1) hboch.2.1
  have htube_iota : ∀ (x y : Spacetime4) (ψ : core.H),
      U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ) := fun x y ψ ↦ by
    have hcore_tube : core.U_tube x y ψ =
        poincareTubeOp core.U_poincare core.hU_unitary core.hU_trans_cont x y ψ := rfl
    rw [hcore_tube]
    exact poincareTubeOp_intertwines_isometry
      core.U_poincare core.hU_unitary core.hU_trans_cont
      U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
      iotaCore (fun a v ↦ hU_iota ⟨a, 1⟩ v) x y ψ
  have hlor_tags := pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hPseudo_so4 hStress_so4 hCurv_so4
  have hState_0pp : ∀ (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
      (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
      mcGNSChannelState W_mix hpos_W (embedTag4D .scalar0pp) f =
        iotaCore (core.wightmanState 1 (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf))) := by
    intro R hR f hf
    rw [← mcGNSState_one_eq_channelState W_mix hpos_W (embedTag4D .scalar0pp) R hR f hf]
    have h1 : (![embedTag4D .scalar0pp] : Fin 1 → FullChannelIdx4D) =
        fun _ ↦ embedTag4D .scalar0pp := by
      funext i; fin_cases i; rfl
    rw [h1]
    exact hiota_spec.2 1 _
  let I_mc : MultiChannelContinuumInput4D L core R_aux :=
    { renorm := renorm
      wickPhase_inr := wickPhase_inr
      hWickPhase_inr_norm := hWickPhase_inr_norm
      H_full := H_full
      Ω_full := Ω_full
      hΩ_full_norm := hΩ_norm
      iotaCore := iotaCore
      hΩ_full_eq := hiota_spec.1
      U_full := U_full
      hU_full_one := hU_laws.1
      hU_full_mul := hU_laws.2.1
      hU_full_vacuum := hU_laws.2.2.1
      hU_full_unitary := hU_laws.2.2.2.1
      hU_full_trans_cont := hU_laws.2.2.2.2.2.2
      hU_full_iota := hU_iota
      Δ_full := Δ_full
      hΔ_full_pos := hΔ_full_pos
      hΔ_full_le_core := hΔ_full_le
      hFourier_spec_all_full := hboch.2.2.1
      hFourier_spec_perp_full := hboch.2.2.2
      U_tube_full := U_tube_full
      hTube_full_real := htube_laws.1
      hTube_full_semigroup := htube_laws.2.1
      hTube_full_lorentz := fun Λ x y _ ↦ htube_laws.2.2.1 Λ x y
      hTube_full_massGap := htube_laws.2.2.2.1
      hTube_full_iota := htube_iota
      schwinger_mixed := S_mix
      hSchwinger_scalar_eq := hS_scal
      hSchwinger_mixed_shift := hS_mix_shift
      hLattice_origin_mixed := hLat_mix
      tubeFn_mixed := tubeFn_mixed
      hTube_mixed_holo_on := hTube_mixed_holo_on
      hTube_mixed_poly := hTube_mixed_poly
      hTube_scalar_eq := hTube_scalar_eq
      hTube_mixed_schwinger_bridge := hTube_mixed_schwinger_bridge
      hLocality_mixed := hLocality_mixed
      hPseudoscalar_lorentz := hlor_tags.1
      hStress1_lorentz := hlor_tags.2.1
      hCurvQuad1_lorentz := hlor_tags.2.2
      channelState := mcGNSChannelState W_mix hpos_W
      hState_scalar0pp := hState_0pp
      hState_chan_trans := hU_laws.2.2.2.2.2.1
      hState_chan_vacuum_inner := mcGNSChannelState_vacuum_inner W_mix hpos_W
      hState_chan_inner := mcGNSChannelState_inner W_mix hpos_W
      mixedState := mcGNSState W_mix hpos_W
      hMixedState_zero := mcGNSState_zero W_mix hpos_W
      hMixedState_scalar := hiota_spec.2
      hMixedState_one := mcGNSState_one_eq_channelState W_mix hpos_W
      hMixedState_dense := mcGNSState_dense W_mix hpos_W
      hMixedState_trans := hU_laws.2.2.2.2.1
      hMixedState_inner := mcGNSState_inner W_mix hpos_W
      hCurvQuad_antisymm_left := hCurvQuad_antisymm_left
      hCurvQuad_antisymm_right := hCurvQuad_antisymm_right
      hCurvQuad_pair_symm := hCurvQuad_pair_symm
      hExcited_curvQuad_weyl := hExcited_curvQuad_weyl
      hParity_orthog := hParity_orthog
      hExcited_scalar0pp := hExcited_scalar0pp
      hExcited_pseudoscalar0mp := hExcited_pseudoscalar0mp
      hExcited_stress01 := hExcited_stress01
      hPoly_excited := hPoly_excited
      q_norm := q_norm
      hLoopPoly_norm_upper := hLoopPoly_norm_upper
      hLoopPoly_norm_lower := hLoopPoly_norm_lower
      hDim_filtration_unbounded := hDim_filtration_unbounded }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_lat hN_pos a_lat ha_pos
    ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv
    hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin
    hC₀ hlaws ho4 hreal hEuclid hgap jw1 htube_laws.2.2.2.2.1 htube_laws.2.2.2.2.2
  exact ⟨jw1, cp10⟩

/-- **Multi-Channel Euclidean-to-Wightman and `CP-10` Reconstruction
    (`reconstruct_jw1_and_cp10_from_euclidean`):**
    Specialization of `reconstruct_jw1_and_cp10_with_wickPhase` to `wickPhase_inr := fun _ ↦ 1`. -/
def reconstruct_jw1_and_cp10_from_euclidean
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
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (renorm : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm (αs i) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm (αs i) m) y| ≤
            M_shell n αs δ)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hTube_mixed_holo_on : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hTube_mixed_poly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hTube_scalar_eq : ∀ m : ℕ,
      tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) =
        (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
          hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
          r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
          hEuclid hgap).tubeFn m)
    (hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (fun _ ↦ 1) (αs i)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hLocality_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
      (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
          (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
          (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n αs F)
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (hpos_W : MCBorchersPosDef
      (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly))
    (L_alg : ProperOrthochronousLorentz4 →
      (MCBorchersAlg FullChannelIdx4D →ₗ[ℂ] MCBorchersAlg FullChannelIdx4D))
    (hL_one : L_alg 1 = LinearMap.id)
    (hL_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4,
      L_alg (Λ₁ * Λ₂) = (L_alg Λ₁).comp (L_alg Λ₂))
    (hL_vac : ∀ Λ : ProperOrthochronousLorentz4,
      L_alg Λ (DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0) =
        DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0)
    (hL_shift : ∀ (Λ : ProperOrthochronousLorentz4) (a : Spacetime4)
      (φ : MCBorchersAlg FullChannelIdx4D),
      L_alg Λ (mcBorchersShift a φ) = mcBorchersShift (Matrix.mulVec Λ.mat a) (L_alg Λ φ))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg FullChannelIdx4D),
      mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          (L_alg Λ φ) (L_alg Λ ψ) =
        mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          φ ψ)
    (hL_scalar : ∀ (Λ : ProperOrthochronousLorentz4) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      L_alg Λ (DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ F) =
        DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ (schwartzLorentzN n Λ⁻¹ F))
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    {θ_sign : FullChannelIdx4D → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full)
    (J_os : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W →ₗᵢ[ℂ]
      Aperanton.OSRealTime.OSHilbertC (mcOSData hmc_os))
    (hJ_vac : J_os (mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W) =
      Aperanton.OSRealTime.osVacuumC (mcOSData hmc_os))
    (hJ_time : ∀ (t : ℝ) (v : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W),
      J_os (mcGNSPoincare
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W
          (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hTube_mixed_holo_on
              hTube_mixed_poly).2.2
          L_alg hL_form ⟨![t, 0, 0, 0], 1⟩ v) =
        Aperanton.OSRealTime.osRealTime (mcOSData hmc_os) (-t) (J_os v))
    (hCurvQuad_antisymm_left : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad j i k l)) =
        -mcGNSChannelState
            (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
            hpos_W (embedTag4D (.curvQuad i j k l)))
    (hCurvQuad_antisymm_right : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad i j l k)) =
        -mcGNSChannelState
            (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
            hpos_W (embedTag4D (.curvQuad i j k l)))
    (hCurvQuad_pair_symm : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad k l i j)) =
        mcGNSChannelState
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad i j k l)))
    (hExcited_curvQuad_weyl :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • ch (embedTag4D (.stress2pp μ ν)) f)
    (hParity_orthog :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ f g : SchwartzMap Spacetime4 ℂ,
        ⟪ch (embedTag4D .scalar0pp) f, ch (embedTag4D .pseudoscalar0mp) g⟫_ℂ = 0)
    (hExcited_scalar0pp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .scalar0pp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .scalar0pp) f ≠ 0)
    (hExcited_pseudoscalar0mp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) :
    let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
      hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
      r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
    Σ' jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      ForwardTubeHolomorphyClause4D G L core jw1 :=
  reconstruct_jw1_and_cp10_with_wickPhase L N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
    R_aux renorm (fun _ ↦ 1) (fun _ ↦ norm_one) S_mix hLat_mix M_shell hM_shell
    tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hTube_scalar_eq
    hTube_mixed_schwinger_bridge hLocality_mixed hPseudo_so4 hStress_so4 hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    hmc_os hgap_mc J_os hJ_vac hJ_time hCurvQuad_antisymm_left hCurvQuad_antisymm_right
    hCurvQuad_pair_symm hExcited_curvQuad_weyl hParity_orthog hExcited_scalar0pp
    hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded

/-- **Direct `JW-2` Construction from `twoPointRadialOfOffDiag`
    (`reconstruct_jw2_from_twoLoop_and_radial`):**
    Constructs `twoPointRadial := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal` with `vac1 = 0`,
    proving continuity on `(0, +∞)`, the global integral representation of `core.schwinger 2`, and
    one-loop logarithmic bare-coupling scaling directly from `hTwoLoop` and `hAF_lim`. -/
def reconstruct_jw2_from_twoLoop_and_radial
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
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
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
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF_pos : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * a_lat m))))
      atTop (𝓝 0))
    (hAF_lim : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)) :
    ShortDistanceAsymptoticFreedomClause4D G L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
        hEuclid hgap) :=
  buildAsymptoticFreedomClause4D
    (core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
      hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
      r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
      hEuclid hgap)
    hΛ_pos hc_AF_pos hTwoLoop 0 hSchw1_zero
    (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal)
    (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal)
    (fun F ↦ by
      change S 2 F - (0 : ℂ) ^ 2 * (∫ x : SpacetimeN 2, F.1 x) = _
      rw [zero_pow two_ne_zero, zero_mul, sub_zero]
      exact schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal F)
    hAF_lim

/-- **Direct `JW-3` Construction from Wightman Ward Identities and Borchers Momentum
    (`reconstruct_jw3_from_ward_and_plateau`):**
    Constructs `stressMatrixElem jw1`, `canonicalTimeCutoff`, `canonicalSpatialCutoffSeq`, and
    `P_borchers jw1` directly on `jw1 : MultiChannelCurvatureFieldSystem4D G L core`. -/
def reconstruct_jw3_from_ward_and_plateau
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hW_symm : ∀ (n : ℕ) (ξ : Fin n → jw1.ChannelIdx) (i₀ : Fin n) (a b : Fin 4),
      jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp a b))) =
        jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp b a))))
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      (ν : Fin 4) (F : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        jw1.wightman_mixed (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
          (schwartzStarRevProd r (s + 1) F
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    {c_trace_anom : ℝ} (hc_trace_anom_ne_zero : c_trace_anom ≠ 0)
    (hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f)
    (hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0)
    (hWeak_plateau : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx)
      (F : SchwartzMap (SpacetimeN r) ℂ) (φ : jw1.H_full) (ν : Fin 4),
      let hψ := mixedState_mem_D_borchers jw1 r αs F
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨jw1.mixedState r αs F, hψ⟩⟫_ℂ)
        atTop (𝓝 ⟪φ, P_borchers jw1 ν ⟨jw1.mixedState r αs F, hψ⟩⟫_ℂ)) :
    ConservedContinuumStressTensorClause4D G L core jw1 :=
  buildConservedContinuumStressTensor4D jw1
    (stressBorchersOp_symm_of_wightman jw1 hW_symm)
    (stressBorchersOp_conserved_of_wightman jw1 hW_div)
    hc_trace_anom_ne_zero hQuantum_trace_anomaly hStress00_nonzero hWeak_plateau

/-- **Direct `JW-4` Construction from Unpacked Short-Distance Product Coefficients
    (`reconstruct_jw4_from_wilson_ope`):**
    Shrinks `r_base > 0` automatically to `r_OPE > 0` inside which `jw2.twoPointRadial > 0`
    by `jw2.hShortDistance_af_limit`, assembling `ShortDistanceWilsonOPEClause4D`. -/
def reconstruct_jw4_from_wilson_ope
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → jw1.ChannelIdx)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K : ℕ) (k : Fin K) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K k z‖ ≤
          ampBound a b K k *
            (euclidNorm4 z) ^
              ((jw1.chanDim (opeBasis a b K k) : ℝ) -
                (jw1.chanDim (jw1.embedTag a) : ℝ) -
                (jw1.chanDim (jw1.embedTag b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → jw1.ChannelIdx) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → jw1.ChannelIdx)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (jw2.twoPointRadial (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖jw1.schwinger_mixed (n + 2)
            (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              jw1.schwinger_mixed n γs F_spec +
            ∑ k : Fin K, wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
              jw1.schwinger_mixed (n + 1) (Fin.cons (opeBasis a b K k) γs) F_center)‖ ≤
          remConst a b K n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K)) :
    ShortDistanceWilsonOPEClause4D G L base jw1 jw2 :=
  buildWilsonOPEClause4D
    { remExp := E_ope
      r_base := r_base
      hr_base_pos := hr_base_pos
      opeBasis := opeBasis
      offScalarIdentityC := offScalarIdentityC
      wilsonC := wilsonC
      logPower := logPower
      ampBound := ampBound
      hWilsonC_power_log_bound := hWilsonC_power_log_bound
      remConst := remConst
      hOPE_remainder := hOPE_remainder }

end UnpackedBuilders

/-!
## Section 2 (`MCD2`): Simultaneous Cantor Diagonalization, Finite-Torus Reflection Positivity,
and `[1/2, 1]` Schwartz-Ball Loop Rescaling
-/

section CantorOSAndBallRescaling

/-- Pullback of a `CurvatureRenormTower4D` along a subsequence `μ : ℕ → ℕ`. -/
def subseqRenormTower4D (P : CurvatureRenormTower4D) (μ : ℕ → ℕ) : CurvatureRenormTower4D where
  r_mix := P.r_mix
  Z_0mp := fun k ↦ P.Z_0mp (μ k)
  hZ_0mp_pos := fun k ↦ P.hZ_0mp_pos (μ k)
  Z_2pp_diag := fun k ↦ P.Z_2pp_diag (μ k)
  hZ_2pp_diag_pos := fun k ↦ P.hZ_2pp_diag_pos (μ k)
  Z_2pp_off := fun k ↦ P.Z_2pp_off (μ k)
  hZ_2pp_off_pos := fun k ↦ P.hZ_2pp_off_pos (μ k)
  Z_trace_mix := fun k ↦ P.Z_trace_mix (μ k)
  c_trace_sub := fun k ↦ P.c_trace_sub (μ k)
  Z_curvQuad := fun i j k₀ l n ↦ P.Z_curvQuad i j k₀ l (μ n)
  hZ_curvQuad_pos := fun i j k₀ l n ↦ P.hZ_curvQuad_pos i j k₀ l (μ n)
  curvQuadMix := fun i j k₀ l n ↦ P.curvQuadMix i j k₀ l (μ n)
  c_curvQuad_trace := fun i j k₀ l n ↦ P.c_curvQuad_trace i j k₀ l (μ n)
  c_curvQuad_sub := fun i j k₀ l n ↦ P.c_curvQuad_sub i j k₀ l (μ n)
  Z_poly := fun w k ↦ P.Z_poly w (μ k)
  hZ_poly_pos := fun w k ↦ P.hZ_poly_pos w (μ k)
  polyMix := fun w k ↦ P.polyMix w (μ k)
  hPolyMix_len := fun w k q hq ↦ P.hPolyMix_len w (μ k) q hq
  hPolyMix_rad := fun w k q hq ↦ P.hPolyMix_rad w (μ k) q hq
  c_poly := fun w k ↦ P.c_poly w (μ k)
  Z_loopPoly := fun p k ↦ P.Z_loopPoly p (μ k)
  hZ_loopPoly_pos := fun p k ↦ P.hZ_loopPoly_pos p (μ k)
  loopPolyMix := fun p k ↦ P.loopPolyMix p (μ k)
  hLoopPolyMix_rad := fun p k q hq ↦ P.hLoopPolyMix_rad p (μ k) q hq
  c_loopPoly := fun p k ↦ P.c_loopPoly p (μ k)
  Z_auxLoop := fun p k ↦ P.Z_auxLoop p (μ k)
  hZ_auxLoop_pos := fun p k ↦ P.hZ_auxLoop_pos p (μ k)
  auxLoopMix := fun p k ↦ P.auxLoopMix p (μ k)
  hAuxLoopMix_rad := fun p k q hq ↦ P.hAuxLoopMix_rad p (μ k) q hq
  c_auxLoop := fun p k ↦ P.c_auxLoop p (μ k)

lemma latticeChannelObs4D_subseq
    {G : Type*} [Group G] [TopologicalSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D) (μ : ℕ → ℕ)
    (α : FullChannelIdx4D) (k : ℕ) :
    latticeChannelObs4D C R_aux (fun j ↦ N_lat (μ j)) (fun j ↦ φ_0pp (μ j))
      (subseqRenormTower4D P μ) α k =
      latticeChannelObs4D C R_aux N_lat φ_0pp P α (μ k) := by
  rcases α with t | (w | (p | p))
  · cases t <;> rfl
  · rfl
  · rfl
  · rfl

/-- **Simultaneous Multi-Channel Cantor Diagonalization Along the Two-Loop Schedule (`MCD2a`,
    `exists_cantor_mixed_limit_along_twoLoop_subseq`):**
    Refines any scalar convergent subsequence `ν : ℕ → ℕ` along `(twoLoopTorusSide M₀ K,
    twoLoopSpacing ℓ_conf M₀, twoLoopBetaSchedule G L β_cross δβ)` to a strictly increasing
    subsequence `ν' = ν ∘ μ` on which `latticeMixedSchwinger` converges simultaneously across
    all orders `n`, all channel tuples `αs : Fin n → FullChannelIdx4D`, and all off-diagonal
    test functions `F ∈ OffDiagSchwartzSubmodule n`, while preserving the scalar limit `S`,
    `transmutedLambdaYM G L ℓ_conf M₀ β_cross > 0`, and Caswell–Jones `51 / 121` asymptotics. -/
theorem exists_cantor_mixed_limit_along_twoLoop_subseq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n
            ((twoLoopTorusSide M₀ K (ν k) : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun i ↦ latticeChannelObs4D L.carrier R_aux
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν' := fun k : ℕ ↦ ν (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν' k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν' k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)
        (ν' k)
      let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D renorm μ
      StrictMono ν' ∧
      (∀ k : ℕ, 0 < N'_lat k) ∧
      (∀ k : ℕ, Even (N'_lat k)) ∧
      (∀ k : ℕ, 0 < a'_lat k) ∧
      Tendsto a'_lat atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
      (∀ k : ℕ, 0 < β'_lat k) ∧
      Tendsto β'_lat atTop atTop ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
        (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
        φ'_lat k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_lat k x U) ∧
      (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
        φ'_lat k (x + v) (shiftConfig v U) = φ'_lat k x U) ∧
      Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
        (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
        φ'_lat k x U = φ'_lat k x V) ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_lat k x)) ∧
      Tendsto
        (fun k : ℕ ↦
          β'_lat k -
            oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a'_lat k)) -
            oneLoopBetaSlope4D G L *
              (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
                (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
              Real.log (Real.log (1 / (Λ_YM * a'_lat k))))
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ β'_lat k / Real.log (1 / a'_lat k))
        atTop (𝓝 (oneLoopBetaSlope4D G L)) ∧
      (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k)
            (φ'_lat k) n F_s.1)
          atTop (𝓝 (S n F_s))) ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier R_aux N'_lat φ'_lat renorm' (αs i) k) F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagShiftN n a F_s) = S_mix n αs F_s) ∧
        (∀ (αs : Fin 0 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F_s = F_s.1 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F_s.1 x‖) := by
  intro Λ_YM
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR_full := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  let N_sub : ℕ → ℕ := fun k ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub : ℕ → ℝ := fun k ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub : ℕ → ℝ := fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
      (β_sub k) (cube4 (N_sub k))
  let bpos := cubeBump4D (1 / 4) (by norm_num) ![1, 0, 0, 0]
  have hbpos_bdd : ∀ v : Spacetime4, bpos v ≠ 0 → euclidNormSq4 v ≤ 3 ^ 2 := fun v hv ↦ by
    have hc : ∀ μ : Fin 4, |v μ - (![1, 0, 0, 0] : Spacetime4) μ| < 1 / 4 := fun μ ↦
      cubeBump4DRaw_coord_lt_of_ne_zero (r := 1 / 4) (c := ![1, 0, 0, 0]) (by norm_num) hv μ
    rw [euclidNormSq4_eq]
    have h0 := abs_le.mp (hc 0).le
    have h1 := abs_le.mp (hc 1).le
    have h2 := abs_le.mp (hc 2).le
    have h3 := abs_le.mp (hc 3).le
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    nlinarith
  have hbpos_pos : ∀ v : Spacetime4, bpos v ≠ 0 → (1 / 2 : ℝ) ≤ v 0 := fun v hv ↦ by
    have hc := (cubeBump4DRaw_coord_lt_of_ne_zero (r := 1 / 4) (c := ![1, 0, 0, 0])
      (by norm_num) hv 0).le
    have h0 := abs_le.mp hc
    simp only [Matrix.cons_val_zero] at h0
    linarith
  have hres_laws : ∀ m : ℕ,
      (∀ (x : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
          (g : Site4D (cube4 (twoLoopTorusSide M₀ K m)) → G)
          (U : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
        rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x
            (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
          rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x U) ∧
      (∀ (x v : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
        rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))
            (x + v) (shiftConfig v U) =
          rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x U) ∧
      (∀ (x : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
          (U V : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
        (∀ e : Link4D (cube4 (twoLoopTorusSide M₀ K m)),
          SiteNear4D (cube4 (twoLoopTorusSide M₀ K m)) 1 x e.1 → U e = V e) →
        rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x U =
          rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x V) ∧
      (∀ x : Site4D (cube4 (twoLoopTorusSide M₀ K m)),
        Continuous (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x)) := by
    intro m
    have hc := carrier_cube_rescaled_laws_and_variance L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
      (twoLoopBetaSchedule G L β_cross δβ m) (twoLoopSpacing ℓ_conf M₀ m)
      (twoLoopTorusSide M₀ K m) 3 (by norm_num) (1 / 2) (by norm_num) bpos hbpos_bdd hbpos_pos
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  have hobs_sub := fun α k ↦ latticeChannelObs4D_laws L.carrier R_aux N_sub φ_sub (fun _ ↦ 1)
    (fun j ↦ (hres_laws (ν j)).1) (fun j ↦ (hres_laws (ν j)).2.1)
    (fun j ↦ (hres_laws (ν j)).2.2.1) (fun j ↦ (hres_laws (ν j)).2.2.2) renorm α k
  obtain ⟨μ, hμ, S_mix, hconv_mix, hsh_mix, _, hzero_mix, hshell_mix, _⟩ :=
    exists_subseq_mixed_offDiag_limit N_sub a_sub β_sub
      (fun k ↦ ha_props.1 (ν k)) (ha_props.2.2.2.comp hν.tendsto_atTop)
      (hIR_full.comp hν.tendsto_atTop) L.carrier.continuous_wilsonPlaq
      (latticeChannelObs4D L.carrier R_aux N_sub φ_sub renorm)
      (fun α k ↦ (hobs_sub α k).2.2.2) (fun α k ↦ (hobs_sub α k).2.1)
      M_shell (fun n αs {δ} hδ ↦ hM_shell n αs hδ)
  have hν' : StrictMono (fun k : ℕ ↦ ν (μ k)) := hν.comp hμ
  have h2loop := twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν'
  have hconv_G' : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_sub (μ k)) (cube4 (N_sub (μ k))) (a_sub (μ k))
          (φ_sub (μ k)) n F_s.1) atTop (𝓝 (S n F_s)) :=
    fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop
  have hS_scal : ∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n :=
    mixed_offDiag_scalar_consistency N_sub a_sub β_sub L.carrier.wilsonPlaq
      (latticeChannelObs4D L.carrier R_aux N_sub φ_sub renorm)
      (embedTag4D .scalar0pp) μ S_mix S
      (fun n F_s ↦ hconv_mix n (fun _ ↦ embedTag4D .scalar0pp) F_s) hconv_G'
  have ha'_zero : Tendsto (fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν (μ k))) atTop (𝓝 0) :=
    ha_props.2.2.2.comp hν'.tendsto_atTop
  have hr1_zero : Tendsto
      (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν (μ k))) atTop (𝓝 0) := by
    simpa using ha'_zero
  refine ⟨hΛ_pos, μ, hμ, hν',
    fun k ↦ twoLoopTorusSide_pos hM₀ K (ν (μ k)),
    fun k ↦ twoLoopTorusSide_even M₀ K (ν (μ k)),
    fun k ↦ ha_props.1 (ν (μ k)),
    ha'_zero,
    hIR_full.comp hν'.tendsto_atTop,
    fun k ↦ hβ_props.2.1 (ν (μ k)),
    hβ_props.2.2.comp hν'.tendsto_atTop,
    fun k ↦ (hres_laws (ν (μ k))).1,
    fun k ↦ (hres_laws (ν (μ k))).2.1,
    hr1_zero,
    fun k ↦ (hres_laws (ν (μ k))).2.2.1,
    fun k ↦ (hres_laws (ν (μ k))).2.2.2,
    h2loop.1,
    h2loop.2,
    hconv_G',
    S_mix,
    ?_,
    hS_scal,
    hsh_mix,
    hzero_mix,
    hshell_mix⟩
  intro n αs F_s
  refine (hconv_mix n αs F_s).congr fun k ↦ ?_
  have hfun : (fun i ↦ latticeChannelObs4D L.carrier R_aux N_sub φ_sub renorm (αs i) (μ k)) =
      fun i ↦ latticeChannelObs4D L.carrier R_aux (fun j ↦ N_sub (μ j)) (fun j ↦ φ_sub (μ j))
        (subseqRenormTower4D renorm μ) (αs i) k :=
    funext fun i ↦ (latticeChannelObs4D_subseq L.carrier R_aux N_sub φ_sub renorm μ (αs i) k).symm
  exact congrArg (fun φs ↦ latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub (μ k))
    (cube4 (N_sub (μ k))) (a_sub (μ k)) n φs F_s.1) hfun

/-- **Exact Finite-Torus `cellRefl0` Covariance on Hypercube-Centered Channels (`MCD2b-1`,
    `hypercubeTag_cellRefl0_exact`):**
    At every finite lattice side `N_lat m` and coupling `β`, `.scalar0pp` (`+1`), `.pseudoscalar0mp`
    (`-1`), and `.stress2pp μ ν` (`(if μ = 0 then -1 else 1) * (if ν = 0 then -1 else 1)`) transform
    by exact signs under `(cellRefl0 x, reflLinkConfig0 U)` on `(G, C.wilsonPlaq)`. -/
theorem hypercubeTag_cellRefl0_exact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (Z_lat β_lat : ℕ → ℝ) (P : CurvatureRenormTower4D) (m : ℕ)
    (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) :
    let φ_0pp := fun j : ℕ ↦ rescaledCubeField C (Z_lat j) (β_lat j) (cube4 (N_lat j))
    latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D .scalar0pp) m (cellRefl0 x) U =
      1 * latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D .scalar0pp) m x
        (reflLinkConfig0 U) ∧
    latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D .pseudoscalar0mp) m (cellRefl0 x) U =
      (-1 : ℝ) * latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D .pseudoscalar0mp) m x
        (reflLinkConfig0 U) ∧
    (∀ μ ν : Fin 4,
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) m (cellRefl0 x) U =
        ((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
          latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) m x
            (reflLinkConfig0 U)) := by
  intro φ_0pp
  have hrefl_conf : actConfIso G (reflAxis 0) U = reflLinkConfig0 U :=
    Aperanton.LatticeGroup4D.actConf_reflAxis0
      (Aperanton.LatticeGroup4D.isoCompat (N_lat m) (reflAxis 0)) U
  have hcell_0pp : ∀ y : Site4D (cube4 (N_lat m)),
      φ_0pp m (cellRefl0 y) U = φ_0pp m y (reflLinkConfig0 U) := fun y ↦
    readsCell_aff (Z_lat m)
      (fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField C.wilsonPlaq))
      (fun z W ↦ plaqCubeCellField_cellRefl0 C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv z W)
      y U
  refine ⟨?_, ?_, fun μ ν ↦ ?_⟩
  · change φ_0pp m (cellRefl0 x) U = 1 * φ_0pp m x (reflLinkConfig0 U)
    rw [one_mul, hcell_0pp x]
  · change P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq (cellRefl0 x) U =
      (-1 : ℝ) * (P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq x (reflLinkConfig0 U))
    have hp := plaqDualPseudoscalarField_reflAxis_neg (L := N_lat m) 0
      C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv (cellRefl0 x) U
    rw [cellReflAxis_zero, cellRefl0_involutive, hrefl_conf] at hp
    rw [hp]
    ring
  · have hobs_st : ∀ (μ' ν' : Fin 4) (y : Site4D (cube4 (N_lat m)))
        (V : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ' ν')) m y V =
          (if μ' = ν' then P.Z_2pp_diag m else P.Z_2pp_off m) *
            plaqStressTensorFieldCov C.wilsonPlaq μ' ν' y V +
          (if μ' = ν' then (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m y V - P.c_trace_sub m)
            else 0) := fun _ _ _ _ ↦ rfl
    have hst := plaqStressTensorFieldCov_actConfIso (L := N_lat m) (reflAxis 0)
      C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν (cellRefl0 x) U
    rw [actCellIso_reflAxis, cellReflAxis_zero, cellRefl0_involutive, hrefl_conf] at hst
    simp only [axisSign_reflAxis, reflAxis_perm, Equiv.Perm.one_apply] at hst
    by_cases hμν : μ = ν
    · subst hμν
      have hsq1 : (if μ = 0 then (-1 : ℝ) else 1) * (if μ = 0 then (-1 : ℝ) else 1) = 1 := by
        by_cases h0 : μ = 0 <;> simp [h0]
      change (if μ = μ then P.Z_2pp_diag m else P.Z_2pp_off m) *
          plaqStressTensorFieldCov C.wilsonPlaq μ μ (cellRefl0 x) U +
          (if μ = μ then (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m (cellRefl0 x) U -
            P.c_trace_sub m) else 0) = _
      simp only [↓reduceIte, hsq1, one_mul]
      rw [hsq1, one_mul] at hst
      rw [hst.symm, hcell_0pp x, hobs_st]
      simp only [↓reduceIte]
    · change (if μ = ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
          plaqStressTensorFieldCov C.wilsonPlaq μ ν (cellRefl0 x) U +
          (if μ = ν then (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m (cellRefl0 x) U -
            P.c_trace_sub m) else 0) = _
      simp only [hμν, ↓reduceIte, add_zero]
      have hmul_sq :
          ((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
            ((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) = 1 := by
        by_cases hμ0 : μ = 0 <;> by_cases hν0 : ν = 0 <;> simp [hμ0, hν0]
      calc P.Z_2pp_off m * plaqStressTensorFieldCov C.wilsonPlaq μ ν (cellRefl0 x) U
          = P.Z_2pp_off m *
              (((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
                (((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
                  plaqStressTensorFieldCov C.wilsonPlaq μ ν (cellRefl0 x) U)) := by
              rw [← mul_assoc ((if μ = 0 then (-1 : ℝ) else 1) * _), hmul_sq, one_mul]
        _ = P.Z_2pp_off m *
              (((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
                plaqStressTensorFieldCov C.wilsonPlaq μ ν x (reflLinkConfig0 U)) := by
              rw [← hst]
        _ = ((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
              (P.Z_2pp_off m *
                plaqStressTensorFieldCov C.wilsonPlaq μ ν x (reflLinkConfig0 U)) := by
              ring
        _ = ((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1)) *
              latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) m x
                (reflLinkConfig0 U) := by
              rw [hobs_st]
              simp only [hμν, ↓reduceIte, add_zero]

private lemma latticeMixedSchwinger_prod_eq_expect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ (k : Fin n) (x : Site4D N), Continuous (φs k x))
    (R : ℝ) (hR : 0 < R) (f : Fin n → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin n, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hreal : ∀ (k : Fin n) (v : Spacetime4), (f k v).im = 0) :
    latticeMixedSchwinger s β N a n φs (schwartzProdOfCpt n R f hR hf) =
      ((ymExpect4D G s β N
        (fun U ↦ ∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.smeared N a (φs k) (f k) U) : ℝ) :
          ℂ) := by
  classical
  rw [latticeMixedSchwinger_apply_siteCorr]
  have hpt : ∀ x : SpacetimeN n,
      schwartzProdOfCpt n R f hR hf x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ) =
      ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n,
          (f k (x k) * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) (x k))) *
          ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φs k (σ k) U) : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single
      (fun k : Fin n ↦ Aperanton.ClaySpecCellReflection4D.cellSite N a (x k))]
    · rw [schwartzProdOfCpt_apply]
      have h1 : ∏ k : Fin n, (f k (x k) *
          Aperanton.ClaySpecCellReflection4D.cellInd N a
            (Aperanton.ClaySpecCellReflection4D.cellSite N a (x k)) (x k)) =
          ∏ k : Fin n, f k (x k) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [Aperanton.ClaySpecCellReflection4D.cellInd_of_eq rfl, mul_one]
      rw [h1]; rfl
    · intro σ _ hσ
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hσ
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [Aperanton.ClaySpecCellReflection4D.cellInd_of_ne (Ne.symm hk), mul_zero]),
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hint : ∀ σ : Fin n → Site4D N, Integrable (fun x : SpacetimeN n ↦
      (∏ k : Fin n,
        (f k (x k) * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) (x k))) *
        ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φs k (σ k) U) : ℝ) : ℂ)) volume := by
    intro σ
    have h := Integrable.fintype_prod (ι := Fin n) (E := Spacetime4) (𝕜 := ℂ)
      (f := fun (k : Fin n) (v : Spacetime4) ↦
        f k v * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) v)
      (μ := fun _ ↦ (volume : Measure Spacetime4))
      (fun k ↦ Aperanton.ClaySpecCellReflection4D.integrable_mul_cellInd N a (f k) (σ k))
    have h' : Integrable (fun x : SpacetimeN n ↦
        ∏ k : Fin n, (f k (x k) * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) (x k)))
        (Measure.pi fun _ : Fin n ↦ (volume : Measure Spacetime4)) := h
    exact h'.mul_const _
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun σ _ ↦ hint σ]
  have hexp : (fun U : Link4D N → G ↦
      ∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.smeared N a (φs k) (f k) U) =
      fun U ↦ ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.cellCoeffR N a (f k) (σ k)) *
          ∏ k : Fin n, φs k (σ k) U := by
    funext U
    unfold Aperanton.ClaySpecSmearedField4D.smeared
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_mul_distrib
  have hsum : ymExpect4D G s β N (fun U ↦ ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.cellCoeffR N a (f k) (σ k)) *
          ∏ k : Fin n, φs k (σ k) U) =
      ∑ σ : Fin n → Site4D N, ymExpect4D G s β N (fun U ↦
        (∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.cellCoeffR N a (f k) (σ k)) *
          ∏ k : Fin n, φs k (σ k) U) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun k _ ↦ hcont k (σ k))
  rw [hexp, hsum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_mul_const, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N,
    Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  exact (integral_fintype_prod_volume_eq_prod
    (fun (k : Fin n) (v : Spacetime4) ↦
      f k v * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) v)).trans
    (Finset.prod_congr rfl fun k _ ↦
      Aperanton.ClaySpecSmearedField4D.cellCoeff_ofReal (hreal k) (σ k))

private lemma smeared_signed_timeRefl
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) {θ : ℝ} (hθ_sq : θ * θ = 1)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = θ * φ x (reflLinkConfig0 U))
    (f : SchwartzMap Spacetime4 ℂ) (U : Link4D N → G) :
    θ * Aperanton.ClaySpecSmearedField4D.smeared N a φ
        (Aperanton.ClaySpecSmearedField4D.reflFn f) U =
      Aperanton.ClaySpecSmearedField4D.smeared N a φ f (reflLinkConfig0 U) := by
  unfold Aperanton.ClaySpecSmearedField4D.smeared
  rw [Finset.mul_sum, ← Equiv.sum_comp cellRefl0Equiv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change θ * (Aperanton.ClaySpecSmearedField4D.cellCoeffR N a
      (Aperanton.ClaySpecSmearedField4D.reflFn f) (cellRefl0 σ) * φ (cellRefl0 σ) U) =
    Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * φ σ (reflLinkConfig0 U)
  rw [Aperanton.ClaySpecSmearedField4D.cellCoeffR_timeRefl ha, cellRefl0_involutive, hcell]
  calc θ * (Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * (θ * φ σ (reflLinkConfig0 U)))
      = (θ * θ) *
          (Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * φ σ (reflLinkConfig0 U)) := by
          ring
    _ = Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * φ σ (reflLinkConfig0 U) := by
          rw [hθ_sq, one_mul]

/-- **Multi-Channel `MCOffDiagOSHyp` from Finite-Torus Osterwalder–Seiler Reflection Positivity
    (`MCD2b-2`, `mcOffDiagOSHyp_of_lattice_cellRefl0`):**
    Discharges all five axioms of `MCOffDiagOSHyp S_mix θ_sign` directly from
    `ymExpect4D_site_reflection_positive` on `(G, s)` along any even-torus continuum schedule
    (`Even (N_lat m)`, e.g. `twoLoopTorusSide_even`). -/
theorem mcOffDiagOSHyp_of_lattice_cellRefl0
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type*}
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_m : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_chan : ι → ℕ → ℕ)
    (hr_zero : ∀ α : ι, Tendsto (fun m : ℕ ↦ (r_chan α m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (α : ι) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_chan α m) x e.1 → U e = V e) →
      φ_m α m x U = φ_m α m x V)
    (hcont : ∀ (α : ι) (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_m α m x))
    (θ_sign : ι → ℝ) (hθ_sq : ∀ α : ι, θ_sign α * θ_sign α = 1)
    (hcell : ∀ (α : ι) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_m α m (cellRefl0 x) U = θ_sign α * φ_m α m x (reflLinkConfig0 U))
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_m (αs i) m) F.1) atTop (𝓝 (S_mix n αs F)))
    (hZero : ∀ (αs : Fin 0 → ι) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0)
    (hShift : ∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagShiftN n a F) = S_mix n αs F)
    (hShell : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖) :
    MCOffDiagOSHyp S_mix θ_sign := by
  have _ := ha_zero
  refine ⟨hθ_sq, hZero, hShift, hShell, ?_⟩
  intro M C c
  have hsum_lim : Tendsto
      (fun m : ℕ ↦ ∑ p : Fin M, ∑ q : Fin M,
        (star (c p) * c q *
          (((∏ i : Fin (C p).1, θ_sign ((C p).2.1 (Fin.rev i)) : ℝ) : ℂ) *
            latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
              ((C p).1 + (C q).1) (fun k ↦ φ_m (mcPairChan (C p) (C q) k) m)
              (timeOrderedOSPairOffDiag (mcToPChain (C p)).toChain
                (mcToPChain (C q)).toChain).1)).re)
      atTop (𝓝 (∑ p : Fin M, ∑ q : Fin M,
        (star (c p) * c q * mcPairVal S_mix θ_sign (C p) (C q)).re)) :=
    tendsto_finsetSum Finset.univ fun p _ ↦
      tendsto_finsetSum Finset.univ fun q _ ↦
        (Complex.continuous_re.tendsto _).comp
          (((hLat_mix ((C p).1 + (C q).1) (mcPairChan (C p) (C q))
            (timeOrderedOSPairOffDiag (mcToPChain (C p)).toChain
              (mcToPChain (C q)).toChain)).const_mul _).const_mul _)
  refine ge_of_tendsto hsum_lim ?_
  have hbds : ∀ p : Fin M, ∃ R_p t_p : ℝ, 0 < R_p ∧ 0 < t_p ∧
      ∀ (i : Fin (C p).1) (v : Spacetime4), (C p).2.2.1 i v ≠ 0 →
        euclidNormSq4 v ≤ R_p ^ 2 ∧ t_p ≤ v 0 :=
    fun p ↦ Aperanton.LatticeChainForm4D.chain_bounds (mcToPChain (C p))
  choose R_p t_p hRp htp hsupp_p using hbds
  let R₁ : ℝ := 1 + ∑ p : Fin M, R_p p
  have hR₁_pos : 0 < R₁ := by
    have hnn : 0 ≤ ∑ p : Fin M, R_p p := Finset.sum_nonneg fun p _ ↦ (hRp p).le
    dsimp [R₁]; linarith
  have hRp_le : ∀ p : Fin M, R_p p ≤ R₁ := fun p ↦ by
    have hs0 := Finset.single_le_sum (f := R_p) (fun q _ ↦ (hRp q).le) (Finset.mem_univ p)
    dsimp [R₁]; linarith
  let t₁ : ℝ := (1 + ∑ p : Fin M, (t_p p)⁻¹)⁻¹
  have ht₁_pos : 0 < t₁ := by
    have hnn : 0 ≤ ∑ p : Fin M, (t_p p)⁻¹ :=
      Finset.sum_nonneg fun p _ ↦ (inv_pos.mpr (htp p)).le
    exact inv_pos.mpr (by linarith)
  have ht₁_le : ∀ p : Fin M, t₁ ≤ t_p p := fun p ↦ by
    have hs0 := Finset.single_le_sum (f := fun q : Fin M ↦ (t_p q)⁻¹)
      (fun q _ ↦ (inv_pos.mpr (htp q)).le) (Finset.mem_univ p)
    have hinv := inv_anti₀ (inv_pos.mpr (htp p)) (by linarith : (t_p p)⁻¹ ≤ 1 + ∑ q, (t_p q)⁻¹)
    rwa [inv_inv] at hinv
  have hev_r : ∀ᶠ m : ℕ in atTop,
      ∀ (p : Fin M) (i : Fin (C p).1),
        (r_chan ((C p).2.1 i) m : ℝ) * a_lat m ≤ t₁ ∧
          (r_chan ((C p).2.1 i) m : ℝ) * a_lat m < 1 := by
    rw [eventually_all]
    intro p
    rw [eventually_all]
    intro i
    exact ((hr_zero ((C p).2.1 i)).eventually (eventually_le_nhds ht₁_pos)).and
      ((hr_zero ((C p).2.1 i)).eventually (eventually_lt_nhds one_pos))
  have hev_IR : ∀ᶠ m : ℕ in atTop, 2 * (R₁ + 1) < (N_lat m : ℝ) * a_lat m :=
    hIR.eventually (eventually_gt_atTop _)
  filter_upwards [hev_r, hev_IR] with m hr_m hIR_m
  let n_half : ℕ := N_lat m / 2
  have hN0 : cube4 (N_lat m) 0 = 2 * n_half :=
    (Nat.two_mul_div_two_of_even (hN_even m)).symm
  have hn_pos : 0 < n_half := by
    rcases Nat.eq_zero_or_pos n_half with h0 | hp
    · exfalso
      have hz : N_lat m = 0 := by
        change cube4 (N_lat m) 0 = 0
        rw [hN0, h0, mul_zero]
      exact (NeZero.ne (N_lat m)) hz
    · exact hp
  have hcast_N : (N_lat m : ℝ) = 2 * (n_half : ℝ) := by
    exact_mod_cast (Nat.two_mul_div_two_of_even (hN_even m)).symm
  let mono_m : Fin M → (Link4D (cube4 (N_lat m)) → G) → ℝ := fun p U ↦
    ∏ i : Fin (C p).1,
      Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m)
        (φ_m ((C p).2.1 i) m) ((C p).2.2.1 i) U
  have hmono_cont : ∀ p : Fin M, Continuous (mono_m p) := fun p ↦
    continuous_finsetProd _ fun i _ ↦
      Aperanton.ClaySpecSmearedField4D.continuous_smeared _ _ _ (hcont _ m) _
  have hmono_supp : ∀ (p : Fin M) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), ¬ isNegHalfLink n_half e → U e = V e) →
      mono_m p U = mono_m p V := by
    intro p U V hUV
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hhigh : R₁ + (r_chan ((C p).2.1 i) m : ℝ) * a_lat m < (n_half : ℝ) * a_lat m := by
      rw [hcast_N] at hIR_m
      linarith [(hr_m p i).2]
    exact Aperanton.ClaySpecSmearedField4D.smeared_congr_of_posHalf hN0 (ha_pos m)
      (φ_m ((C p).2.1 i) m) (r_chan ((C p).2.1 i) m) (hloc ((C p).2.1 i) m) hR₁_pos
      (fun v hv ↦ ((hsupp_p p i v hv).1).trans (pow_le_pow_left₀ (hRp p).le (hRp_le p) 2))
      (fun v hv ↦ (ht₁_le p).trans (hsupp_p p i v hv).2)
      (hr_m p i).1 hhigh U V hUV
  let A_re : (Link4D (cube4 (N_lat m)) → G) → ℝ := fun U ↦ ∑ p : Fin M, (c p).re * mono_m p U
  let A_im : (Link4D (cube4 (N_lat m)) → G) → ℝ := fun U ↦ ∑ p : Fin M, (c p).im * mono_m p U
  have hpos_re := ymExpect4D_site_reflection_positive G hN0 hn_pos hs hs_conj hs_inv (β_lat m)
    (F := A_re)
    (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hmono_cont p))
    (fun U V hUV ↦ Finset.sum_congr rfl fun p _ ↦ by rw [hmono_supp p U V hUV])
  have hpos_im := ymExpect4D_site_reflection_positive G hN0 hn_pos hs hs_conj hs_inv (β_lat m)
    (F := A_im)
    (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hmono_cont p))
    (fun U V hUV ↦ Finset.sum_congr rfl fun p _ ↦ by rw [hmono_supp p U V hUV])
  have hpair_eq : ∀ p q : Fin M,
      ((∏ i : Fin (C p).1, θ_sign ((C p).2.1 (Fin.rev i)) : ℝ) : ℂ) *
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) ((C p).1 + (C q).1)
          (fun k ↦ φ_m (mcPairChan (C p) (C q) k) m)
          (timeOrderedOSPairOffDiag (mcToPChain (C p)).toChain (mcToPChain (C q)).toChain).1 =
      ((ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (fun U ↦ mono_m p (reflLinkConfig0 U) * mono_m q U) : ℝ) : ℂ) := by
    intro p q
    let C₁ := (mcToPChain (C p)).toChain
    let C₂ := (mcToPChain (C q)).toChain
    have hRmax : 0 < max C₁.R C₂.R := lt_of_lt_of_le C₁.hR (le_max_left C₁.R C₂.R)
    have hlms : latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) ((C p).1 + (C q).1)
          (fun k ↦ φ_m (mcPairChan (C p) (C q) k) m)
          (timeOrderedOSPairOffDiag C₁ C₂).1 =
        ((ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦
            (∏ i : Fin (C p).1,
              Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m)
                (φ_m ((C p).2.1 (Fin.rev i)) m)
                (Aperanton.ClaySpecSmearedField4D.reflFn (C₁.f (Fin.rev i))) U) *
            mono_m q U) : ℝ) : ℂ) := by
      have h1 := latticeMixedSchwinger_prod_eq_expect hs (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (C₁.r + C₂.r) (fun k ↦ φ_m (mcPairChan (C p) (C q) k) m)
        (fun k ↦ hcont _ m) (max C₁.R C₂.R) hRmax
        (osPairFactors C₁ C₂) (osPairFactors_bdd C₁ C₂) (osPairFactors_real C₁ C₂)
      refine Eq.trans h1 ?_
      congr 2; funext U
      rw [Fin.prod_univ_add]
      simp only [osPairFactors, mcPairChan]
      congr 1
      · exact Finset.prod_congr rfl fun x _ ↦ congrArg₂ (fun α h ↦
          Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m) (φ_m α m) h U)
          (Fin.append_left (fun i ↦ (C p).2.1 i.rev) (C q).2.1 x)
          (Fin.append_left (fun i ↦ Aperanton.ClaySpecSmearedField4D.reflFn (C₁.f i.rev))
            C₂.f x)
      · exact Finset.prod_congr rfl fun x _ ↦ congrArg₂ (fun α h ↦
          Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m) (φ_m α m) h U)
          (Fin.append_right (fun i ↦ (C p).2.1 i.rev) (C q).2.1 x)
          (Fin.append_right (fun i ↦ Aperanton.ClaySpecSmearedField4D.reflFn (C₁.f i.rev))
            C₂.f x)
    rw [hlms, ← Complex.ofReal_mul,
      ← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m) (cube4 (N_lat m))]
    congr 2; funext U
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    calc (∏ i : Fin (C p).1,
            θ_sign ((C p).2.1 (Fin.rev i)) *
              Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m)
                (φ_m ((C p).2.1 (Fin.rev i)) m)
                (Aperanton.ClaySpecSmearedField4D.reflFn ((C p).2.2.1 (Fin.rev i))) U)
        = ∏ i : Fin (C p).1,
            Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m)
              (φ_m ((C p).2.1 (Fin.rev i)) m) ((C p).2.2.1 (Fin.rev i)) (reflLinkConfig0 U) :=
          Finset.prod_congr rfl fun i _ ↦
            smeared_signed_timeRefl (ha_pos m) _ (hθ_sq _) (hcell _ m) _ U
      _ = mono_m p (reflLinkConfig0 U) :=
          Equiv.prod_comp Fin.revPerm fun i : Fin (C p).1 ↦
            Aperanton.ClaySpecSmearedField4D.smeared (cube4 (N_lat m)) (a_lat m)
              (φ_m ((C p).2.1 i) m) ((C p).2.2.1 i) (reflLinkConfig0 U)
  have hθ_cont : Continuous (reflLinkConfig0 :
      (Link4D (cube4 (N_lat m)) → G) → (Link4D (cube4 (N_lat m)) → G)) :=
    continuous_reflLinkConfig0 G
  have hAre_cont : Continuous (fun U ↦ A_re (reflLinkConfig0 U) * A_re U) :=
    ((continuous_finsetSum _ fun p _ ↦ continuous_const.mul ((hmono_cont p).comp hθ_cont))).mul
      (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hmono_cont p))
  have hAim_cont : Continuous (fun U ↦ A_im (reflLinkConfig0 U) * A_im U) :=
    ((continuous_finsetSum _ fun p _ ↦ continuous_const.mul ((hmono_cont p).comp hθ_cont))).mul
      (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hmono_cont p))
  have htot :
      (∑ p : Fin M, ∑ q : Fin M,
        (star (c p) * c q *
          (((∏ i : Fin (C p).1, θ_sign ((C p).2.1 (Fin.rev i)) : ℝ) : ℂ) *
            latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
              ((C p).1 + (C q).1) (fun k ↦ φ_m (mcPairChan (C p) (C q) k) m)
              (timeOrderedOSPairOffDiag (mcToPChain (C p)).toChain
                (mcToPChain (C q)).toChain).1)).re) =
      ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦ A_re (reflLinkConfig0 U) * A_re U) +
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ A_im (reflLinkConfig0 U) * A_im U) := by
    rw [(Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs (β_lat m) (cube4 (N_lat m))
      hAre_cont hAim_cont).symm]
    let term : Fin M → Fin M → (Link4D (cube4 (N_lat m)) → G) → ℝ := fun p q U ↦
      ((c p).re * (c q).re + (c p).im * (c q).im) * (mono_m p (reflLinkConfig0 U) * mono_m q U)
    have hterm_cont : ∀ p q : Fin M, Continuous (term p q) := fun p q ↦
      continuous_const.mul (((hmono_cont p).comp hθ_cont).mul (hmono_cont q))
    have hexp_sum : (fun U : Link4D (cube4 (N_lat m)) → G ↦
        A_re (reflLinkConfig0 U) * A_re U + A_im (reflLinkConfig0 U) * A_im U) =
        fun U ↦ ∑ p : Fin M, ∑ q : Fin M, term p q U := by
      funext U
      dsimp only [A_re, A_im, term]
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hexp_sum, Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ _
      (fun p _ ↦ continuous_finsetSum _ fun q _ ↦ hterm_cont p q)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ (term p)
      (fun q _ ↦ hterm_cont p q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hpair_eq p q]
    dsimp only [term]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m) (cube4 (N_lat m))]
    set E := ymExpect4D G s (β_lat m) (cube4 (N_lat m))
      (fun U ↦ mono_m p (reflLinkConfig0 U) * mono_m q U)
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [htot]
  exact add_nonneg hpos_re hpos_im

/-- **Uniform `[1/2, 1]` Schwartz-Ball Closed-Loop Rescaling (`MCD2c`,
    `loopPoly_schwartz_ball_rescaling`):**
    Given uniform `(q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))` seminorm continuity,
    vacuum orthogonality, and non-triviality `hLoopPoly_excited` on every active
    `p : ClosedLoopPoly4D`, constructs `m`-independent positive scalars `α_loop p > 0` via
    `schwartz_ball_rescaling_pin` satisfying both `hLoopPoly_norm_upper` (`≤ 1`) and
    `hLoopPoly_norm_lower` (`≥ 1 / 2`) across all `p : ClosedLoopPoly4D`. -/
theorem loopPoly_schwartz_ball_rescaling
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R_rep : ContUnitaryRep G d)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (hΩ : ‖Ω‖ = 1) (q_norm : ℕ)
    (ch_loop : ClosedLoopPoly4D → (SchwartzMap Spacetime4 ℂ →L[ℂ] H))
    (h_orth : ∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ), ⟪Ω, ch_loop p f⟫_ℂ = 0)
    (h_bound : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
      ∃ C_up : ℝ, 0 < C_up ∧ ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖ch_loop p f‖ ≤ C_up *
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f)
    (h_excited : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
      ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧ ch_loop p f₀ ≠ 0) :
    ∃ α_loop : ClosedLoopPoly4D → ℝ,
      (∀ p : ClosedLoopPoly4D, 0 < α_loop p) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖(α_loop p • ch_loop p) f - ⟪Ω, (α_loop p • ch_loop p) f⟫_ℂ • Ω‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω, (α_loop p • ch_loop p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖(α_loop p • ch_loop p) f‖) := by
  classical
  have hex_all : ∀ p : ClosedLoopPoly4D, ∃ α : ℝ, 0 < α ∧
      (IsNontrivialClosedLoopPoly4D R_rep p →
        (∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖(α • ch_loop p) f - ⟪Ω, (α • ch_loop p) f⟫_ℂ • Ω‖ ≤ 1) ∧
        (∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω, (α • ch_loop p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖(α • ch_loop p) f‖)) := by
    intro p
    by_cases hp : IsNontrivialClosedLoopPoly4D R_rep p
    · obtain ⟨α, hα_pos, hup, hlo⟩ := schwartz_ball_rescaling_pin Ω hΩ
        (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))
        (ch_loop p) (h_orth p) (h_bound p hp) (h_excited p hp)
      exact ⟨α, hα_pos, fun _ ↦ ⟨hup, hlo⟩⟩
    · exact ⟨1, one_pos, fun h ↦ (hp h).elim⟩
  choose α_loop hα_pos hα_spec using hex_all
  exact ⟨α_loop, hα_pos, fun p hp ↦ (hα_spec p hp).1, fun p hp ↦ (hα_spec p hp).2⟩

end CantorOSAndBallRescaling

/-!
## Section 3 (`MCD3`): Forward-Tube Identity Principle and Unconditional Algebraic, Parity,
Anomaly, `T_{00} ≠ 0`, and Radial Asymptotic-Freedom Discharges
-/

section ContinuumDischarges

open Aperanton.OffDiagL1 (mem_shellS)
open Aperanton.L1Translates (trS)
open Aperanton.OSRealTime (osVacuumC osSemigroupC OSHilbertC)
open Aperanton.MellinGap (eucl)
open Aperanton.OffDiagGapMesh (osHasMassGap_of_mesh)

private lemma cumSpacetime_time_mono (m : ℕ) (τ : Fin m → ℝ) (y : Fin m → Fin 4 → ℝ)
    {τ_min : ℝ} (hτ_le : ∀ j : Fin m, τ_min ≤ τ j) (hτ_pos : 0 < τ_min)
    {a b : ℕ} (hab : a < b) (hb : b < m + 1) :
    τ_min ≤ cumSpacetime m τ y ⟨b, hb⟩ 0 - cumSpacetime m τ y ⟨a, Nat.lt_trans hab hb⟩ 0 := by
  obtain ⟨d, hd_pos, rfl⟩ : ∃ d : ℕ, 0 < d ∧ b = a + d := ⟨b - a, Nat.sub_pos_of_lt hab, by omega⟩
  induction d with
  | zero => exact (Nat.lt_irrefl 0 hd_pos).elim
  | succ d ih =>
    have had_lt : a + d < m := by omega
    have hstep := cumSpacetime_diff m τ y ⟨a + d, had_lt⟩ 0
    simp only [↓reduceIte] at hstep
    have hge_step : τ_min ≤
        cumSpacetime m τ y ⟨a + (d + 1), hb⟩ 0 -
          cumSpacetime m τ y ⟨a + d, Nat.lt_succ_of_lt had_lt⟩ 0 := by
      have h1 : (⟨a + d, had_lt⟩ : Fin m).succ = ⟨a + (d + 1), hb⟩ := Fin.ext (by simp; omega)
      have h2 : (⟨a + d, had_lt⟩ : Fin m).castSucc =
          ⟨a + d, Nat.lt_succ_of_lt had_lt⟩ := Fin.ext rfl
      rw [← h1, ← h2, hstep]
      exact hτ_le ⟨a + d, had_lt⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · simpa using hge_step
    · have hprev := ih hd' (by omega) (Nat.lt_succ_of_lt had_lt)
      linarith

/-- Every `F : OffDiagSchwartzSubmodule (m + 1)` supported at uniform time gap `0 < τ₀` pairs
    Bochner-integrably against any forward-tube holomorphic function `T (wickDiff m x)`. -/
private lemma integrable_offDiag_mul_wick_of_gap {m : ℕ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (F : OffDiagSchwartzSubmodule (m + 1))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hgap_ord : ∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 →
      ∀ j : Fin m, τ₀ ≤ x j.succ 0 - x j.castSucc 0) :
    Integrable (fun x : SpacetimeN (m + 1) ↦ F.1 x * T (wickDiff m x)) volume := by
  obtain ⟨_, R_f, _, _, hsupp_f⟩ := F.2
  let K_box : Set (SpacetimeN (m + 1)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : Spacetime4) R_f
  have hK_cpt : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R_f
  let C_ord : Set (SpacetimeN (m + 1)) :=
    ⋂ j : Fin m, {z : SpacetimeN (m + 1) | τ₀ ≤ z j.succ 0 - z j.castSucc 0}
  have hC_closed : IsClosed C_ord := isClosed_iInter fun j ↦
    isClosed_le continuous_const (by fun_prop)
  let K_tot : Set (SpacetimeN (m + 1)) := K_box ∩ C_ord
  have hK_tot_cpt : IsCompact K_tot := hK_cpt.inter_right hC_closed
  have hsupp_in_K : ∀ x : SpacetimeN (m + 1), x ∉ K_tot → F.1 x = 0 := by
    intro x hx_not
    by_contra hne0
    apply hx_not
    refine ⟨fun b _ ↦ ?_, Set.mem_iInter.mpr fun j ↦ hgap_ord x hne0 j⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := (hsupp_f x hne0).1 b
    have hnorm_le : ‖x b‖ ^ 2 ≤ euclidNormSq4 (x b) := by
      obtain ⟨μ, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun ν : Fin 4 ↦ |x b ν|)
      have hpi : ‖x b‖ = |x b μ| := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun ν ↦ ?_)
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x b) μ)
        rw [Real.norm_eq_abs, ← hmax]
        exact Finset.le_sup' (fun κ : Fin 4 ↦ |x b κ|) (Finset.mem_univ ν)
      rw [hpi, sq_abs]
      exact Finset.single_le_sum (f := fun ν : Fin 4 ↦ (x b ν) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
    nlinarith [norm_nonneg (x b)]
  have hdiff_c : Continuous (wickDiff m) := continuous_wickDiff m
  let U_ord : Set (SpacetimeN (m + 1)) :=
    ⋂ j : Fin m, {z : SpacetimeN (m + 1) | 0 < z j.succ 0 - z j.castSucc 0}
  have hU_op : IsOpen U_ord := isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (by fun_prop)
  have hmaps : Set.MapsTo (wickDiff m) U_ord (ForwardTubeSet m) := fun z hz ↦
    wickDiff_mem_forwardTubeSet fun j ↦ Set.mem_iInter.mp hz j
  have hcont_K : ContinuousOn (fun x : SpacetimeN (m + 1) ↦ F.1 x * T (wickDiff m x)) K_tot := by
    intro x hx
    have hx_U : x ∈ U_ord := Set.mem_iInter.mpr fun j ↦
      lt_of_lt_of_le hτ₀ (Set.mem_iInter.mp hx.2 j)
    exact (F.1.continuous.continuousAt.mul
      ((hT_holo.continuousOn.comp hdiff_c.continuousOn hmaps).continuousAt
        (hU_op.mem_nhds hx_U))).continuousWithinAt
  exact (hcont_K.integrableOn_compact hK_tot_cpt).integrable_of_ae_notMem_eq_zero
    (Eventually.of_forall fun x hx ↦ by rw [hsupp_in_K x hx, zero_mul])

/-- **Forward-Tube Identity Bridge from Uniformly Time-Ordered Wick Integrals (`MCD3a`,
    `eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero`):**
    Any `H : (Fin m → Fin 4 → ℂ) → ℂ` holomorphic on `ForwardTubeSet m` whose pairing
    `∫ F.1(x) * H(wickDiff m x) dx` vanishes on all uniformly time-gapped
    `F : OffDiagSchwartzSubmodule (m + 1)` vanishes identically on all of `ForwardTubeSet m`. -/
theorem eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero {m : ℕ}
    {H : (Fin m → Fin 4 → ℂ) → ℂ}
    (hH_holo : DifferentiableOn ℂ H (ForwardTubeSet m))
    (hH_int : ∀ (F : OffDiagSchwartzSubmodule (m + 1)) {τ₀ : ℝ}, 0 < τ₀ →
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, τ₀ ≤ x j.succ 0 - x j.castSucc 0) →
      (∫ x : SpacetimeN (m + 1), F.1 x * H (wickDiff m x)) = 0) :
    ∀ ζ ∈ ForwardTubeSet m, H ζ = 0 := by
  refine eq_zero_on_forwardTubeSet_of_wick_zero
    (fun j₀ μ₀ ζ₀ hζ₀ ↦ tubeFn_coord_differentiableAt_of_differentiableOn hH_holo j₀ μ₀ ζ₀ hζ₀) ?_
  intro τ y hτ
  let x₀ : SpacetimeN (m + 1) := cumSpacetime m τ y
  let τ_min : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image τ))
    (Finset.insert_nonempty 1 (Finset.univ.image τ)) id
  have hτ_min_pos : 0 < τ_min := by
    dsimp [τ_min]; rw [Finset.lt_inf'_iff]; intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact one_pos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact hτ j
  have hτ_le : ∀ j : Fin m, τ_min ≤ τ j := fun j ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ j)))
  have hx₀_sep : ∀ i j : Fin (m + 1), i ≠ j → τ_min ^ 2 ≤ euclidNormSq4 (x₀ i - x₀ j) := by
    intro i j hij
    have h0_le : (x₀ i 0 - x₀ j 0) ^ 2 ≤ euclidNormSq4 (x₀ i - x₀ j) := by
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x₀ i 1 - x₀ j 1), sq_nonneg (x₀ i 2 - x₀ j 2),
        sq_nonneg (x₀ i 3 - x₀ j 3)]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hm := cumSpacetime_time_mono m τ y hτ_le hτ_min_pos hlt j.2
      have hsq : τ_min ^ 2 ≤ (x₀ i 0 - x₀ j 0) ^ 2 := by nlinarith
      exact hsq.trans h0_le
    · have hm := cumSpacetime_time_mono m τ y hτ_le hτ_min_pos hgt i.2
      have hsq : τ_min ^ 2 ≤ (x₀ i 0 - x₀ j 0) ^ 2 := by nlinarith
      exact hsq.trans h0_le
  have hwick_cont_at : ContinuousAt (fun x : SpacetimeN (m + 1) ↦ H (wickDiff m x)) x₀ := by
    have hdiff_cont : Continuous (wickDiff m) := continuous_wickDiff m
    let U_ord : Set (SpacetimeN (m + 1)) :=
      ⋂ j : Fin m, {x : SpacetimeN (m + 1) | 0 < x j.succ 0 - x j.castSucc 0}
    have hU_open : IsOpen U_ord := isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (by fun_prop)
    have hx₀_mem : x₀ ∈ U_ord := Set.mem_iInter.mpr fun j ↦ by
      change 0 < x₀ j.succ 0 - x₀ j.castSucc 0
      have hd := cumSpacetime_diff m τ y j 0
      simp only [↓reduceIte] at hd; dsimp [x₀]; linarith [hτ j, hd]
    have hmaps : Set.MapsTo (wickDiff m) U_ord (ForwardTubeSet m) := fun x hx ↦
      wickDiff_mem_forwardTubeSet fun j ↦ Set.mem_iInter.mp hx j
    exact (hH_holo.continuousOn.comp hdiff_cont.continuousOn hmaps).continuousAt
      (hU_open.mem_nhds hx₀_mem)
  obtain ⟨N₀, hN₀⟩ := exists_pow_half_le (by positivity : 0 < τ_min / 4)
  have hgn_gap : ∀ {n : ℕ}, N₀ ≤ n →
      let gn := trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))
      gn ∈ OffDiagSchwartzSubmodule (m + 1) ∧
      ∀ x : SpacetimeN (m + 1), gn x ≠ 0 →
        ∀ j : Fin m, τ_min / 2 ≤ x j.succ 0 - x j.castSucc 0 := by
    intro n hn gn
    have hpow_τ : 4 * (1 / 2 : ℝ) ^ n ≤ τ_min := by
      have hle := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN₀
      linarith
    refine ⟨(mem_shellS.mp (mem_shellS_of_near hτ_min_pos (pow_half_pos n) hpow_τ hx₀_sep
      (fun x hx k ↦ near_of_trS_prodBump_ne_zero (pow_half_pos n) hx k))).1, fun x hx j ↦ ?_⟩
    have ha := near_of_trS_prodBump_ne_zero (pow_half_pos n) hx j.succ
    have hb := near_of_trS_prodBump_ne_zero (pow_half_pos n) hx j.castSucc
    have ha0 : (x j.succ 0 - x₀ j.succ 0) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [euclidNormSq4_eq] at ha; simp only [Pi.sub_apply] at ha
      nlinarith [sq_nonneg (x j.succ 1 - x₀ j.succ 1),
        sq_nonneg (x j.succ 2 - x₀ j.succ 2), sq_nonneg (x j.succ 3 - x₀ j.succ 3)]
    have hb0 : (x j.castSucc 0 - x₀ j.castSucc 0) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [euclidNormSq4_eq] at hb; simp only [Pi.sub_apply] at hb
      nlinarith [sq_nonneg (x j.castSucc 1 - x₀ j.castSucc 1),
        sq_nonneg (x j.castSucc 2 - x₀ j.castSucc 2),
        sq_nonneg (x j.castSucc 3 - x₀ j.castSucc 3)]
    have ha_abs : |x j.succ 0 - x₀ j.succ 0| ≤ (1 / 2 : ℝ) ^ n :=
      abs_le_of_sq_le_sq ha0 (pow_half_pos n).le
    have hb_abs : |x j.castSucc 0 - x₀ j.castSucc 0| ≤ (1 / 2 : ℝ) ^ n :=
      abs_le_of_sq_le_sq hb0 (pow_half_pos n).le
    have hd := cumSpacetime_diff m τ y j 0
    simp only [↓reduceIte] at hd
    linarith [abs_le.mp ha_abs, abs_le.mp hb_abs, hτ_le j]
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ x : SpacetimeN (m + 1),
        trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)) x * H (wickDiff m x))
      atTop (𝓝 (H (wickDiff m x₀))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp hwick_cont_at (δ / 2) (half_pos hδ)
    obtain ⟨N₁, hN₁⟩ := exists_pow_half_le (half_pos hr_b)
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    let gn := trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))
    obtain ⟨hmem_gn, hgap_gn⟩ := hgn_gap ((le_max_left N₀ N₁).trans hn)
    have hgn_int1 : ∫ x : SpacetimeN (m + 1), gn x = 1 :=
      (integral_sub_right_eq_self
        (fun x ↦ prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1) x) x₀).trans
        (integral_prodBump _ _ (m + 1))
    have hgn_norm1 : ∫ x : SpacetimeN (m + 1), ‖gn x‖ = 1 :=
      (integral_sub_right_eq_self
        (fun x ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1) x‖) x₀).trans
        (integral_norm_prodBump _ _ (m + 1))
    have hpow_rb : (1 / 2 : ℝ) ^ n < r_b := by
      have hle := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((le_max_right N₀ N₁).trans hn)).trans hN₁
      linarith
    have hint_gnH : Integrable (fun x : SpacetimeN (m + 1) ↦ gn x * H (wickDiff m x)) volume :=
      integrable_offDiag_mul_wick_of_gap hH_holo ⟨gn, hmem_gn⟩ (half_pos hτ_min_pos) hgap_gn
    have hint_gnC : Integrable (fun x : SpacetimeN (m + 1) ↦ gn x * H (wickDiff m x₀)) volume :=
      gn.integrable.mul_const _
    have hc_int : (∫ x : SpacetimeN (m + 1), gn x * H (wickDiff m x₀)) = H (wickDiff m x₀) := by
      rw [integral_mul_const, hgn_int1, one_mul]
    rw [dist_eq_norm, ← hc_int, ← integral_sub hint_gnH hint_gnC]
    have hpt_bd : ∀ x : SpacetimeN (m + 1),
        ‖gn x * H (wickDiff m x) - gn x * H (wickDiff m x₀)‖ ≤ ‖gn x‖ * (δ / 2) := by
      intro x
      rw [← mul_sub, norm_mul]
      by_cases hx : ‖x - x₀‖ ≤ (1 / 2 : ℝ) ^ n
      · have hd : dist x x₀ < r_b := by rw [dist_eq_norm]; linarith
        have hlt : ‖H (wickDiff m x) - H (wickDiff m x₀)‖ < δ / 2 := by
          simpa [dist_eq_norm] using hball hd
        exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
      · have hgn0 : gn x = 0 := prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hx)
        simp only [hgn0, norm_zero, zero_mul, le_refl]
    have hle_int := norm_integral_le_of_norm_le
      ((gn.integrable (μ := volume)).norm.mul_const (δ / 2)) (Eventually.of_forall hpt_bd)
    rw [integral_mul_const, hgn_norm1, one_mul] at hle_int
    linarith
  have hev0 : ∀ᶠ n : ℕ in atTop,
      (∫ x : SpacetimeN (m + 1),
        trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)) x * H (wickDiff m x)) = 0 := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨hmem_gn, hgap_gn⟩ := hgn_gap hn
    exact hH_int ⟨_, hmem_gn⟩ (half_pos hτ_min_pos) hgap_gn
  have hzero_x₀ : H (wickDiff m x₀) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  rwa [wickDiff_cumSpacetime m τ y] at hzero_x₀

/-- Two vectors in `jw1.H_full` having equal inner products against every `jw1.mixedState r αs F`
    are equal (`ext_of_mixedState_inner_eq`). -/
theorem ext_of_mixedState_inner_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {u v : jw1.H_full}
    (h : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ),
      ⟪jw1.mixedState r αs F, u⟫_ℂ = ⟪jw1.mixedState r αs F, v⟫_ℂ) :
    u = v := by
  have hcont : Continuous (fun ψ : jw1.H_full ↦ ⟪ψ, u - v⟫_ℂ) :=
    continuous_id.inner continuous_const
  have hspan : ∀ ψ ∈ Submodule.span ℂ
      (⋃ (n : ℕ) (αs : Fin n → jw1.ChannelIdx), Set.range (jw1.mixedState n αs)),
      ⟪ψ, u - v⟫_ℂ = 0 := fun ψ hψ ↦
    Submodule.span_induction (p := fun w _ ↦ ⟪w, u - v⟫_ℂ = 0)
      (fun w hw ↦ by
        rcases Set.mem_iUnion.mp hw with ⟨r, hw'⟩
        rcases Set.mem_iUnion.mp hw' with ⟨αs, F, rfl⟩
        rw [inner_sub_right, h r αs F, sub_self])
      (inner_zero_left _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hψ
  have hall : ∀ ψ : jw1.H_full, ⟪ψ, u - v⟫_ℂ = 0 := fun ψ ↦
    (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hspan
      (jw1.hMixedState_dense ψ)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (u - v)))

/-- Two vectors in `mcGNSHilbert W_mix hpos_W` having equal inner products against every
    `mcGNSState W_mix hpos_W r αs F` are equal. -/
theorem ext_of_mcGNSState_inner_eq {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos_W : MCBorchersPosDef W_mix)
    {u v : mcGNSHilbert W_mix hpos_W}
    (h : ∀ (r : ℕ) (αs : Fin r → ι) (F : SchwartzMap (SpacetimeN r) ℂ),
      ⟪mcGNSState W_mix hpos_W r αs F, u⟫_ℂ = ⟪mcGNSState W_mix hpos_W r αs F, v⟫_ℂ) :
    u = v := by
  have hcont : Continuous (fun ψ : mcGNSHilbert W_mix hpos_W ↦ ⟪ψ, u - v⟫_ℂ) :=
    continuous_id.inner continuous_const
  have hspan : ∀ ψ ∈ Submodule.span ℂ
      (⋃ (n : ℕ) (αs : Fin n → ι), Set.range (mcGNSState W_mix hpos_W n αs)),
      ⟪ψ, u - v⟫_ℂ = 0 := fun ψ hψ ↦
    Submodule.span_induction (p := fun w _ ↦ ⟪w, u - v⟫_ℂ = 0)
      (fun w hw ↦ by
        rcases Set.mem_iUnion.mp hw with ⟨r, hw'⟩
        rcases Set.mem_iUnion.mp hw' with ⟨αs, F, rfl⟩
        rw [inner_sub_right, h r αs F, sub_self])
      (inner_zero_left _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hψ
  have hall : ∀ ψ : mcGNSHilbert W_mix hpos_W, ⟪ψ, u - v⟫_ℂ = 0 := fun ψ ↦
    (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hspan
      (mcGNSState_dense W_mix hpos_W ψ)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (u - v)))

/-- **Unconditional Curvature-Tensor Algebraic Symmetries (`MCD3c`,
    `curvQuad_channelState_symmetries_of_renorm`):**
    Discharges `hCurvQuad_antisymm_left`, `hCurvQuad_antisymm_right`, and `hCurvQuad_pair_symm`
    on `mcGNSChannelState` directly from `latticeCurvQuadRaw_gauge_inv_and_symm` and
    `eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero` whenever `renorm` respects the algebraic
    index symmetries of `Tr(F_{ij} F_{kl})`. -/
theorem curvQuad_channelState_symmetries_of_renorm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      P.Z_curvQuad j i k l m = P.Z_curvQuad i j k l m ∧
      P.Z_curvQuad i j l k m = P.Z_curvQuad i j k l m ∧
      P.Z_curvQuad k l i j m = P.Z_curvQuad i j k l m)
    (hMix_zero : ∀ i j k l m a b c d', P.curvQuadMix i j k l m a b c d' = 0)
    (hTr_zero : ∀ i j k l m, P.c_curvQuad_trace i j k l m = 0)
    (hSub_zero : ∀ i j k l m, P.c_curvQuad_sub i j k l m = 0)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (hWickPhase_inr_norm : ∀ s, ‖wickPhase_inr s‖ = 1)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad j i k l)) = -ch (embedTag4D (.curvQuad i j k l))) ∧
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad i j l k)) = -ch (embedTag4D (.curvQuad i j k l))) ∧
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad k l i j)) = ch (embedTag4D (.curvQuad i j k l))) := by
  intro ch
  have _ := hWickPhase_inr_norm
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
  have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
  have hsign_trans : ∀ (α₁ α₂ : CurvatureChannelTag4D) (s_gn : ℝ),
      tagWickPhase α₁ = tagWickPhase α₂ →
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D α₁) m x U =
          s_gn * latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D α₂) m x U) →
      ch (embedTag4D α₁) = (s_gn : ℂ) • ch (embedTag4D α₂) := by
    intro α₁ α₂ s_gn hwick_eq hobs_eq
    ext f
    refine ext_of_mcGNSState_inner_eq W_mix hpos_W fun r βs F ↦ ?_
    let f1 : SchwartzMap (SpacetimeN 1) ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
    change ⟪mcGNSState W_mix hpos_W r βs F, mcGNSState W_mix hpos_W 1 ![embedTag4D α₁] f1⟫_ℂ =
      ⟪mcGNSState W_mix hpos_W r βs F,
        (s_gn : ℂ) • mcGNSState W_mix hpos_W 1 ![embedTag4D α₂] f1⟫_ℂ
    rw [inner_smul_right, mcGNSState_inner_general, mcGNSState_inner_general]
    let ξ₁ : Fin (r + 1) → FullChannelIdx4D :=
      Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₁]
    let ξ₂ : Fin (r + 1) → FullChannelIdx4D :=
      Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₂]
    have hS_rel : ∀ G_s : OffDiagSchwartzSubmodule (r + 1),
        S_mix (r + 1) ξ₁ G_s = (s_gn : ℂ) * S_mix (r + 1) ξ₂ G_s := by
      intro G_s
      have hlat : ∀ m : ℕ,
          latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
            (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ a) m) G_s.1 =
          (s_gn : ℂ) *
            latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
              (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ a) m) G_s.1 := by
        intro m
        rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hcorr : latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
              (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ a) m) x =
            s_gn * latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
              (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ a) m) x := by
          unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
          rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq (β_lat m)
            (cube4 (N_lat m))]
          congr 1; funext U
          rw [Fin.prod_univ_succAbove _ (Fin.last r), Fin.prod_univ_succAbove _ (Fin.last r)]
          have hlast₁ : ξ₁ (Fin.last r) = embedTag4D α₁ :=
            Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₁] 0
          have hlast₂ : ξ₂ (Fin.last r) = embedTag4D α₂ :=
            Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₂] 0
          have hinit : ∀ a : Fin r, ξ₁ ((Fin.last r).succAbove a) =
              ξ₂ ((Fin.last r).succAbove a) := fun a ↦ by
            have hcast : (Fin.last r).succAbove a = Fin.castAdd 1 a := by
              ext; simp [Fin.succAbove, Fin.lt_def]
            rw [hcast]; simp [ξ₁, ξ₂]
          simp only [hlast₁, hlast₂, hobs_eq, hinit]
          ring
        dsimp only
        rw [hcorr, Complex.ofReal_mul]; ring
      exact tendsto_nhds_unique (hLat_mix (r + 1) ξ₁ G_s)
        (((hLat_mix (r + 1) ξ₂ G_s).const_mul (s_gn : ℂ)).congr fun m ↦ (hlat m).symm)
    have hwick_prod : (∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ₁ a)) =
        ∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ₂ a) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      refine Fin.addCases (fun _ ↦ by simp only [ξ₁, ξ₂, Fin.append_left]) (fun b ↦ ?_) a
      fin_cases b
      simp [ξ₁, ξ₂, fullWickPhase4D_tag, hwick_eq]
    have htube_eq : ∀ ζ ∈ ForwardTubeSet r,
        tubeFn_mixed r ξ₁ ζ = (s_gn : ℂ) * tubeFn_mixed r ξ₂ ζ := by
      intro ζ hζ
      suffices hz : (fun w ↦ tubeFn_mixed r ξ₁ w - (s_gn : ℂ) * tubeFn_mixed r ξ₂ w) ζ = 0 from
        sub_eq_zero.mp hz
      have hH : DifferentiableOn ℂ
          (fun w ↦ tubeFn_mixed r ξ₁ w - (s_gn : ℂ) * tubeFn_mixed r ξ₂ w) (ForwardTubeSet r) :=
        (hHolo r ξ₁).sub ((hHolo r ξ₂).const_mul _)
      refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero hH
        (fun G_s {τ₀} hτ₀ hgap ↦ ?_) ζ hζ
      have hord : ∀ x : SpacetimeN (r + 1), G_s.1 x ≠ 0 →
          ∀ j : Fin r, 0 < x j.succ 0 - x j.castSucc 0 :=
        fun x hx j ↦ lt_of_lt_of_le hτ₀ (hgap x hx j)
      have hb₁ := hBridge r ξ₁ G_s hord
      have hb₂ := hBridge r ξ₂ G_s hord
      have hint₁ := integrable_offDiag_mul_wick_of_gap (hHolo r ξ₁) G_s hτ₀ hgap
      have hint₂ := (integrable_offDiag_mul_wick_of_gap (hHolo r ξ₂) G_s hτ₀ hgap).const_mul
        (s_gn : ℂ)
      have hpt : ∀ x : SpacetimeN (r + 1),
          G_s.1 x * (tubeFn_mixed r ξ₁ (wickDiff r x) - (s_gn : ℂ) *
            tubeFn_mixed r ξ₂ (wickDiff r x)) =
          G_s.1 x * tubeFn_mixed r ξ₁ (wickDiff r x) -
            (s_gn : ℂ) * (G_s.1 x * tubeFn_mixed r ξ₂ (wickDiff r x)) := fun _ ↦ by ring
      simp_rw [hpt]
      rw [integral_sub hint₁ hint₂, integral_const_mul, ← hb₁, ← hb₂, hS_rel G_s, hwick_prod]
      ring
    have ht₁ := hbdry r ξ₁ timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzStarRevProd r 1 F f1)
    have ht₂ := (hbdry r ξ₂ timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzStarRevProd r 1 F f1)).const_mul (s_gn : ℂ)
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN (r + 1),
          (schwartzStarRevProd r 1 F f1) x *
            tubeFn_mixed r ξ₁ (minkowskiTubeDiff r timeAxisEta ε x)) =
        (s_gn : ℂ) * (∫ x : SpacetimeN (r + 1),
          (schwartzStarRevProd r 1 F f1) x *
            tubeFn_mixed r ξ₂ (minkowskiTubeDiff r timeAxisEta ε x)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [htube_eq _ (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j)]
      ring
    exact tendsto_nhds_unique (ht₁.congr' hev) ht₂
  have hobs_simp : ∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U =
        P.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U := by
    intro i j k l m x U
    change P.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
      (∑ a, ∑ b, ∑ c, ∑ d', P.curvQuadMix i j k l m a b c d' *
        latticeCurvQuadRaw C.rep a b c d' x U) +
      P.c_curvQuad_trace i j k l m * φ_0pp m x U - P.c_curvQuad_sub i j k l m = _
    simp [hMix_zero, hTr_zero, hSub_zero]
  refine ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩
  · have h := hsign_trans (.curvQuad j i k l) (.curvQuad i j k l) (-1)
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by
        rw [hobs_simp, hobs_simp, (hZ_symm i j k l m).1,
          (latticeCurvQuadRaw_gauge_inv_and_symm C.rep i j k l x (fun _ ↦ 1) U).2.1]
        ring)
    simpa using h
  · have h := hsign_trans (.curvQuad i j l k) (.curvQuad i j k l) (-1)
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by
        rw [hobs_simp, hobs_simp, (hZ_symm i j k l m).2.1,
          (latticeCurvQuadRaw_gauge_inv_and_symm C.rep i j k l x (fun _ ↦ 1) U).2.2.1]
        ring)
    simpa using h
  · have h := hsign_trans (.curvQuad k l i j) (.curvQuad i j k l) 1
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by
        rw [hobs_simp, hobs_simp, (hZ_symm i j k l m).2.2,
          (latticeCurvQuadRaw_gauge_inv_and_symm C.rep i j k l x (fun _ ↦ 1) U).2.2.2, one_mul])
    simpa using h

/-- **Continuum Wightman Stress Symmetry from Lattice Origin
    (`MCD3d`, `wightman_stress_symm_of_lattice_origin`):**
    Swapping `.stress2pp μ ν` with `.stress2pp ν μ` at any slot `i₀ : Fin n` leaves
    `boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n` unchanged, proved directly from finite
    lattice `plaqStressTensorFieldCov_symm` and
    `eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero`. -/
theorem wightman_stress_symm_of_lattice_origin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D)
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (n : ℕ) (ξ : Fin n → FullChannelIdx4D) (i₀ : Fin n) (μ ν : Fin 4) :
    boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n
        (Function.update ξ i₀ (embedTag4D (.stress2pp μ ν))) =
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n
        (Function.update ξ i₀ (embedTag4D (.stress2pp ν μ))) := by
  rcases n with _ | m
  · exact i₀.elim0
  · let ξ₁ := Function.update ξ i₀ (embedTag4D (.stress2pp μ ν))
    let ξ₂ := Function.update ξ i₀ (embedTag4D (.stress2pp ν μ))
    have hobs_symm : ∀ k : ℕ,
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k =
          latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp ν μ)) k := by
      intro k
      funext x U
      change (if μ = ν then P.Z_2pp_diag k else P.Z_2pp_off k) *
            plaqStressTensorFieldCov C.wilsonPlaq μ ν x U +
          (if μ = ν then (1 / 4 : ℝ) * (P.Z_trace_mix k * φ_0pp k x U - P.c_trace_sub k)
            else 0) =
        (if ν = μ then P.Z_2pp_diag k else P.Z_2pp_off k) *
            plaqStressTensorFieldCov C.wilsonPlaq ν μ x U +
          (if ν = μ then (1 / 4 : ℝ) * (P.Z_trace_mix k * φ_0pp k x U - P.c_trace_sub k)
            else 0)
      rw [plaqStressTensorFieldCov_symm C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν x U]
      by_cases h : μ = ν
      · subst h; rfl
      · have h' : ν ≠ μ := Ne.symm h
        simp [h, h']
    have hS_eq : ∀ G_s : OffDiagSchwartzSubmodule (m + 1),
        S_mix (m + 1) ξ₁ G_s = S_mix (m + 1) ξ₂ G_s := by
      intro G_s
      have hlat : ∀ k : ℕ,
          (fun r : Fin (m + 1) ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ r) k) =
          (fun r : Fin (m + 1) ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ r) k) := by
        intro k
        funext r
        by_cases hr : r = i₀
        · subst hr
          simpa [ξ₁, ξ₂] using hobs_symm k
        · simp [ξ₁, ξ₂, hr]
      exact tendsto_nhds_unique (hLat_mix (m + 1) ξ₁ G_s)
        ((hLat_mix (m + 1) ξ₂ G_s).congr fun k ↦ by rw [hlat k])
    have hwick_eq : (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (ξ₁ r)) =
        ∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (ξ₂ r) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r = i₀
      · subst hr
        simp only [ξ₁, ξ₂, Function.update_self, fullWickPhase4D_tag, tagWickPhase]
        ring
      · simp [ξ₁, ξ₂, hr]
    have htube_eq : ∀ ζ ∈ ForwardTubeSet m, tubeFn_mixed m ξ₁ ζ = tubeFn_mixed m ξ₂ ζ := by
      intro ζ hζ
      suffices hz : (fun w ↦ tubeFn_mixed m ξ₁ w - tubeFn_mixed m ξ₂ w) ζ = 0 from
        sub_eq_zero.mp hz
      have hH : DifferentiableOn ℂ (fun w ↦ tubeFn_mixed m ξ₁ w - tubeFn_mixed m ξ₂ w)
          (ForwardTubeSet m) := (hHolo m ξ₁).sub (hHolo m ξ₂)
      refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero hH
        (fun G_s {τ₀} hτ₀ hgap ↦ ?_) ζ hζ
      have hord : ∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 →
          ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 :=
        fun x hx j ↦ lt_of_lt_of_le hτ₀ (hgap x hx j)
      have hint₁ := integrable_offDiag_mul_wick_of_gap (hHolo m ξ₁) G_s hτ₀ hgap
      have hint₂ := integrable_offDiag_mul_wick_of_gap (hHolo m ξ₂) G_s hτ₀ hgap
      have hpt : ∀ x : SpacetimeN (m + 1),
          G_s.1 x * (tubeFn_mixed m ξ₁ (wickDiff m x) - tubeFn_mixed m ξ₂ (wickDiff m x)) =
          G_s.1 x * tubeFn_mixed m ξ₁ (wickDiff m x) -
            G_s.1 x * tubeFn_mixed m ξ₂ (wickDiff m x) := fun _ ↦ mul_sub _ _ _
      simp_rw [hpt]
      rw [integral_sub hint₁ hint₂, ← hBridge m ξ₁ G_s hord, ← hBridge m ξ₂ G_s hord,
        hS_eq G_s, hwick_eq, sub_self]
    have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
    ext F
    have ht₁ := hbdry m ξ₁ timeAxisEta timeAxisEta_mem_forwardCone4D F
    have ht₂ := hbdry m ξ₂ timeAxisEta timeAxisEta_mem_forwardCone4D F
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN (m + 1),
          F x * tubeFn_mixed m ξ₁ (minkowskiTubeDiff m timeAxisEta ε x)) =
        ∫ x : SpacetimeN (m + 1),
          F x * tubeFn_mixed m ξ₂ (minkowskiTubeDiff m timeAxisEta ε x) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [htube_eq _ (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j)]
    exact tendsto_nhds_unique (ht₁.congr' hev) ht₂

private lemma cont_orientedPlaqHolonomy4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (y : Site4D N) (μ ν : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U y μ ν) := by
  unfold orientedPlaqHolonomy4D
  exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
    (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv

private lemma cont_pathHolonomy4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (steps : List (Fin 4 × Bool)) :
    ∀ y : Site4D N, Continuous (fun U : Link4D N → G ↦ pathHolonomy4D U y steps) := by
  induction steps with
  | nil => intro _; exact continuous_const
  | cons st rest ih =>
    intro y
    simp only [pathHolonomy4D]
    have hst : Continuous (fun U : Link4D N → G ↦ stepLinkElem4D U y st) := by
      unfold stepLinkElem4D
      split_ifs
      · exact continuous_apply (y, st.1)
      · exact (continuous_apply (y - Pi.single st.1 1, st.1)).inv
    exact hst.mul (ih (stepSite4D y st))

private lemma cont_list_prod {X : Type*} [TopologicalSpace X] :
    ∀ (fs : List (X → ℝ)), (∀ f ∈ fs, Continuous f) →
      Continuous (fun x : X ↦ (fs.map fun f ↦ f x).prod)
  | [], _ => continuous_const
  | f :: rest, h => by
    simp only [List.map_cons, List.prod_cons]
    exact (h f List.mem_cons_self).mul
      (cont_list_prod rest fun g hg ↦ h g (List.mem_cons_of_mem _ hg))

private lemma cont_list_sum {X : Type*} [TopologicalSpace X] :
    ∀ (fs : List (X → ℝ)), (∀ f ∈ fs, Continuous f) →
      Continuous (fun x : X ↦ (fs.map fun f ↦ f x).sum)
  | [], _ => continuous_const
  | f :: rest, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h f List.mem_cons_self).add
      (cont_list_sum rest fun g hg ↦ h g (List.mem_cons_of_mem _ hg))

private lemma cont_closedLoopPolyCombo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d' : ℕ} (R' : ContUnitaryRep G d') {N : Fin 4 → ℕ}
    (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D)) (x : Site4D N) :
    Continuous (closedLoopPolyCombo R' p mix x) := by
  have hchar : Continuous R'.char := by
    unfold ContUnitaryRep.char Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ ↦ R'.ρ_cont i i
  have hmon : ∀ p₀ : ClosedLoopPoly4D, Continuous (closedLoopMonomial R' p₀ x) := fun p₀ ↦ by
    unfold closedLoopMonomial
    have heq : (fun U : Link4D N → G ↦
          (p₀.map fun it ↦ closedLoopTraceObs R' it.1 it.2.1 it.2.2 x U).prod) =
        fun U ↦ ((p₀.map fun it ↦ fun U' ↦
          closedLoopTraceObs R' it.1 it.2.1 it.2.2 x U').map fun f ↦ f U).prod := by
      funext U; rw [List.map_map]; rfl
    rw [heq]
    refine cont_list_prod _ fun f hf ↦ ?_
    rcases List.mem_map.mp hf with ⟨it, _, rfl⟩
    unfold closedLoopTraceObs
    by_cases hd : netLoopDisp4D it.2.1 = 0
    · simp only [hd, ↓reduceIte]
      have hc := hchar.comp (cont_pathHolonomy4D it.2.1 (x + idxSite N it.1))
      cases it.2.2
      · exact Complex.continuous_re.comp hc
      · exact Complex.continuous_im.comp hc
    · simp only [hd, ↓reduceIte]; exact continuous_const
  unfold closedLoopPolyCombo
  refine (hmon p).add ?_
  have heq : (fun U : Link4D N → G ↦
        (mix.map fun q ↦ q.1 * closedLoopMonomial R' q.2 x U).sum) =
      fun U ↦ ((mix.map fun q ↦ fun U' ↦
        q.1 * closedLoopMonomial R' q.2 x U').map fun f ↦ f U).sum := by
    funext U; rw [List.map_map]; rfl
  rw [heq]
  refine cont_list_sum _ fun f hf ↦ ?_
  rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
  exact continuous_const.mul (hmon q.2)

private lemma continuous_latticeChannelObs4D_of_cont
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_0pp_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D)
    (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))) :
    Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P α m x) := by
  have hcurv : ∀ i j k l : Fin 4, Continuous (latticeCurvQuadRaw C.rep i j k l x) :=
    fun i j k l ↦ by
      unfold latticeCurvQuadRaw
      have hmat : ∀ μ ν : Fin 4,
          Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            C.rep.ρ (orientedPlaqHolonomy4D U x μ ν)) :=
        fun μ ν ↦ continuous_matrix fun a b ↦
          (C.rep.ρ_cont a b).comp (cont_orientedPlaqHolonomy4D x μ ν)
      have hprod := ((hmat i j).sub (hmat j i)).mul ((hmat k l).sub (hmat l k))
      have htr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M.trace).re) :=
        Complex.continuous_re.comp (continuous_finsetSum _ fun a _ ↦ continuous_apply_apply a a)
      exact (htr.comp hprod).neg
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp => exact hφ_0pp_cont m x
    | pseudoscalar0mp =>
      exact continuous_const.mul (continuous_plaqDualPseudoscalarField C.continuous_wilsonPlaq x)
    | stress2pp μ ν =>
      refine (continuous_const.mul
        (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν x)).add ?_
      split_ifs
      · exact continuous_const.mul ((continuous_const.mul (hφ_0pp_cont m x)).sub continuous_const)
      · exact continuous_const
    | curvQuad i j k l =>
      have hmix : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d₀ : Fin 4,
            P.curvQuadMix i j k l m a b c d₀ * latticeCurvQuadRaw C.rep a b c d₀ x U) :=
        continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun d₀ _ ↦
            continuous_const.mul (hcurv a b c d₀)
      exact (((continuous_const.mul (hcurv i j k l)).add hmix).add
        (continuous_const.mul (hφ_0pp_cont m x))).sub continuous_const
  · have hmon_c : ∀ w₀ : DisplacedPlaqMonomial4D,
        Continuous (displacedPlaqMonomial C.wilsonPlaq w₀ x) := fun w₀ ↦ by
      unfold displacedPlaqMonomial
      have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            (w₀.map fun it ↦ C.wilsonPlaq
              (orientedPlaqHolonomy4D U (x + idxSite _ it.1) it.2.1 it.2.2)).prod) =
          fun U ↦ ((w₀.map fun it ↦ fun U' ↦ C.wilsonPlaq
            (orientedPlaqHolonomy4D U' (x + idxSite _ it.1) it.2.1 it.2.2)).map
              fun f ↦ f U).prod := by
        funext U; rw [List.map_map]; rfl
      rw [heq]
      refine cont_list_prod _ fun f hf ↦ ?_
      rcases List.mem_map.mp hf with ⟨it, _, rfl⟩
      exact C.continuous_wilsonPlaq.comp (cont_orientedPlaqHolonomy4D _ _ _)
    have hcombo : Continuous (displacedPlaqCombo C.wilsonPlaq w (P.polyMix w m) x) := by
      unfold displacedPlaqCombo
      refine (hmon_c w).add ?_
      have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ((P.polyMix w m).map fun q ↦
              q.1 * displacedPlaqMonomial C.wilsonPlaq q.2 x U).sum) =
          fun U ↦ (((P.polyMix w m).map fun q ↦ fun U' ↦
            q.1 * displacedPlaqMonomial C.wilsonPlaq q.2 x U').map fun f ↦ f U).sum := by
        funext U; rw [List.map_map]; rfl
      rw [heq]
      refine cont_list_sum _ fun f hf ↦ ?_
      rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
      exact continuous_const.mul (hmon_c q.2)
    exact continuous_const.mul (hcombo.sub continuous_const)
  · exact continuous_const.mul
      ((cont_closedLoopPolyCombo C.rep p (P.loopPolyMix p m) x).sub continuous_const)
  · exact continuous_const.mul
      ((cont_closedLoopPolyCombo R_aux p (P.auxLoopMix p m) x).sub continuous_const)

/-- **Quantum Trace Anomaly Discharge from Renormalization Mixing
    (`MCD3e`, `quantum_trace_anomaly_of_renorm`):**
    When `c_trace_sub m = 0` at every lattice rung and `Z_trace_mix m → z_tr ≠ 0`, the continuum
    Minkowski stress trace `∑_μ η^{μμ} T_{μμ}` equals `(-z_tr) • Φ_{0^{++}}` with `-z_tr ≠ 0`,
    proved directly from `lattice_stress_trace_eq_scalar` and
    `minkowskiTrace_wickPhase_eq_neg_euclidSum`. -/
theorem quantum_trace_anomaly_of_renorm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_0pp_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ m : ℕ, P.c_trace_sub m = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto P.Z_trace_mix atTop (𝓝 z_tr))
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W;
    -z_tr ≠ 0 ∧
    ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch (embedTag4D (.stress2pp μ μ)) f) =
        ((-z_tr : ℝ) : ℂ) • ch (embedTag4D .scalar0pp) f := by
  intro ch
  refine ⟨neg_ne_zero.mpr hz_tr_ne, fun f ↦ ?_⟩
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
  have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
  let f1 : SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  refine ext_of_mcGNSState_inner_eq W_mix hpos_W fun r βs F ↦ ?_
  rw [inner_sum, inner_smul_right]
  have hlhs_term : ∀ μ : Fin 4,
      ⟪mcGNSState W_mix hpos_W r βs F,
        (minkowskiMetricSign μ : ℂ) • ch (embedTag4D (.stress2pp μ μ)) f⟫_ℂ =
      (minkowskiMetricSign μ : ℂ) *
        W_mix (r + 1) (Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D (.stress2pp μ μ)])
          (schwartzStarRevProd r 1 F f1) := fun μ ↦ by
    change ⟪mcGNSState W_mix hpos_W r βs F,
        (minkowskiMetricSign μ : ℂ) •
          mcGNSState W_mix hpos_W 1 ![embedTag4D (.stress2pp μ μ)] f1⟫_ℂ = _
    rw [inner_smul_right, mcGNSState_inner_general]
  simp_rw [hlhs_term]
  change (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
      W_mix (r + 1) (Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D (.stress2pp μ μ)])
        (schwartzStarRevProd r 1 F f1)) =
    ((-z_tr : ℝ) : ℂ) *
      ⟪mcGNSState W_mix hpos_W r βs F,
        mcGNSState W_mix hpos_W 1 ![embedTag4D .scalar0pp] f1⟫_ℂ
  rw [mcGNSState_inner_general]
  let ξ_st : Fin 4 → Fin (r + 1) → FullChannelIdx4D := fun μ ↦
    Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D (.stress2pp μ μ)]
  let ξ_sc : Fin (r + 1) → FullChannelIdx4D :=
    Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D .scalar0pp]
  have hS_sum : ∀ G_s : OffDiagSchwartzSubmodule (r + 1),
      (∑ μ : Fin 4, S_mix (r + 1) (ξ_st μ) G_s) = (z_tr : ℂ) * S_mix (r + 1) ξ_sc G_s := by
    intro G_s
    have hlat_sum : ∀ m : ℕ,
        (∑ μ : Fin 4, latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (r + 1) (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_st μ a) m) G_s.1) =
        (P.Z_trace_mix m : ℂ) *
          latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (r + 1) (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_sc a) m) G_s.1 := by
      intro m
      simp_rw [latticeMixedSchwinger_apply_siteCorr]
      have hint_st : ∀ μ : Fin 4, Integrable (fun x : SpacetimeN (r + 1) ↦ G_s.1 x *
          ((latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
            (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_st μ a) m) x : ℝ) : ℂ))
          volume := fun μ ↦
        G_s.1.integrable.mul_of_top_left (memLp_latticeMixedSiteCorr C.wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) (r + 1)
          (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_st μ a) m))
      rw [← integral_finsetSum Finset.univ (fun μ _ ↦ hint_st μ), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hcorr : (∑ μ : Fin 4, latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (a_lat m) (r + 1)
            (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_st μ a) m) x) =
          P.Z_trace_mix m * latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (a_lat m) (r + 1)
            (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_sc a) m) x := by
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        rw [← Aperanton.Peristrophe.ymExpect4D_sum C.continuous_wilsonPlaq (β_lat m) Finset.univ _
            (fun μ _ ↦ continuous_finsetProd Finset.univ fun a _ ↦
              continuous_latticeChannelObs4D_of_cont C R_aux N_lat φ_0pp hφ_0pp_cont P _ m _),
          ← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq (β_lat m)
            (cube4 (N_lat m))]
        congr 1; funext U
        simp_rw [Fin.prod_univ_castSucc]
        have hcast_st : ∀ (μ : Fin 4) (a : Fin r), ξ_st μ a.castSucc = βs (Fin.rev a) :=
          fun μ a ↦ Fin.append_left (fun a : Fin r ↦ βs (Fin.rev a))
            ![embedTag4D (.stress2pp μ μ)] a
        have hcast_sc : ∀ a : Fin r, ξ_sc a.castSucc = βs (Fin.rev a) :=
          fun a ↦ Fin.append_left (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D .scalar0pp] a
        have hlast_st : ∀ μ : Fin 4, ξ_st μ (Fin.last r) = embedTag4D (.stress2pp μ μ) :=
          fun μ ↦ Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a))
            ![embedTag4D (.stress2pp μ μ)] 0
        have hlast_sc : ξ_sc (Fin.last r) = embedTag4D .scalar0pp :=
          Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D .scalar0pp] 0
        have hobs_sc : ∀ y : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D .scalar0pp) m y U =
              φ_0pp m y U := fun _ ↦ rfl
        simp_rw [hcast_st, hcast_sc, hlast_st, hlast_sc, ← Finset.mul_sum,
          lattice_stress_trace_eq_scalar C R_aux N_lat φ_0pp P m (hc_sub_zero m), hobs_sc]
        ring
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hcorr, Complex.ofReal_mul]
      ring
    have hL := tendsto_finsetSum Finset.univ fun μ _ ↦ hLat_mix (r + 1) (ξ_st μ) G_s
    have hR := ((Complex.continuous_ofReal.tendsto z_tr).comp hZ_tr_lim).mul
      (hLat_mix (r + 1) ξ_sc G_s)
    exact tendsto_nhds_unique hL (hR.congr fun m ↦ (hlat_sum m).symm)
  have htube_eq : ∀ ζ ∈ ForwardTubeSet r,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) ζ) =
        ((-z_tr : ℝ) : ℂ) * tubeFn_mixed r ξ_sc ζ := by
    intro ζ hζ
    let H_diff : (Fin r → Fin 4 → ℂ) → ℂ := fun w ↦
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) w) -
        ((-z_tr : ℝ) : ℂ) * tubeFn_mixed r ξ_sc w
    have hH_holo : DifferentiableOn ℂ H_diff (ForwardTubeSet r) := by
      have hsum_d : DifferentiableOn ℂ
          (∑ μ ∈ (Finset.univ : Finset (Fin 4)),
            fun w ↦ (minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) w)
          (ForwardTubeSet r) :=
        DifferentiableOn.sum fun μ _ ↦ (hHolo r (ξ_st μ)).const_mul _
      exact (hsum_d.congr fun _ _ ↦ by simp [Finset.sum_apply]).sub
        ((hHolo r ξ_sc).const_mul _)
    suffices hz : H_diff ζ = 0 from sub_eq_zero.mp hz
    refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero hH_holo
      (fun G_s {τ₀} hτ₀ hgap ↦ ?_) ζ hζ
    have hord : ∀ x : SpacetimeN (r + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin r, 0 < x j.succ 0 - x j.castSucc 0 :=
      fun x hx j ↦ lt_of_lt_of_le hτ₀ (hgap x hx j)
    have hint_st : ∀ μ : Fin 4, Integrable (fun x : SpacetimeN (r + 1) ↦
        G_s.1 x * ((minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) (wickDiff r x)))
        volume := fun μ ↦ by
      have hi := (integrable_offDiag_mul_wick_of_gap (hHolo r (ξ_st μ)) G_s hτ₀ hgap).const_mul
        (minkowskiMetricSign μ : ℂ)
      exact hi.congr (Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hint_sc : Integrable (fun x : SpacetimeN (r + 1) ↦
        G_s.1 x * (((-z_tr : ℝ) : ℂ) * tubeFn_mixed r ξ_sc (wickDiff r x))) volume := by
      have hi := (integrable_offDiag_mul_wick_of_gap (hHolo r ξ_sc) G_s hτ₀ hgap).const_mul
        ((-z_tr : ℝ) : ℂ)
      exact hi.congr (Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hpt : ∀ x : SpacetimeN (r + 1), G_s.1 x * H_diff (wickDiff r x) =
        (∑ μ : Fin 4, G_s.1 x *
          ((minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) (wickDiff r x))) -
        G_s.1 x * (((-z_tr : ℝ) : ℂ) * tubeFn_mixed r ξ_sc (wickDiff r x)) := fun x ↦ by
      dsimp only [H_diff]; rw [mul_sub, Finset.mul_sum]
    simp_rw [hpt]
    rw [integral_sub (integrable_finsetSum Finset.univ fun μ _ ↦ hint_st μ) hint_sc,
      integral_finsetSum Finset.univ fun μ _ ↦ hint_st μ]
    have hst_int : ∀ μ : Fin 4,
        (∫ x : SpacetimeN (r + 1), G_s.1 x *
          ((minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) (wickDiff r x))) =
        (minkowskiMetricSign μ : ℂ) *
          ((∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ_st μ a)) *
            S_mix (r + 1) (ξ_st μ) G_s) := fun μ ↦ by
      have heq_fn : (fun x : SpacetimeN (r + 1) ↦ G_s.1 x *
            ((minkowskiMetricSign μ : ℂ) * tubeFn_mixed r (ξ_st μ) (wickDiff r x))) =
          fun x ↦ (minkowskiMetricSign μ : ℂ) *
            (G_s.1 x * tubeFn_mixed r (ξ_st μ) (wickDiff r x)) :=
        funext fun _ ↦ by ring
      rw [heq_fn, integral_const_mul, ← hBridge r (ξ_st μ) G_s hord]
    have hsc_int : (∫ x : SpacetimeN (r + 1), G_s.1 x *
          (((-z_tr : ℝ) : ℂ) * tubeFn_mixed r ξ_sc (wickDiff r x))) =
        ((-z_tr : ℝ) : ℂ) *
          ((∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ_sc a)) *
            S_mix (r + 1) ξ_sc G_s) := by
      have heq_fn : (fun x : SpacetimeN (r + 1) ↦ G_s.1 x *
            (((-z_tr : ℝ) : ℂ) * tubeFn_mixed r ξ_sc (wickDiff r x))) =
          fun x ↦ ((-z_tr : ℝ) : ℂ) * (G_s.1 x * tubeFn_mixed r ξ_sc (wickDiff r x)) :=
        funext fun _ ↦ by ring
      rw [heq_fn, integral_const_mul, ← hBridge r ξ_sc G_s hord]
    simp_rw [hst_int, hsc_int]
    let w_pref : ℂ := ∏ a : Fin r, fullWickPhase4D wickPhase_inr (βs (Fin.rev a))
    have hw_st : ∀ μ : Fin 4,
        (∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ_st μ a)) =
          w_pref * tagWickPhase (.stress2pp μ μ) := fun μ ↦ by
      rw [Fin.prod_univ_castSucc]
      have hc : (∏ a : Fin r, fullWickPhase4D wickPhase_inr (ξ_st μ a.castSucc)) = w_pref :=
        Finset.prod_congr rfl fun a _ ↦ congrArg (fullWickPhase4D wickPhase_inr)
          (Fin.append_left (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D (.stress2pp μ μ)] a)
      have hl : fullWickPhase4D wickPhase_inr (ξ_st μ (Fin.last r)) =
          tagWickPhase (.stress2pp μ μ) :=
        congrArg (fullWickPhase4D wickPhase_inr)
          (Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D (.stress2pp μ μ)] 0)
      rw [hc, hl]
    have hw_sc : (∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ_sc a)) = w_pref := by
      rw [Fin.prod_univ_castSucc]
      have hc : (∏ a : Fin r, fullWickPhase4D wickPhase_inr (ξ_sc a.castSucc)) = w_pref :=
        Finset.prod_congr rfl fun a _ ↦ congrArg (fullWickPhase4D wickPhase_inr)
          (Fin.append_left (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D .scalar0pp] a)
      have hl : fullWickPhase4D wickPhase_inr (ξ_sc (Fin.last r)) = 1 :=
        congrArg (fullWickPhase4D wickPhase_inr)
          (Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D .scalar0pp] 0)
      rw [hc, hl, mul_one]
    simp_rw [hw_st, hw_sc]
    have hwick_tr := minkowskiTrace_wickPhase_eq_neg_euclidSum
      (fun μ : Fin 4 ↦ S_mix (r + 1) (ξ_st μ) G_s)
    calc (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
            ((w_pref * tagWickPhase (.stress2pp μ μ)) * S_mix (r + 1) (ξ_st μ) G_s)) -
          ((-z_tr : ℝ) : ℂ) * (w_pref * S_mix (r + 1) ξ_sc G_s)
        = w_pref * (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * tagWickPhase (.stress2pp μ μ) *
            S_mix (r + 1) (ξ_st μ) G_s) -
          ((-z_tr : ℝ) : ℂ) * (w_pref * S_mix (r + 1) ξ_sc G_s) := by
          rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = w_pref * (- ∑ μ : Fin 4, S_mix (r + 1) (ξ_st μ) G_s) -
          ((-z_tr : ℝ) : ℂ) * (w_pref * S_mix (r + 1) ξ_sc G_s) := by rw [hwick_tr]
      _ = w_pref * (-((z_tr : ℂ) * S_mix (r + 1) ξ_sc G_s)) -
          ((-z_tr : ℝ) : ℂ) * (w_pref * S_mix (r + 1) ξ_sc G_s) := by rw [hS_sum G_s]
      _ = 0 := by push_cast; ring
  let H_test := schwartzStarRevProd r 1 F f1
  have ht_st : Tendsto (fun ε : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
      (∫ x : SpacetimeN (r + 1),
        H_test x * tubeFn_mixed r (ξ_st μ) (minkowskiTubeDiff r timeAxisEta ε x)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * W_mix (r + 1) (ξ_st μ) H_test)) :=
    tendsto_finsetSum Finset.univ fun μ _ ↦
      (hbdry r (ξ_st μ) timeAxisEta timeAxisEta_mem_forwardCone4D H_test).const_mul _
  have ht_sc : Tendsto (fun ε : ℝ ↦ ((-z_tr : ℝ) : ℂ) *
      (∫ x : SpacetimeN (r + 1),
        H_test x * tubeFn_mixed r ξ_sc (minkowskiTubeDiff r timeAxisEta ε x)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (((-z_tr : ℝ) : ℂ) * W_mix (r + 1) ξ_sc H_test)) :=
    (hbdry r ξ_sc timeAxisEta timeAxisEta_mem_forwardCone4D H_test).const_mul _
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        (∫ x : SpacetimeN (r + 1),
          H_test x * tubeFn_mixed r (ξ_st μ) (minkowskiTubeDiff r timeAxisEta ε x))) =
      ((-z_tr : ℝ) : ℂ) *
        (∫ x : SpacetimeN (r + 1),
          H_test x * tubeFn_mixed r ξ_sc (minkowskiTubeDiff r timeAxisEta ε x)) := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by
        have hη_pos : 0 < 1 + ‖timeAxisEta‖ := by positivity
        exact div_pos one_pos hη_pos))) self_mem_nhdsWithin] with ε ⟨hε_lt, hε_pos⟩
    replace hε_pos : 0 < ε := hε_pos
    have hε1 : ε * ‖timeAxisEta‖ ≤ 1 := by
      have hη_pos : 0 < 1 + ‖timeAxisEta‖ := by positivity
      have hm := (lt_div_iff₀ hη_pos).mp hε_lt
      nlinarith [norm_nonneg timeAxisEta, hε_pos]
    have hint_μ : ∀ μ : Fin 4, Integrable (fun x : SpacetimeN (r + 1) ↦
        (minkowskiMetricSign μ : ℂ) *
          (H_test x * tubeFn_mixed r (ξ_st μ) (minkowskiTubeDiff r timeAxisEta ε x))) volume :=
      fun μ ↦ (integrable_boundedIm_tubePairing_small_eps (hHolo r (ξ_st μ)) (hPoly r (ξ_st μ))
        timeAxisEta_mem_forwardCone4D hε_pos hε1 H_test).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun μ _ ↦ hint_μ μ)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hmem : minkowskiTubeDiff r timeAxisEta ε x ∈ ForwardTubeSet r :=
      fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε_pos x j
    calc (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
            (H_test x * tubeFn_mixed r (ξ_st μ) (minkowskiTubeDiff r timeAxisEta ε x)))
        = H_test x * (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
            tubeFn_mixed r (ξ_st μ) (minkowskiTubeDiff r timeAxisEta ε x)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = H_test x * (((-z_tr : ℝ) : ℂ) *
            tubeFn_mixed r ξ_sc (minkowskiTubeDiff r timeAxisEta ε x)) := by
          rw [htube_eq _ hmem]
      _ = ((-z_tr : ℝ) : ℂ) *
            (H_test x * tubeFn_mixed r ξ_sc (minkowskiTubeDiff r timeAxisEta ε x)) := by ring
  exact tendsto_nhds_unique (ht_st.congr' hev) ht_sc

/-- **Unconditional Non-Vanishing of `T_{00}` from Quantum Trace Anomaly
    (`MCD3f`, `stress00_nonzero_of_trace_anomaly`):**
    In EVERY `jw1 : MultiChannelCurvatureFieldSystem4D G L core` admitting a non-zero continuum
    trace anomaly `∑_μ η^{μμ} T_{μμ} = c_trace_anom • Φ_{0^{++}}` (`c_trace_anom ≠ 0`), Lorentz
    boosts `boost01 (±1)` and spatial `SO(3)` rotations force `T_{00} ≠ 0` unconditionally: if
    `T_{00}` annihilated the vacuum, covariant `SO⁺(1, 3)` transformation
    (`hWightman_stress1_lorentz`) would annihilate `⟨T_{μμ}(x) Φ_{0^{++}}(y)⟩` for all
    `μ ∈ {0, 1, 2, 3}`, contradicting `jw1.hExcited_scalar0pp`! -/
theorem stress00_nonzero_of_trace_anomaly
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {c_trace_anom : ℝ} (hc_ne : c_trace_anom ≠ 0)
    (hTrace : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f) :
    ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 := by
  by_contra h_all_zero
  push Not at h_all_zero
  let γ_sc : Fin 1 → jw1.ChannelIdx := ![jw1.embedTag .scalar0pp]
  have hγ_sc : ∀ i : Fin 1,
      γ_sc i = jw1.embedTag .scalar0pp ∨ γ_sc i = jw1.embedTag .pseudoscalar0mp :=
    fun i ↦ by fin_cases i; exact Or.inl rfl
  let W_st : Fin 4 → Fin 4 → TemperedDistribution (SpacetimeN 2) ℂ := fun α β ↦
    jw1.wightman_mixed 2 (Fin.cons (jw1.embedTag (.stress2pp α β)) γ_sc)
  have hW00 : ∀ F : SchwartzMap (SpacetimeN 2) ℂ, W_st 0 0 F = 0 := by
    have hcpt : ∀ P ∈ CptProdSchwartzSet 2, W_st 0 0 P = 0 := by
      rintro _ ⟨R, hR, g, hg, rfl⟩
      have hg0_bdd : ∀ v : Spacetime4, schwartzConj4 (g 0) v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
        intro v hv
        rw [schwartzConj4_apply, star_ne_zero] at hv
        exact hg 0 v hv
      have hprod_eq : schwartzProdOfCpt 2 R g hR hg =
          schwartzProdOfCpt 2 R
            (starRevAppend (fun _ : Fin 1 ↦ schwartzConj4 (g 0)) (fun _ : Fin 1 ↦ g 1)) hR
            (starRevAppend_bdd (fun _ : Fin 1 ↦ hg0_bdd) (fun _ : Fin 1 ↦ hg 1)) := by
        ext x
        rw [schwartzProdOfCpt_apply, schwartzProdOfCpt_apply]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        fin_cases k
        · change g 0 (x 0) = schwartzConj4 (schwartzConj4 (g 0)) (x 0)
          rw [schwartzConj4_apply, schwartzConj4_apply, star_star]
        · rfl
      have hchan_eq : Fin.cons (jw1.embedTag (.stress2pp 0 0)) γ_sc =
          ![jw1.embedTag (.stress2pp 0 0), jw1.embedTag .scalar0pp] := by
        funext k; fin_cases k <;> rfl
      dsimp only [W_st]
      rw [hchan_eq, hprod_eq, ← jw1.hState_chan_inner _ _ R hR _ _ hg0_bdd (hg 1),
        h_all_zero (schwartzConj4 (g 0)), inner_zero_left]
    have hspan : ∀ Q ∈ Submodule.span ℂ (CptProdSchwartzSet 2), W_st 0 0 Q = 0 := fun Q hQ ↦
      Submodule.span_induction (p := fun x _ ↦ W_st 0 0 x = 0) hcpt (map_zero _)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hQ
    intro F
    exact (isClosed_eq (W_st 0 0).continuous continuous_const).closure_subset_iff.mpr hspan
      (dense_span_schwartzProdOfCpt 2 F)
  have hW11 : ∀ F : SchwartzMap (SpacetimeN 2) ℂ, W_st 1 1 F = 0 := by
    intro F
    have e0 : ∀ χ : ℝ, (boost01 χ).mat 0 0 = Real.cosh χ := fun _ ↦ rfl
    have e1 : ∀ χ : ℝ, (boost01 χ).mat 1 0 = Real.sinh χ := fun _ ↦ rfl
    have e2 : ∀ χ : ℝ, (boost01 χ).mat 2 0 = 0 := fun _ ↦ rfl
    have e3 : ∀ χ : ℝ, (boost01 χ).mat 3 0 = 0 := fun _ ↦ rfl
    have hb_pos := jw1.hWightman_stress1_lorentz 1 γ_sc hγ_sc 0 0 (boost01 1) F
    have hb_neg := jw1.hWightman_stress1_lorentz 1 γ_sc hγ_sc 0 0 (boost01 (-1)) F
    change W_st 0 0 (schwartzLorentzN 2 (boost01 1) F) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((boost01 1).mat α 0 : ℂ) * ((boost01 1).mat β 0 : ℂ) * W_st α β F at hb_pos
    change W_st 0 0 (schwartzLorentzN 2 (boost01 (-1)) F) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((boost01 (-1)).mat α 0 : ℂ) * ((boost01 (-1)).mat β 0 : ℂ) * W_st α β F at hb_neg
    simp only [hW00, Fin.sum_univ_four, e0, e1, e2, e3, Real.cosh_neg, Real.sinh_neg,
      Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, mul_zero, add_zero,
      zero_add] at hb_pos hb_neg
    have hsum : 2 * (Real.sinh 1 : ℂ) ^ 2 * W_st 1 1 F = 0 := by
      linear_combination -hb_pos - hb_neg
    have hsh_ne : (Real.sinh 1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr one_pos).ne'
    have h2sh_ne : 2 * (Real.sinh 1 : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hsh_ne)
    exact (mul_eq_zero.mp hsum).resolve_left h2sh_ne
  have hW22 : ∀ F : SchwartzMap (SpacetimeN 2) ℂ, W_st 2 2 F = 0 := by
    intro F
    let R₁₂ := givens01SO3 0 1 (by norm_num)
    have hr := jw1.hWightman_stress1_lorentz 1 γ_sc hγ_sc 1 1 (blockSO3Lorentz R₁₂) F
    change W_st 1 1 (schwartzLorentzN 2 (blockSO3Lorentz R₁₂) F) = _ at hr
    rw [hW11] at hr
    have hcol : ∀ α : Fin 4, (blockSO3Lorentz R₁₂).mat α 1 = if α = 2 then -1 else 0 := by
      intro α; fin_cases α <;> rfl
    simp only [hcol, Fin.sum_univ_four] at hr
    norm_num at hr
    exact hr.symm
  have hW33 : ∀ F : SchwartzMap (SpacetimeN 2) ℂ, W_st 3 3 F = 0 := by
    intro F
    let R₂₃ := givens12SO3 0 1 (by norm_num)
    have hr := jw1.hWightman_stress1_lorentz 1 γ_sc hγ_sc 2 2 (blockSO3Lorentz R₂₃) F
    change W_st 2 2 (schwartzLorentzN 2 (blockSO3Lorentz R₂₃) F) = _ at hr
    rw [hW22] at hr
    have hcol : ∀ α : Fin 4, (blockSO3Lorentz R₂₃).mat α 2 = if α = 3 then -1 else 0 := by
      intro α; fin_cases α <;> rfl
    simp only [hcol, Fin.sum_univ_four] at hr
    norm_num at hr
    exact hr.symm
  have hW_diag : ∀ (μ : Fin 4) (F : SchwartzMap (SpacetimeN 2) ℂ), W_st μ μ F = 0 := by
    intro μ F
    fin_cases μ
    · exact hW00 F
    · exact hW11 F
    · exact hW22 F
    · exact hW33 F
  obtain ⟨R, hR, f, hf_bdd, _, hf_ne⟩ := jw1.hExcited_scalar0pp
  have hinn_μ : ∀ μ : Fin 4,
      ⟪jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f,
        jw1.channelState (jw1.embedTag .scalar0pp) f⟫_ℂ = 0 := fun μ ↦ by
    rw [jw1.hState_chan_inner _ _ R hR f f hf_bdd hf_bdd]
    have hchan_eq : ![jw1.embedTag (.stress2pp μ μ), jw1.embedTag .scalar0pp] =
        Fin.cons (jw1.embedTag (.stress2pp μ μ)) γ_sc := by
      funext k; fin_cases k <;> rfl
    rw [hchan_eq]
    exact hW_diag μ _
  have hzero_tr :
      ⟪∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f,
        jw1.channelState (jw1.embedTag .scalar0pp) f⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [inner_smul_left, hinn_μ μ, mul_zero]
  rw [hTrace f, inner_smul_left] at hzero_tr
  have hc_star_ne : (starRingEnd ℂ) (c_trace_anom : ℂ) ≠ 0 :=
    star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc_ne)
  have hinn_self : ⟪jw1.channelState (jw1.embedTag .scalar0pp) f,
      jw1.channelState (jw1.embedTag .scalar0pp) f⟫_ℂ = 0 :=
    (mul_eq_zero.mp hzero_tr).resolve_left hc_star_ne
  exact hf_ne (inner_self_eq_zero.mp hinn_self)

/-- A positive time vector lies in the open forward cone. -/
private lemma mcd_timeVec_mem_forwardCone4D {t : ℝ} (ht : 0 < t) :
    timeVec t ∈ ForwardCone4D := by
  refine ⟨by simpa [timeVec] using ht, ?_⟩
  have h : minkowskiSq4 (timeVec t) = t ^ 2 := by
    simp [minkowskiSq4, timeVec]
  rw [h]
  positivity

/-- `coneGap4D` is positively homogeneous. -/
private lemma mcd_coneGap4D_smul {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    coneGap4D (c • y) = c * coneGap4D y := by
  unfold coneGap4D
  have hsq : (c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 =
      c ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by ring
  change c * y 0 - Real.sqrt ((c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2) = _
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; ring

/-- Each slot of `stateTubeDiff m η ε x` is bounded by `(2 + R) * (1 + ‖x‖)` once
    `ε * ‖η‖ ≤ R`. -/
private lemma mcd_one_add_norm_stateTubeDiff_le {m : ℕ} {η : Spacetime4} {ε R : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hεR : ε * ‖η‖ ≤ R)
    (x : SpacetimeN (m + 1)) (j : Fin (m + 1)) :
    1 + ‖stateTubeDiff m η ε x j‖ ≤ (2 + R) * (1 + ‖x‖) := by
  have hle : ‖stateTubeDiff m η ε x j‖ ≤ 2 * ‖x‖ + R := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ
    have hημ : |ε * η μ| ≤ R := by
      rw [abs_mul, abs_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm η μ) hε).trans hεR
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp [stateTubeDiff]
      have hx0 : |x 0 μ| ≤ ‖x‖ := (norm_le_pi_norm (x 0) μ).trans (norm_le_pi_norm x 0)
      calc ‖((x 0 μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖
          ≤ ‖((x 0 μ : ℝ) : ℂ)‖ + ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |x 0 μ| + |ε * η μ| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ‖x‖ + R := by linarith [norm_nonneg x]
    · dsimp [stateTubeDiff, minkowskiTubeDiff]
      have hx1 : |x i.succ μ| ≤ ‖x‖ :=
        (norm_le_pi_norm (x i.succ) μ).trans (norm_le_pi_norm x i.succ)
      have hx2 : |x i.castSucc μ| ≤ ‖x‖ :=
        (norm_le_pi_norm (x i.castSucc) μ).trans (norm_le_pi_norm x i.castSucc)
      calc ‖((x i.succ μ - x i.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖
          ≤ ‖((x i.succ μ - x i.castSucc μ : ℝ) : ℂ)‖ + ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ = |x i.succ μ - x i.castSucc μ| + |ε * η μ| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ‖x‖ + R := by linarith [abs_sub (x i.succ μ) (x i.castSucc μ)]
  nlinarith [norm_nonneg x]

/-- The one-slot state kernel along `stateTubeDiff 0 η t`, `t₀ ≤ t`, is bounded by a polynomial
    in `‖x‖` uniform in `t`. -/
private lemma mcd_norm_tubeStateKernel0_le
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ : Fin (0 + 1) → Fin 4 → ℂ, ζ ∈ ForwardTubeSet (0 + 1) →
      (∀ j : Fin (0 + 1), ‖imVec4 (ζ j)‖ ≤ R) →
      ‖tubeStateKernel hC₀ hlaws ho4 hreal 0 ζ‖ ≤
        C * (∏ j : Fin (0 + 1), (1 + ‖ζ j‖) ^ M) *
          (∏ j : Fin (0 + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (htR : t * ‖η‖ ≤ R) (x : SpacetimeN 1) :
    ‖tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 η t x)‖ ≤
      C * ((2 + R) * (1 + ‖x‖)) ^ M * (t₀ * coneGap4D η) ^ (-(p : ℤ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ ht
  have hmem := stateTubeDiff_mem_forwardTube hη ht0 x
  have him_le : ∀ j : Fin (0 + 1), ‖imVec4 (stateTubeDiff 0 η t x j)‖ ≤ R := fun j ↦ by
    rw [imVec4_stateTubeDiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]; exact htR
  have h0 := hB _ hmem him_le
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, imVec4_stateTubeDiff,
    mcd_coneGap4D_smul ht0.le] at h0
  have hgap := coneGap4D_pos hη
  have hn1 : (1 + ‖stateTubeDiff 0 η t x 0‖) ^ M ≤ ((2 + R) * (1 + ‖x‖)) ^ M :=
    pow_le_pow_left₀ (by positivity)
      (mcd_one_add_norm_stateTubeDiff_le hR.le ht0.le htR x 0) M
  have hg2 : (t * coneGap4D η) ^ (-(p : ℤ)) ≤ (t₀ * coneGap4D η) ^ (-(p : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos (mul_pos ht₀ hgap) p)
      (pow_le_pow_left₀ (mul_pos ht₀ hgap).le (mul_le_mul_of_nonneg_right ht hgap.le) p)
  have hbase : 0 ≤ (2 + R) * (1 + ‖x‖) := mul_nonneg (by linarith) (by positivity)
  calc ‖tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 η t x)‖
      ≤ C * (1 + ‖stateTubeDiff 0 η t x 0‖) ^ M * (t * coneGap4D η) ^ (-(p : ℤ)) := h0
    _ ≤ C * ((2 + R) * (1 + ‖x‖)) ^ M * (t₀ * coneGap4D η) ^ (-(p : ℤ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn1 hC) hg2
        (zpow_nonneg (mul_pos ht0 hgap).le _) (mul_nonneg hC (pow_nonneg hbase M))

/-- The one-slot regularized state integral `stateTubePairing … 0 timeAxisEta t g` has an
    integrable integrand for `0 < ε < 1` and is continuous in `t` at every `τ > 0`. -/
private lemma mcd_stateTubePairing0_integrable_and_continuousAt
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {τ : ℝ} (hτ : 0 < τ) (g : SchwartzMap (SpacetimeN 1) ℂ) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → Integrable (fun x : SpacetimeN 1 ↦
      g x • tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 timeAxisEta ε x)) volume) ∧
    ContinuousAt (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal 0 timeAxisEta t g) τ := by
  have hη := timeAxisEta_mem_forwardCone4D
  have hη1 : ‖timeAxisEta‖ = 1 := norm_timeAxisEta
  have hgap := coneGap4D_pos hη
  let R : ℝ := τ + 2
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨C, M, p, hC, hB⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal 0 R hR
  have hV_cont : ContinuousOn (tubeStateKernel hC₀ hlaws ho4 hreal 0)
      (ForwardTubeSet (0 + 1)) :=
    (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal 0).continuousOn
  have hmap_x : ∀ t : ℝ, Continuous (stateTubeDiff 0 timeAxisEta t) := fun t ↦ by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ i.elim0) j
    unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
  have hmap_t : ∀ x : SpacetimeN 1,
      Continuous (fun t : ℝ ↦ stateTubeDiff 0 timeAxisEta t x) := fun x ↦ by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ i.elim0) j
    unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
  have hInt_poly : Integrable (fun x : SpacetimeN 1 ↦ ‖g x‖ * (1 + ‖x‖) ^ M) volume := by
    have h1 : Integrable (fun x : SpacetimeN 1 ↦
        2 ^ (M - 1) * (‖g x‖ + ‖x‖ ^ M * ‖g x‖)) volume :=
      ((g.integrable (μ := volume)).norm.add (g.integrable_pow_mul volume M)).const_mul _
    refine h1.mono' (g.continuous.norm.mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hle := add_pow_le zero_le_one (norm_nonneg x) M
    rw [one_pow] at hle
    have hnn : (0 : ℝ) ≤ ‖g x‖ * (1 + ‖x‖) ^ M := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ‖g x‖ * (1 + ‖x‖) ^ M ≤ ‖g x‖ * (2 ^ (M - 1) * (1 + ‖x‖ ^ M)) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = 2 ^ (M - 1) * (‖g x‖ + ‖x‖ ^ M * ‖g x‖) := by ring
  have hdom : ∀ {t₀ t : ℝ}, 0 < t₀ → t₀ ≤ t → t ≤ τ + 1 → ∀ x : SpacetimeN 1,
      ‖g x • tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 timeAxisEta t x)‖ ≤
        C * (2 + R) ^ M * (t₀ * coneGap4D timeAxisEta) ^ (-(p : ℤ)) *
          (‖g x‖ * (1 + ‖x‖) ^ M) := by
    intro t₀ t ht₀ ht ht1 x
    rw [norm_smul]
    have hk := mcd_norm_tubeStateKernel0_le hC₀ hlaws ho4 hreal hR hC hB hη ht₀ ht
      (by rw [hη1, mul_one]; dsimp [R]; linarith) x
    calc ‖g x‖ *
          ‖tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 timeAxisEta t x)‖
        ≤ ‖g x‖ * (C * ((2 + R) * (1 + ‖x‖)) ^ M *
            (t₀ * coneGap4D timeAxisEta) ^ (-(p : ℤ))) :=
          mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = C * (2 + R) ^ M * (t₀ * coneGap4D timeAxisEta) ^ (-(p : ℤ)) *
            (‖g x‖ * (1 + ‖x‖) ^ M) := by rw [mul_pow]; ring
  have hmeas : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (fun x : SpacetimeN 1 ↦
      g x • tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 timeAxisEta t x)) volume :=
    fun t ht ↦ (g.continuous.smul (hV_cont.comp_continuous (hmap_x t)
      fun x ↦ stateTubeDiff_mem_forwardTube hη ht x)).aestronglyMeasurable
  refine ⟨fun ε hε0 hε1 ↦ ?_, ?_⟩
  · exact (hInt_poly.const_mul _).mono' (hmeas ε hε0)
      (Eventually.of_forall (hdom hε0 le_rfl (by linarith)))
  · change ContinuousAt (fun t : ℝ ↦ ∫ x : SpacetimeN 1,
      g x • tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 timeAxisEta t x)) τ
    refine continuousAt_of_dominated (bound := fun x : SpacetimeN 1 ↦
        C * (2 + R) ^ M * ((τ / 2) * coneGap4D timeAxisEta) ^ (-(p : ℤ)) *
          (‖g x‖ * (1 + ‖x‖) ^ M)) ?_ ?_ (hInt_poly.const_mul _) ?_
    · filter_upwards [Ioi_mem_nhds (half_lt_self hτ)] with t ht
      exact hmeas t (lt_trans (half_pos hτ) ht)
    · filter_upwards [Ioo_mem_nhds (half_lt_self hτ) (lt_add_one τ)] with t ht
      exact Eventually.of_forall (hdom (half_pos hτ) ht.1.le ht.2.le)
    · refine Eventually.of_forall fun x ↦ ?_
      have hmem := stateTubeDiff_mem_forwardTube hη hτ x
      exact ((continuous_const : Continuous fun _ : ℝ ↦ g x).continuousAt).smul (ContinuousAt.comp
        (f := fun t : ℝ ↦ stateTubeDiff 0 timeAxisEta t x) (x := τ)
        (hV_cont.continuousAt ((isOpen_forwardTubeSet (0 + 1)).mem_nhds hmem))
        (hmap_t x).continuousAt)

private lemma tubeStateKernel0_zero_of_osState0_zero
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (hos_zero : ∀ g : SchwartzMap (SpacetimeN 1) ℂ,
      osWightmanStateSucc hC₀ hlaws ho4 hreal 0 g = 0) :
    ∀ {ζ : Fin 1 → Fin 4 → ℂ}, ζ ∈ ForwardTubeSet 1 →
      tubeStateKernel hC₀ hlaws ho4 hreal 0 ζ = 0 := by
  let D := osDataOfOffDiag (hlaws.osHyp hC₀)
  let V0 := tubeStateKernel hC₀ hlaws ho4 hreal 0
  have hV0_wick : ∀ (τ : ℝ) (_ : 0 < τ) (y : Fin 3 → ℝ),
      V0 (stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y)) = 0 := by
    intro τ hτ y
    let a_sp : SpacetimeN 1 := fun _ ↦ spaceVec y
    have hV0_cont : Continuous (fun x : SpacetimeN 1 ↦
        V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) := by
      have hmap : Continuous (fun x : SpacetimeN 1 ↦
          shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        refine Fin.cases ?_ (fun i ↦ i.elim0) j
        by_cases hμ : μ = 0
        · simp only [shiftImagTime0, Fin.cases_zero, hμ, ↓reduceIte]; fun_prop
        · simp only [shiftImagTime0, Fin.cases_zero, hμ, ↓reduceIte]; fun_prop
      refine (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal 0).continuousOn.comp_continuous
        hmap fun x j ↦ Fin.cases ?_ (fun i ↦ i.elim0) j
      have him : imVec4 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) 0) = timeVec τ := by
        funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, shiftImagTime0, timeVec, hμ]
      rw [him]; exact mcd_timeVec_mem_forwardCone4D hτ
    have hg_int_zero : ∀ g : SchwartzMap (SpacetimeN 1) ℂ,
        (∫ x : SpacetimeN 1, g x • V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) = 0 := by
      intro g
      have hLHS : Tendsto
          (fun ε : ℝ ↦ osSemigroupC D τ (stateTubePairing hC₀ hlaws ho4 hreal 0 timeAxisEta ε g))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have ht := ((osSemigroupC D τ).continuous.tendsto _).comp
          (tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal 0 g)
        rwa [hos_zero g, map_zero] at ht
      let η := timeAxisEta
      have hη := timeAxisEta_mem_forwardCone4D
      have hpair := mcd_stateTubePairing0_integrable_and_continuousAt hC₀ hlaws ho4 hreal hτ g
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          osSemigroupC D τ (stateTubePairing hC₀ hlaws ho4 hreal 0 η ε g) =
            stateTubePairing hC₀ hlaws ho4 hreal 0 η (τ + ε) g := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin]
          with ε hε
        have hint : Integrable (fun x : SpacetimeN (0 + 1) ↦
            g x • tubeStateKernel hC₀ hlaws ho4 hreal 0 (stateTubeDiff 0 η ε x)) volume :=
          hpair.1 ε hε.2 hε.1
        unfold stateTubePairing
        rw [← (osSemigroupC D τ).integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [map_smul, osSemigroupC_tubeStateKernel hC₀ hlaws ho4 hreal 0 hτ
          (stateTubeDiff_mem_forwardTube hη hε.2 x)]
        congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
        fin_cases μ
        · simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta]
          ring
        all_goals simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta]
      have hcont_τ : ContinuousAt (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal 0 η t g) τ :=
        hpair.2
      have hRHS : Tendsto (fun ε : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal 0 η (τ + ε) g)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (stateTubePairing hC₀ hlaws ho4 hreal 0 η τ g)) := by
        have hc_add : Tendsto (fun ε : ℝ ↦ τ + ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 τ) := by
          have h : Tendsto (fun ε : ℝ ↦ τ + ε) (𝓝 0) (𝓝 (τ + 0)) :=
            tendsto_const_nhds.add tendsto_id
          rw [add_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        exact hcont_τ.tendsto.comp hc_add
      have heq_τ := (tendsto_nhds_unique (hLHS.congr' hev) hRHS).symm
      refine Eq.trans ?_ heq_τ
      unfold stateTubePairing
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [stateTubeDiff, shiftImagTime0, η, timeAxisEta]
    have hlim_pt : Tendsto (fun n : ℕ ↦
        ∫ x : SpacetimeN 1,
          trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1) x •
            V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))))
        atTop (𝓝 (V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp
        (hV0_cont.continuousAt (x := a_sp)) (δ / 2) (half_pos hδ)
      obtain ⟨N, hN⟩ := exists_pow_half_le (half_pos hr_b)
      refine ⟨N, fun n hn ↦ ?_⟩
      let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
      let F_v := fun x : SpacetimeN 1 ↦ V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))
      have hgn_int1 : ∫ x : SpacetimeN 1, gn x = 1 :=
        (integral_sub_right_eq_self (fun x ↦ prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x)
          a_sp).trans (integral_prodBump _ _ 1)
      have hgn_norm1 : ∫ x : SpacetimeN 1, ‖gn x‖ = 1 :=
        (integral_sub_right_eq_self (fun x ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x‖)
          a_sp).trans (integral_norm_prodBump _ _ 1)
      have hgn_supp : HasCompactSupport gn := by
        refine HasCompactSupport.intro (isCompact_closedBall a_sp ((1 / 2 : ℝ) ^ n)) fun x hx ↦ ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hx)
      have hint_gnF : Integrable (fun x : SpacetimeN 1 ↦ gn x • F_v x) volume :=
        (gn.continuous.smul hV0_cont).integrable_of_hasCompactSupport hgn_supp.smul_right
      have hint_gnC : Integrable (fun x : SpacetimeN 1 ↦ gn x • F_v a_sp) volume :=
        (gn.integrable (μ := volume)).smul_const (F_v a_sp)
      have hc_int : ∫ x : SpacetimeN 1, gn x • F_v a_sp = F_v a_sp := by
        rw [integral_smul_const, hgn_int1, one_smul]
      rw [dist_eq_norm]
      change ‖(∫ x : SpacetimeN 1, gn x • F_v x) - F_v a_sp‖ < δ
      rw [← hc_int, ← integral_sub hint_gnF hint_gnC]
      have hpow_lt : (1 / 2 : ℝ) ^ n < r_b := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN; linarith
      have hpt_bd : ∀ x : SpacetimeN 1, ‖gn x • F_v x - gn x • F_v a_sp‖ ≤ ‖gn x‖ * (δ / 2) := by
        intro x; rw [← smul_sub, norm_smul]
        by_cases hx : ‖x - a_sp‖ ≤ (1 / 2 : ℝ) ^ n
        · have hd : dist x a_sp < r_b := by rw [dist_eq_norm]; linarith
          have hlt : ‖F_v x - F_v a_sp‖ < δ / 2 := by simpa [dist_eq_norm] using hball hd
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        · have hgn0 : gn x = 0 := prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hx)
          simp only [hgn0, norm_zero, zero_mul, le_refl]
      have hle_int := norm_integral_le_of_norm_le
        ((gn.integrable (μ := volume)).norm.mul_const (δ / 2)) (Eventually.of_forall hpt_bd)
      rw [integral_mul_const, hgn_norm1, one_mul] at hle_int
      linarith
    have hV0_asp : V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))) = 0 :=
      tendsto_nhds_unique hlim_pt
        (tendsto_const_nhds.congr fun n ↦ (hg_int_zero _).symm)
    have hcfg_eq : shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ)) =
        stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y) := by
      funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [shiftImagTime0, stateWickDiff, a_sp, timeVec, spaceVec]
    rwa [← hcfg_eq]
  intro ζ hζ
  have h_inner_zero : ∀ ψ : OSHilbertC D, ⟪ψ, V0 ζ⟫_ℂ = 0 := by
    intro ψ
    have hd_on : DifferentiableOn ℂ (fun w : Fin 1 → Fin 4 → ℂ ↦ ⟪ψ, V0 w⟫_ℂ)
        (ForwardTubeSet 1) :=
      (innerSL ℂ ψ).differentiable.comp_differentiableOn
        (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal 0)
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (H := fun w : Fin 1 → Fin 4 → ℂ ↦ ⟪ψ, V0 w⟫_ℂ)
      (fun j₀ μ₀ ζ₀ hζ₀ ↦ tubeFn_coord_differentiableAt_of_differentiableOn hd_on j₀ μ₀ ζ₀ hζ₀)
      (fun τ y hτ ↦ ?_) ζ hζ
    have hpt : (fun j : Fin 1 ↦ wickVec4 (τ j) (y j)) =
        stateWickDiff 0 (fun _ ↦ timeVec (τ 0) + spaceVec (fun k ↦ y 0 k.succ)) := by
      funext j μ; fin_cases j; fin_cases μ <;> simp [wickVec4, stateWickDiff, timeVec, spaceVec]
        <;> rfl
    change ⟪ψ, V0 (fun j ↦ wickVec4 (τ j) (y j))⟫_ℂ = 0
    rw [hpt, hV0_wick (τ 0) (hτ 0) (fun k ↦ y 0 k.succ), inner_zero_right]
  exact inner_self_eq_zero.mp (h_inner_zero (V0 ζ))

private lemma wightman1_and_state1_nonzero_of_pos_variance
    {C₀ C_OS : ℝ} {q_OS : ℕ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (hEuclid : EuclideanFields S C_OS q_OS)
    (hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) :
    let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
    let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
    (∀ g : SchwartzMap (SpacetimeN 1) ℂ, W 1 g = 0) ∧
    ∃ (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
      wightmanGNSState W hpos 1 (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd)) ≠ 0 := by
  intro W hpos
  let c₀ : ℂ := tubeKernel hC₀ hlaws ho4 hreal 0 0
  have hT0_const : ∀ z : Fin 0 → Fin 4 → ℂ, tubeKernel hC₀ hlaws ho4 hreal 0 z = c₀ :=
    fun z ↦ congrArg _ (Subsingleton.elim z 0)
  have hc₀_zero : c₀ = 0 := by
    let b0 : SchwartzMap Spacetime4 ℂ := cubeBump4D 1 one_pos 0
    have hb0_bdd : ∀ (k : Fin 1) (v : Spacetime4), b0 v ≠ 0 → euclidNormSq4 v ≤ (2 : ℝ) ^ 2 := by
      intro _ v hv
      have hc := cubeBump4DRaw_coord_lt_of_ne_zero one_pos hv
      rw [euclidNormSq4_eq]
      have h0 : (v 0) ^ 2 ≤ 1 := by
        have := (hc 0).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
      have h1 : (v 1) ^ 2 ≤ 1 := by
        have := (hc 1).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 1), abs_nonneg (v 1)]
      have h2 : (v 2) ^ 2 ≤ 1 := by
        have := (hc 2).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
      have h3 : (v 3) ^ 2 ≤ 1 := by
        have := (hc 3).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 3), abs_nonneg (v 3)]
      linarith
    let B₁ : OffDiagSchwartzSubmodule 1 :=
      ⟨schwartzProdOfCpt 1 2 (fun _ ↦ b0) (by norm_num) hb0_bdd,
        ⟨1, 2, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ b0) one_pos (by norm_num) hb0_bdd
          (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
    have hS1_B := hS1_zero B₁
    rw [zero_mul, (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal 0 B₁
      (fun _ _ j ↦ j.elim0)).2] at hS1_B
    have hcongr : ∀ x : SpacetimeN 1,
        B₁.1 x * tubeKernel hC₀ hlaws ho4 hreal 0 (wickDiff 0 x) = B₁.1 x * c₀ :=
      fun x ↦ by rw [hT0_const]
    simp_rw [hcongr, integral_mul_const] at hS1_B
    have hInt_pos : 0 < (∫ v : Spacetime4, (b0 v).re) :=
      integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp b0.continuous)
        (Complex.reCLM.integrable_comp b0.integrable) (fun v ↦ cubeBump4D_re_nonneg 1 one_pos 0 v)
        (cubeBump4D_re_center_pos 1 one_pos 0).ne'
    have hB1_int : ∫ x : SpacetimeN 1, B₁.1 x = ∫ v : Spacetime4, b0 v :=
      integral_prodOne 2 (by norm_num) b0 hb0_bdd
    have hB1_re : (∫ x : SpacetimeN 1, B₁.1 x).re = ∫ v : Spacetime4, (b0 v).re := by
      rw [hB1_int]; simpa using (Complex.reCLM.integral_comp_comm b0.integrable).symm
    have hB1_ne : (∫ x : SpacetimeN 1, B₁.1 x) ≠ 0 := by
      intro hz; rw [hz, Complex.zero_re] at hB1_re; linarith
    exact (mul_eq_zero.mp hS1_B).resolve_left hB1_ne
  have hW1_zero : ∀ g : SchwartzMap (SpacetimeN 1) ℂ, W 1 g = 0 := by
    intro g
    have hbdry := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal 0 timeAxisEta_mem_forwardCone4D g
    have h0_ε : ∀ ε : ℝ, (∫ x : SpacetimeN 1,
        g x * tubeKernel hC₀ hlaws ho4 hreal 0 (minkowskiTubeDiff 0 timeAxisEta ε x)) = 0 :=
      fun ε ↦ by simp_rw [hT0_const, hc₀_zero, mul_zero, integral_zero]
    simp_rw [h0_ε] at hbdry
    exact tendsto_nhds_unique hbdry tendsto_const_nhds
  refine ⟨hW1_zero, ?_⟩
  by_contra h_all_zero
  push Not at h_all_zero
  have hst1_zero : ∀ g : SchwartzMap (SpacetimeN 1) ℂ, wightmanGNSState W hpos 1 g = 0 := by
    have hcpt : ∀ P ∈ CptProdSchwartzSet 1, wightmanGNSState W hpos 1 P = 0 := by
      rintro _ ⟨R, hR, f_tup, hf_tup, rfl⟩
      have heq : schwartzProdOfCpt 1 R f_tup hR hf_tup =
          schwartzProdOfCpt 1 R (fun _ ↦ f_tup 0) hR (fun _ ↦ hf_tup 0) := by
        ext x; rw [schwartzProdOfCpt_apply, schwartzProdOfCpt_apply]
        exact Finset.prod_congr rfl fun k _ ↦ by fin_cases k; rfl
      rw [heq]; exact h_all_zero R hR (f_tup 0) (hf_tup 0)
    have hspan : ∀ Q ∈ Submodule.span ℂ (CptProdSchwartzSet 1), wightmanGNSState W hpos 1 Q = 0 :=
      fun Q hQ ↦ Submodule.span_induction (p := fun x _ ↦ wightmanGNSState W hpos 1 x = 0)
        hcpt (map_zero _) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hQ
    intro g
    exact (isClosed_eq (wightmanGNSState W hpos 1).continuous
      continuous_const).closure_subset_iff.mpr hspan (dense_span_schwartzProdOfCpt 1 g)
  have hos_zero : ∀ g : SchwartzMap (SpacetimeN 1) ℂ,
      osWightmanStateSucc hC₀ hlaws ho4 hreal 0 g = 0 := by
    intro g
    have hJ := wightmanGNS_isometry_state hC₀ hlaws ho4 hreal 1 g
    rw [hst1_zero g, map_zero] at hJ
    exact hJ.symm
  have hV0_zero : ∀ {ζ : Fin 1 → Fin 4 → ℂ}, ζ ∈ ForwardTubeSet 1 →
      tubeStateKernel hC₀ hlaws ho4 hreal 0 ζ = 0 :=
    tubeStateKernel0_zero_of_osState0_zero hC₀ hlaws ho4 hreal hos_zero
  have hT1_zero : ∀ {w : Fin 1 → Fin 4 → ℂ}, w ∈ ForwardTubeSet 1 →
      tubeKernel hC₀ hlaws ho4 hreal 1 w = 0 := by
    intro w hw
    let ε₀ : ℝ := coneGap4D (imVec4 (w 0)) / 4
    have hgap_w : 0 < coneGap4D (imVec4 (w 0)) := coneGap4D_pos (hw 0)
    have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
    let ζ₁ : Fin 1 → Fin 4 → ℂ := fun _ μ ↦ if μ = 0 then Complex.I * ((ε₀ : ℝ) : ℂ) else 0
    let ζ₂ : Fin 1 → Fin 4 → ℂ :=
      fun _ μ ↦ if μ = 0 then w 0 0 - Complex.I * ((ε₀ : ℝ) : ℂ) else w 0 μ
    have hζ₁ : ζ₁ ∈ ForwardTubeSet 1 := fun _ ↦ by
      have him : imVec4 (ζ₁ 0) = timeVec ε₀ := by
        funext μ; fin_cases μ <;> simp [imVec4, ζ₁, timeVec]
      change imVec4 (ζ₁ 0) ∈ ForwardCone4D; rw [him]
      exact mcd_timeVec_mem_forwardCone4D hε₀
    have hζ₂ : ζ₂ ∈ ForwardTubeSet 1 := fun _ ↦ by
      change imVec4 (ζ₂ 0) ∈ ForwardCone4D
      rw [← eucl_im_lt_iff_mem_forwardCone]
      have heucl_eq : (fun k : Fin 3 ↦ (ζ₂ 0 k.succ).im) = fun k : Fin 3 ↦ (w 0 k.succ).im := by
        funext k; simp [ζ₂, Fin.succ_ne_zero]
      have him0 : (ζ₂ 0 0).im = (w 0 0).im - ε₀ := by simp [ζ₂]
      have hcg_eq : coneGap4D (imVec4 (w 0)) =
          (w 0 0).im - eucl (fun k : Fin 3 ↦ (w 0 k.succ).im) := by
        unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
      rw [heucl_eq, him0]; dsimp [ε₀]; linarith
    have hseam : seamJoin 0 0 ζ₁ ζ₂ = w := by
      funext j μ; fin_cases j
      change seamJoin 0 0 ζ₁ ζ₂ 0 μ = w 0 μ
      have hs : seamJoin 0 0 ζ₁ ζ₂ 0 μ = ζ₂ 0 μ - star (ζ₁ 0 μ) := by unfold seamJoin; simp
      rw [hs]; by_cases hμ : μ = 0 <;> simp [ζ₁, ζ₂, hμ]
    have hinn := inner_tubeStateKernel_eq_tubeKernel hC₀ hlaws ho4 hreal 0 0 hζ₁ hζ₂
    rw [hseam, hV0_zero hζ₁, hV0_zero hζ₂, inner_zero_left] at hinn
    exact hinn.symm
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hvar⟩ := hEuclid.2.2.2.2.2.2.2
  let F₂ : OffDiagSchwartzSubmodule 2 := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
  have hord₂ : ∀ x : SpacetimeN 2, F₂.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 := by
    intro x hx j; fin_cases j
    dsimp [F₂] at hx; rw [reflPair_apply] at hx
    have hx0 : f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero, zero_mul])
    have hx1 : f (x 1) ≠ 0 := right_ne_zero_of_mul hx
    have h0_le : t₀ ≤ -(x 0 0) := by simpa [timeReflEquiv4] using hf_pos _ hx0
    have h1_le : t₀ ≤ x 1 0 := hf_pos (x 1) hx1
    change 0 < x 1 0 - x 0 0; linarith
  have hS2_zero : S 2 F₂ = 0 := by
    rw [(tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal 1 F₂ hord₂).2]
    have hcongr : ∀ x : SpacetimeN 2,
        F₂.1 x * tubeKernel hC₀ hlaws ho4 hreal 1 (wickDiff 1 x) = 0 := fun x ↦ by
      by_cases hx : F₂.1 x = 0
      · simp [hx]
      · have hw_mem : wickDiff 1 x ∈ ForwardTubeSet 1 := wickDiff_mem_forwardTubeSet (hord₂ x hx)
        rw [hT1_zero hw_mem, mul_zero]
    simp_rw [hcongr, integral_zero]
  let F₁ : OffDiagSchwartzSubmodule 1 :=
    ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
      ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
        (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
  change 0 < (S 2 F₂).re - ‖S 1 F₁‖ ^ 2 at hvar
  rw [hS2_zero, hS1_zero F₁, zero_mul, norm_zero, zero_pow two_ne_zero, Complex.zero_re,
    sub_zero] at hvar
  exact lt_irrefl 0 hvar

/-- **Unconditional `0^{++}` Glueball Excitation Discharge
    (`MCD3g`, `excited_scalar0pp_of_pos_variance`):**
    Discharges `hExcited_scalar0pp` on `mcGNSChannelState` directly from positive Euclidean variance
    `hEuclid` and centered 1-point vanishing `hS1_zero`. -/
theorem excited_scalar0pp_of_pos_variance
    {C₀ C_OS : ℝ} {q_OS : ℕ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (hEuclid : EuclideanFields S C_OS q_OS)
    (hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hTube_scalar_eq : ∀ m : ℕ,
      tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) = tubeKernel hC₀ hlaws ho4 hreal m)
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    let Ω_f := mcGNSVacuum (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_f, ch (embedTag4D .scalar0pp) f⟫_ℂ = 0 ∧
      ch (embedTag4D .scalar0pp) f ≠ 0 := by
  intro ch Ω_f
  let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
  let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly
  have hW_scal : ∀ n : ℕ, W_mix n (fun _ ↦ embedTag4D .scalar0pp) = W n := fun n ↦ by
    ext F
    cases n with
    | zero => exact (hbdry.1 _ F).trans (wightmanOfOffDiag_zero hC₀ hlaws ho4 hreal F).symm
    | succ m =>
      have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
        timeAxisEta_mem_forwardCone4D F
      rw [hTube_scalar_eq m] at h1
      have h2 := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m timeAxisEta_mem_forwardCone4D F
      exact tendsto_nhds_unique h1 h2
  obtain ⟨hW1_zero, R, hR, f, hf_bdd, hst_ne⟩ :=
    wightman1_and_state1_nonzero_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hS1_zero
  refine ⟨R, hR, f, hf_bdd, ?_, ?_⟩
  · rw [mcGNSChannelState_vacuum_inner W_mix hpos_W (embedTag4D .scalar0pp) R hR f hf_bdd]
    have hc1 : (![embedTag4D .scalar0pp] : Fin 1 → FullChannelIdx4D) =
        fun _ ↦ embedTag4D .scalar0pp := by funext i; fin_cases i; rfl
    rw [hc1, hW_scal 1]
    exact hW1_zero _
  · intro hch_zero
    have hinn_mc := mcGNSChannelState_inner W_mix hpos_W (embedTag4D .scalar0pp)
      (embedTag4D .scalar0pp) R hR f f hf_bdd hf_bdd
    rw [hch_zero, inner_zero_left] at hinn_mc
    have hc2 : (![embedTag4D .scalar0pp, embedTag4D .scalar0pp] : Fin 2 → FullChannelIdx4D) =
        fun _ ↦ embedTag4D .scalar0pp := by funext i; fin_cases i <;> rfl
    rw [hc2, hW_scal 2] at hinn_mc
    let F₁ := schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd)
    have hprod_eq : schwartzProdOfCpt 2 R
        (starRevAppend (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)) hR
        (starRevAppend_bdd (fun _ : Fin 1 ↦ hf_bdd) (fun _ : Fin 1 ↦ hf_bdd)) =
        schwartzStarRevProd 1 1 F₁ F₁ :=
      (schwartzStarRevProd_prodOfCpt 1 1 R hR (fun _ ↦ f) (fun _ ↦ f)
        (fun _ ↦ hf_bdd) (fun _ ↦ hf_bdd)).symm
    rw [hprod_eq, ← wightmanGNSState_inner_general W hpos 1 1 F₁ F₁] at hinn_mc
    exact hst_ne (inner_self_eq_zero.mp hinn_mc.symm)

private lemma rescaledCubeField_reflAxis3_even
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β : ℝ) (M : ℕ) [NeZero M] (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    rescaledCubeField C Z β (cube4 M) (cellReflAxis 3 x) (actConfIso G (reflAxis 3) U) =
      rescaledCubeField C Z β (cube4 M) x U := by
  unfold rescaledCubeField aff
  rw [plaqCubeCellField_reflAxis_even 3 C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv x U]

private lemma idxSite_cellIdx_reflAxis3_ae
    (M : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x : SpacetimeN 2 ∂volume, ∀ i : Fin 2,
      idxSite (cube4 M) (cellIdx a 2 (o4EquivN 2 (SignedPerm4.toOrthogonal (reflAxis 3)) x) i) =
        cellReflAxis 3 (idxSite (cube4 M) (cellIdx a 2 x i)) := by
  have hae : ∀ᵐ x : SpacetimeN 2 ∂volume, ∀ (i : Fin 2) (j : ℤ), x i 3 ≠ (j : ℝ) * a := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 2 ↦ (volume : Measure Spacetime4)) i).ae
      (Measure.ae_eval_ne (fun _ : Fin 4 ↦ (volume : Measure ℝ)) 3 ((j : ℝ) * a))
  filter_upwards [hae] with x hx i
  funext μ
  have hmul : ∀ ν : Fin 4,
      o4EquivN 2 (SignedPerm4.toOrthogonal (reflAxis 3)) x i ν =
        if ν = 3 then -(x i 3) else x i ν := by
    intro ν
    change Matrix.mulVec (SignedPerm4.toOrthogonal (reflAxis 3)).1 (x i) ν = _
    fin_cases ν <;>
      simp [SignedPerm4.toOrthogonal, SignedPerm4.toMatrix, reflAxis, Matrix.mulVec, dotProduct]
  by_cases hμ : μ = 3
  · subst hμ
    simp only [idxSite, cellIdx, hmul 3, ↓reduceIte, cellReflAxis, Function.update_self]
    rw [floor_neg_div_of_not_int ha (hx i)]
    push_cast; ring
  · simp only [idxSite, cellIdx, hmul μ, hμ, ↓reduceIte, cellReflAxis, ne_eq, not_false_eq_true,
      Function.update_of_ne]

/-- **Unconditional `0^{++}`–`0^{-+}` Parity Superselection Orthogonality
    (`MCD3h`, `parity_orthog_of_lattice_reflAxis3_and_so3`):**
    Combines finite-torus spatial reflection `reflAxis 3` (`plaqCubeCellField_reflAxis_even` vs
    `plaqDualPseudoscalarField_reflAxis_neg`) with continuum spatial `SO(3)` rotational invariance
    to construct for EVERY Wick vector `(τ, y)` (`0 < τ 0`) an explicit spatial Householder
    reflection `Q_y ∈ {1} × O(3)` (`det Q_y = -1`) fixing `(τ, y)` and negating
    `S_mix 2 ![.scalar0pp, .pseudoscalar0mp]`, proving `⟪ch .scalar0pp f, ch .pseudoscalar0mp g⟫_ℂ
    = 0` for all `f, g`! -/
theorem parity_orthog_of_lattice_reflAxis3_and_so3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat Z_0pp : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (P : CurvatureRenormTower4D)
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat
            (fun k ↦ rescaledCubeField C (Z_0pp k) (β_lat k) (cube4 (N_lat k))) P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    ∀ f g : SchwartzMap Spacetime4 ℂ,
      ⟪ch (embedTag4D .scalar0pp) f, ch (embedTag4D .pseudoscalar0mp) g⟫_ℂ = 0 := by
  intro ch
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
  let ξ_sp : Fin 2 → FullChannelIdx4D := ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
  let Q3 : Matrix.orthogonalGroup (Fin 4) ℝ := SignedPerm4.toOrthogonal (reflAxis 3)
  have hQ3_sq : Q3 * Q3 = 1 := by
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Q3, SignedPerm4.toOrthogonal, SignedPerm4.toMatrix, reflAxis, Matrix.mul_apply]
  have hQ3_inv : Q3⁻¹ = Q3 := inv_eq_of_mul_eq_one_right hQ3_sq
  have hS_refl3 : ∀ F : OffDiagSchwartzSubmodule 2,
      S_mix 2 ξ_sp (offDiagO4N 2 Q3 F) = -S_mix 2 ξ_sp F := by
    intro F
    have hlat_odd : ∀ m : ℕ,
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 2
          (fun r ↦ latticeChannelObs4D C R_aux N_lat
            (fun k ↦ rescaledCubeField C (Z_0pp k) (β_lat k) (cube4 (N_lat k))) P (ξ_sp r) m)
          (offDiagO4N 2 Q3 F).1 =
        -latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 2
          (fun r ↦ latticeChannelObs4D C R_aux N_lat
            (fun k ↦ rescaledCubeField C (Z_0pp k) (β_lat k) (cube4 (N_lat k)))
            P (ξ_sp r) m) F.1 := by
      intro m
      rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
        ← integral_neg]
      have hmp := measurePreserving_o4EquivN 2 Q3
      rw [← hmp.integral_comp' (f := (o4EquivN 2 Q3).toHomeomorph.toMeasurableEquiv)]
      refine integral_congr_ae ?_
      filter_upwards [idxSite_cellIdx_reflAxis3_ae (N_lat m) (ha_pos m)] with x hx
      have hF_x : (offDiagO4N 2 Q3 F).1 (o4EquivN 2 Q3 x) = F.1 x := by
        change F.1 (o4EquivN 2 Q3 (o4EquivN 2 Q3 x)) = F.1 x
        congr 1; ext i μ
        change Matrix.mulVec Q3.1 (Matrix.mulVec Q3.1 (x i)) μ = x i μ
        rw [Matrix.mulVec_mulVec, show Q3.1 * Q3.1 = 1 from congrArg Subtype.val hQ3_sq,
          Matrix.one_mulVec]
      have hcorr_odd : latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 2
            (fun r ↦ latticeChannelObs4D C R_aux N_lat
              (fun k ↦ rescaledCubeField C (Z_0pp k) (β_lat k) (cube4 (N_lat k))) P (ξ_sp r) m)
            (o4EquivN 2 Q3 x) =
          -latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 2
            (fun r ↦ latticeChannelObs4D C R_aux N_lat
              (fun k ↦ rescaledCubeField C (Z_0pp k) (β_lat k) (cube4 (N_lat k)))
              P (ξ_sp r) m) x := by
        have hx' : ∀ i : Fin 2,
            idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 (o4EquivN 2 Q3 x) i) =
              cellReflAxis 3 (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x i)) := hx
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        simp only [Fin.prod_univ_two, hx' 0, hx' 1, ξ_sp, Matrix.cons_val_zero,
          Matrix.cons_val_one, latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply]
        have h_iso := ymExpect4D_actConfIso G (reflAxis 3) C.wilsonPlaq_conj C.wilsonPlaq_inv
          (β_lat m)
          (fun U : Link4D (cube4 (N_lat m)) → G ↦
            rescaledCubeField C (Z_0pp m) (β_lat m) (cube4 (N_lat m))
              (cellReflAxis 3 (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 0))) U *
            (P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq
              (cellReflAxis 3 (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 1))) U))
        change ymExpect4D G C.wilsonPlaq (β_lat m) (fun _ ↦ N_lat m) _ =
          -ymExpect4D G C.wilsonPlaq (β_lat m) (fun _ ↦ N_lat m) _
        rw [← h_iso]
        have hpt_U : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            rescaledCubeField C (Z_0pp m) (β_lat m) (cube4 (N_lat m))
              (cellReflAxis 3 (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 0)))
              (actConfIso G (reflAxis 3) U) *
            (P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq
              (cellReflAxis 3 (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 1)))
              (actConfIso G (reflAxis 3) U))) =
            fun U ↦ -(rescaledCubeField C (Z_0pp m) (β_lat m) (cube4 (N_lat m))
              (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 0)) U *
              (P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq
                (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 1)) U)) := by
          funext U
          rw [rescaledCubeField_reflAxis3_even C,
            plaqDualPseudoscalarField_reflAxis_neg 3 C.wilsonPlaq C.wilsonPlaq_conj
              C.wilsonPlaq_inv]
          ring
        exact (congrArg (ymExpect4D G C.wilsonPlaq (β_lat m) (fun _ ↦ N_lat m)) hpt_U).trans
          (ymExpect4D_neg G C.wilsonPlaq (β_lat m) (fun _ ↦ N_lat m) _)
      have hx_eq : (o4EquivN 2 Q3).toHomeomorph.toMeasurableEquiv x = o4EquivN 2 Q3 x := rfl
      rw [hx_eq, hF_x, hcorr_odd, Complex.ofReal_neg, mul_neg]
    exact tendsto_nhds_unique (hLat_mix 2 ξ_sp (offDiagO4N 2 Q3 F))
      ((hLat_mix 2 ξ_sp F).neg.congr fun m ↦ (hlat_odd m).symm)
  have htube_zero : ∀ ζ ∈ ForwardTubeSet 1, tubeFn_mixed 1 ξ_sp ζ = 0 := by
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (fun j₀ μ₀ ζ₀ hζ₀ ↦
        tubeFn_coord_differentiableAt_of_differentiableOn (hHolo 1 ξ_sp) j₀ μ₀ ζ₀ hζ₀) ?_
    intro τ y hτ
    obtain ⟨R, hR_align⟩ := so3AlignAxis0 (fun k : Fin 3 ↦ y 0 k.succ)
    let Q_y : Matrix.orthogonalGroup (Fin 4) ℝ :=
      blockSO3Orthogonal R⁻¹ * Q3 * blockSO3Orthogonal R
    have hQy_inv : Q_y⁻¹ = Q_y := by
      dsimp only [Q_y]
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, hQ3_inv]
      have hb1 : (blockSO3Orthogonal R)⁻¹ = blockSO3Orthogonal R⁻¹ := by
        apply Subtype.ext
        have hmul : R⁻¹.1 * R.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel R)
        have ho : R.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := R.2.1
        rw [Matrix.mem_orthogonalGroup_iff] at ho
        change (blockSO3Orthogonal R)⁻¹.1 = blockSO3Mat R⁻¹.1
        have hso4 : (blockSO3Orthogonal R)⁻¹.1 = (blockSO3Mat R.1).transpose :=
          left_inv_eq_right_inv (Subtype.ext_iff.mp (inv_mul_cancel (blockSO3Orthogonal R)))
            ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp (blockSO3Orthogonal R).2)
        rw [hso4, blockSO3Mat_transpose, left_inv_eq_right_inv hmul ho]
      have hb2 : (blockSO3Orthogonal R⁻¹)⁻¹ = blockSO3Orthogonal R := by
        rw [← hb1, inv_inv]
      rw [hb1, hb2, mul_assoc]
    have hQy_zero : ∀ v : Spacetime4, Matrix.mulVec Q_y.1 v 0 = v 0 := by
      intro v
      change Matrix.mulVec (blockSO3Mat R⁻¹.1 * Q3.1 * blockSO3Mat R.1) v 0 = v 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockSO3Mat_mulVec_zero,
        ← Matrix.mulVec_mulVec]
      have hQ3_0 : ∀ w : Spacetime4, Matrix.mulVec Q3.1 w 0 = w 0 := fun w ↦ by
        simp [Q3, SignedPerm4.toOrthogonal, SignedPerm4.toMatrix, reflAxis, Matrix.mulVec,
          dotProduct]
      rw [hQ3_0, blockSO3Mat_mulVec_zero]
    have hS_Qy : ∀ F : OffDiagSchwartzSubmodule 2,
        S_mix 2 ξ_sp (offDiagO4N 2 Q_y F) = -S_mix 2 ξ_sp F := by
      intro F
      dsimp only [Q_y]
      rw [offDiagO4N_mul, offDiagO4N_mul, hSO3_sp R, hS_refl3, hSO3_sp R⁻¹]
    let x₀ : SpacetimeN 2 := cumSpacetime 1 τ y
    have hx₀_diff : x₀ 1 0 - x₀ 0 0 = τ 0 := by
      have hd := cumSpacetime_diff 1 τ y 0 0
      simp only [↓reduceIte, Fin.succ_zero_eq_one, Fin.castSucc_zero] at hd
      exact hd
    have hx₀_fix : o4EquivN 2 Q_y x₀ = x₀ := by
      ext i μ
      fin_cases i
      · change Matrix.mulVec Q_y.1 0 μ = 0; rw [Matrix.mulVec_zero]; rfl
      · change Matrix.mulVec Q_y.1 (x₀ 1) μ = x₀ 1 μ
        refine Fin.cases (hQy_zero (x₀ 1)) (fun k ↦ ?_) μ
        have hx1_sp : (fun j : Fin 3 ↦ x₀ 1 j.succ) = fun j : Fin 3 ↦ y 0 j.succ := by
          funext j
          have hd := cumSpacetime_diff 1 τ y 0 j.succ
          have hx0_0 : x₀ 0 j.succ = 0 := rfl
          simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_zero_eq_one, Fin.castSucc_zero] at hd
          dsimp [x₀] at hx0_0 ⊢; linarith
        change Matrix.mulVec (blockSO3Mat R⁻¹.1 * Q3.1 * blockSO3Mat R.1) (x₀ 1) k.succ =
          x₀ 1 k.succ
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockSO3Mat_mulVec_succ,
          ← Matrix.mulVec_mulVec]
        have hmid : (fun j : Fin 3 ↦ Matrix.mulVec Q3.1 (Matrix.mulVec (blockSO3Mat R.1) (x₀ 1))
            j.succ) = Matrix.mulVec R.1 (fun j : Fin 3 ↦ x₀ 1 j.succ) := by
          have hr_vec : Matrix.mulVec R.1 (fun j : Fin 3 ↦ x₀ 1 j.succ) =
              ![Real.sqrt ((y 0 1) ^ 2 + (y 0 2) ^ 2 + (y 0 3) ^ 2), 0, 0] := by
            rw [hx1_sp]; exact hR_align
          funext j
          have hQ3_succ : Matrix.mulVec Q3.1 (Matrix.mulVec (blockSO3Mat R.1) (x₀ 1)) j.succ =
              (if j.succ = 3 then -1 else 1) *
                Matrix.mulVec R.1 (fun a : Fin 3 ↦ x₀ 1 a.succ) j := by
            rw [← blockSO3Mat_mulVec_succ]
            fin_cases j <;>
              simp [Q3, SignedPerm4.toOrthogonal, SignedPerm4.toMatrix, reflAxis, Matrix.mulVec,
                dotProduct, Fin.sum_univ_four]
          rw [hQ3_succ, hr_vec]
          fin_cases j <;> simp
        rw [hmid, Matrix.mulVec_mulVec]
        have hinv_R : R⁻¹.1 * R.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel R)
        rw [hinv_R, Matrix.one_mulVec]
    -- Define `K_sum x := T(wickDiff 1 x) + T(wickDiff 1 (o4EquivN 2 Q_y x))`:
    let K_sum : SpacetimeN 2 → ℂ := fun x ↦
      tubeFn_mixed 1 ξ_sp (wickDiff 1 x) + tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))
    have hU_open : IsOpen {x : SpacetimeN 2 | 0 < x 1 0 - x 0 0} :=
      isOpen_lt continuous_const (by fun_prop)
    have hx₀_ord : 0 < x₀ 1 0 - x₀ 0 0 := by rw [hx₀_diff]; exact hτ 0
    have hT_cont_on : ContinuousOn (fun x : SpacetimeN 2 ↦ tubeFn_mixed 1 ξ_sp (wickDiff 1 x))
        {x : SpacetimeN 2 | 0 < x 1 0 - x 0 0} :=
      (hHolo 1 ξ_sp).continuousOn.comp (continuous_wickDiff 1).continuousOn fun x hx ↦
        wickDiff_mem_forwardTubeSet fun j ↦ by
          obtain rfl : j = 0 := Subsingleton.elim j 0
          exact hx
    have hK_cont_at : ContinuousAt K_sum x₀ := by
      have hc1 : ContinuousAt (fun x : SpacetimeN 2 ↦ tubeFn_mixed 1 ξ_sp (wickDiff 1 x)) x₀ :=
        hT_cont_on.continuousAt (hU_open.mem_nhds hx₀_ord)
      have hc2 : ContinuousAt
          (fun x : SpacetimeN 2 ↦ tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))) x₀ := by
        have hc_at : ContinuousAt (fun x : SpacetimeN 2 ↦ tubeFn_mixed 1 ξ_sp (wickDiff 1 x))
            (o4EquivN 2 Q_y x₀) := by
          rw [hx₀_fix]; exact hc1
        exact hc_at.comp (o4EquivN 2 Q_y).continuous.continuousAt
      exact hc1.add hc2
    -- Vanishing of `∫ G_s.1 x * K_sum x` on every time-gapped `G_s`:
    have hK_int_zero : ∀ (G_s : OffDiagSchwartzSubmodule 2) {τ₀ : ℝ}, 0 < τ₀ →
        (∀ x : SpacetimeN 2, G_s.1 x ≠ 0 → τ₀ ≤ x 1 0 - x 0 0) →
        (∫ x : SpacetimeN 2, G_s.1 x * K_sum x) = 0 := by
      intro G_s τ₀ hτ₀ hgap
      have hgap_Qy : ∀ x : SpacetimeN 2, (offDiagO4N 2 Q_y G_s).1 x ≠ 0 → τ₀ ≤ x 1 0 - x 0 0 := by
        intro x hx
        have hg := hgap (o4EquivN 2 Q_y x) hx
        have h1 : o4EquivN 2 Q_y x 1 0 = x 1 0 := hQy_zero (x 1)
        have h0 : o4EquivN 2 Q_y x 0 0 = x 0 0 := hQy_zero (x 0)
        rwa [h1, h0] at hg
      have hord : ∀ x : SpacetimeN 2, G_s.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 :=
        fun x hx j ↦ by fin_cases j; exact lt_of_lt_of_le hτ₀ (hgap x hx)
      have hord_Qy : ∀ x : SpacetimeN 2, (offDiagO4N 2 Q_y G_s).1 x ≠ 0 →
          ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 :=
        fun x hx j ↦ by fin_cases j; exact lt_of_lt_of_le hτ₀ (hgap_Qy x hx)
      have hint1 := integrable_offDiag_mul_wick_of_gap (hHolo 1 ξ_sp) G_s hτ₀
        (fun x hx j ↦ by fin_cases j; exact hgap x hx)
      have hmp := measurePreserving_o4EquivN 2 Q_y
      have hint2_chg := integrable_offDiag_mul_wick_of_gap (hHolo 1 ξ_sp) (offDiagO4N 2 Q_y G_s)
        hτ₀ (fun x hx j ↦ by fin_cases j; exact hgap_Qy x hx)
      have hpt_Qy : (fun x : SpacetimeN 2 ↦
            G_s.1 x * tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))) =
          (fun y : SpacetimeN 2 ↦
            (offDiagO4N 2 Q_y G_s).1 y * tubeFn_mixed 1 ξ_sp (wickDiff 1 y)) ∘
            (o4EquivN 2 Q_y).toHomeomorph.toMeasurableEquiv := by
        funext x
        change G_s.1 x * _ = G_s.1 (o4EquivN 2 Q_y (o4EquivN 2 Q_y x)) * _
        have hinv_sq : Q_y * Q_y = 1 := mul_eq_one_iff_inv_eq.mpr hQy_inv
        congr 2; ext i μ
        change x i μ = Matrix.mulVec Q_y.1 (Matrix.mulVec Q_y.1 (x i)) μ
        rw [Matrix.mulVec_mulVec, show Q_y.1 * Q_y.1 = 1 from congrArg Subtype.val hinv_sq,
          Matrix.one_mulVec]
      have hint2 : Integrable (fun x : SpacetimeN 2 ↦
          G_s.1 x * tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))) volume := by
        rw [hpt_Qy]
        exact hmp.integrable_comp_of_integrable hint2_chg
      have hsplit_K : ∀ x : SpacetimeN 2, G_s.1 x * K_sum x =
          G_s.1 x * tubeFn_mixed 1 ξ_sp (wickDiff 1 x) +
            G_s.1 x * tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x)) :=
        fun _ ↦ mul_add _ _ _
      simp_rw [hsplit_K]
      rw [integral_add hint1 hint2]
      have hint2_eq : (∫ x : SpacetimeN 2,
            G_s.1 x * tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))) =
          ∫ y : SpacetimeN 2,
            (offDiagO4N 2 Q_y G_s).1 y * tubeFn_mixed 1 ξ_sp (wickDiff 1 y) := by
        conv_lhs => rw [hpt_Qy]
        exact hmp.integral_comp' (f := (o4EquivN 2 Q_y).toHomeomorph.toMeasurableEquiv)
          (fun y : SpacetimeN 2 ↦
            (offDiagO4N 2 Q_y G_s).1 y * tubeFn_mixed 1 ξ_sp (wickDiff 1 y))
      rw [hint2_eq, ← hBridge 1 ξ_sp G_s hord, ← hBridge 1 ξ_sp (offDiagO4N 2 Q_y G_s) hord_Qy,
        hS_Qy G_s, mul_neg, add_neg_cancel]
    -- Approximate identity `trS x₀ (prodBump (2^{-n}) _ 2)` evaluates `K_sum x₀ = 0`!
    let τ_m : ℝ := min 1 (τ 0)
    have hτ_m_pos : 0 < τ_m := lt_min one_pos (hτ 0)
    have hx₀_sep : ∀ i j : Fin 2, i ≠ j → τ_m ^ 2 ≤ euclidNormSq4 (x₀ i - x₀ j) := by
      intro i j hij
      have h0_le : (x₀ i 0 - x₀ j 0) ^ 2 ≤ euclidNormSq4 (x₀ i - x₀ j) := by
        rw [euclidNormSq4_eq]; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (x₀ i 1 - x₀ j 1), sq_nonneg (x₀ i 2 - x₀ j 2),
          sq_nonneg (x₀ i 3 - x₀ j 3)]
      have hle_τ : τ_m ≤ τ 0 := min_le_right 1 (τ 0)
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have hsq : τ_m ^ 2 ≤ (x₀ 0 0 - x₀ 1 0) ^ 2 := by
          rw [show x₀ 0 0 - x₀ 1 0 = -(τ 0) by linarith [hx₀_diff], neg_sq]
          exact pow_le_pow_left₀ hτ_m_pos.le hle_τ 2
        exact hsq.trans h0_le
      · have hsq : τ_m ^ 2 ≤ (x₀ 1 0 - x₀ 0 0) ^ 2 := by
          rw [hx₀_diff]
          exact pow_le_pow_left₀ hτ_m_pos.le hle_τ 2
        exact hsq.trans h0_le
      · exact (hij rfl).elim
    obtain ⟨N₀, hN₀⟩ := exists_pow_half_le (by positivity : 0 < τ_m / 4)
    have hgn_gap : ∀ {n : ℕ}, N₀ ≤ n →
        let gn := trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 2)
        gn ∈ OffDiagSchwartzSubmodule 2 ∧
        ∀ x : SpacetimeN 2, gn x ≠ 0 → τ_m / 2 ≤ x 1 0 - x 0 0 := by
      intro n hn gn
      have hpow_τ : 4 * (1 / 2 : ℝ) ^ n ≤ τ_m := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN₀
        linarith
      refine ⟨(mem_shellS.mp (mem_shellS_of_near hτ_m_pos (pow_half_pos n) hpow_τ hx₀_sep
        (fun x hx k ↦ near_of_trS_prodBump_ne_zero (pow_half_pos n) hx k))).1, fun x hx ↦ ?_⟩
      have ha := near_of_trS_prodBump_ne_zero (pow_half_pos n) hx 1
      have hb := near_of_trS_prodBump_ne_zero (pow_half_pos n) hx 0
      have ha0 : (x 1 0 - x₀ 1 0) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
        rw [euclidNormSq4_eq] at ha; simp only [Pi.sub_apply] at ha
        nlinarith [sq_nonneg (x 1 1 - x₀ 1 1), sq_nonneg (x 1 2 - x₀ 1 2),
          sq_nonneg (x 1 3 - x₀ 1 3)]
      have hb0 : (x 0 0 - x₀ 0 0) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
        rw [euclidNormSq4_eq] at hb; simp only [Pi.sub_apply] at hb
        nlinarith [sq_nonneg (x 0 1 - x₀ 0 1), sq_nonneg (x 0 2 - x₀ 0 2),
          sq_nonneg (x 0 3 - x₀ 0 3)]
      have ha_abs := abs_le_of_sq_le_sq ha0 (pow_half_pos n).le
      have hb_abs := abs_le_of_sq_le_sq hb0 (pow_half_pos n).le
      have hτm_le : τ_m ≤ τ 0 := min_le_right 1 (τ 0)
      linarith [abs_le.mp ha_abs, abs_le.mp hb_abs, hτm_le, hx₀_diff]
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x : SpacetimeN 2,
        trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 2) x * K_sum x)
        atTop (𝓝 (K_sum x₀)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp hK_cont_at (δ / 2) (half_pos hδ)
      obtain ⟨N₁, hN₁⟩ := exists_pow_half_le (half_pos hr_b)
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      let gn := trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 2)
      obtain ⟨hmem_gn, hgap_gn⟩ := hgn_gap ((le_max_left N₀ N₁).trans hn)
      let G_n : OffDiagSchwartzSubmodule 2 := ⟨gn, hmem_gn⟩
      have hgap_Qy : ∀ x : SpacetimeN 2,
          (offDiagO4N 2 Q_y G_n).1 x ≠ 0 → τ_m / 2 ≤ x 1 0 - x 0 0 := by
        intro x hx
        have hg := hgap_gn (o4EquivN 2 Q_y x) hx
        have h1 : o4EquivN 2 Q_y x 1 0 = x 1 0 := hQy_zero (x 1)
        have h0 : o4EquivN 2 Q_y x 0 0 = x 0 0 := hQy_zero (x 0)
        rwa [h1, h0] at hg
      have hint1 := integrable_offDiag_mul_wick_of_gap (hHolo 1 ξ_sp) G_n (half_pos hτ_m_pos)
        (fun x hx j ↦ by fin_cases j; exact hgap_gn x hx)
      have hint2_chg := integrable_offDiag_mul_wick_of_gap (hHolo 1 ξ_sp) (offDiagO4N 2 Q_y G_n)
        (half_pos hτ_m_pos) (fun x hx j ↦ by fin_cases j; exact hgap_Qy x hx)
      have hpt_Qy : (fun x : SpacetimeN 2 ↦
            gn x * tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))) =
          (fun w : SpacetimeN 2 ↦
            (offDiagO4N 2 Q_y G_n).1 w * tubeFn_mixed 1 ξ_sp (wickDiff 1 w)) ∘
            (o4EquivN 2 Q_y).toHomeomorph.toMeasurableEquiv := by
        funext x
        change gn x * _ = gn (o4EquivN 2 Q_y (o4EquivN 2 Q_y x)) * _
        have hinv_sq : Q_y * Q_y = 1 := mul_eq_one_iff_inv_eq.mpr hQy_inv
        congr 2; ext i μ
        change x i μ = Matrix.mulVec Q_y.1 (Matrix.mulVec Q_y.1 (x i)) μ
        rw [Matrix.mulVec_mulVec, show Q_y.1 * Q_y.1 = 1 from congrArg Subtype.val hinv_sq,
          Matrix.one_mulVec]
      have hint2 : Integrable (fun x : SpacetimeN 2 ↦
          gn x * tubeFn_mixed 1 ξ_sp (wickDiff 1 (o4EquivN 2 Q_y x))) volume := by
        rw [hpt_Qy]
        exact (measurePreserving_o4EquivN 2 Q_y).integrable_comp_of_integrable hint2_chg
      have hint_gnK : Integrable (fun x : SpacetimeN 2 ↦ gn x * K_sum x) volume :=
        (hint1.add hint2).congr (Eventually.of_forall fun _ ↦ (mul_add _ _ _).symm)
      have hint_gnC : Integrable (fun x : SpacetimeN 2 ↦ gn x * K_sum x₀) volume :=
        (gn.integrable (μ := volume)).mul_const (K_sum x₀)
      have hgn_int1 : ∫ x : SpacetimeN 2, gn x = 1 :=
        (integral_sub_right_eq_self (fun x ↦ prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 2 x)
          x₀).trans (integral_prodBump _ _ 2)
      have hgn_norm1 : ∫ x : SpacetimeN 2, ‖gn x‖ = 1 :=
        (integral_sub_right_eq_self (fun x ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 2 x‖)
          x₀).trans (integral_norm_prodBump _ _ 2)
      have hc_int : ∫ x : SpacetimeN 2, gn x * K_sum x₀ = K_sum x₀ := by
        rw [integral_mul_const, hgn_int1, one_mul]
      rw [dist_eq_norm, ← hc_int, ← integral_sub hint_gnK hint_gnC]
      have hpow_lt : (1 / 2 : ℝ) ^ n < r_b := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          ((le_max_right N₀ N₁).trans hn)).trans hN₁
        linarith
      have hpt_bd : ∀ x : SpacetimeN 2,
          ‖gn x * K_sum x - gn x * K_sum x₀‖ ≤ ‖gn x‖ * (δ / 2) := by
        intro x; rw [← mul_sub, norm_mul]
        by_cases hx : ‖x - x₀‖ ≤ (1 / 2 : ℝ) ^ n
        · have hd : dist x x₀ < r_b := by rw [dist_eq_norm]; linarith
          have hlt : ‖K_sum x - K_sum x₀‖ < δ / 2 := by simpa [dist_eq_norm] using hball hd
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        · have hgn0 : gn x = 0 := prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hx)
          simp only [hgn0, norm_zero, zero_mul, le_refl]
      have hle_int := norm_integral_le_of_norm_le
        ((gn.integrable (μ := volume)).norm.mul_const (δ / 2)) (Eventually.of_forall hpt_bd)
      rw [integral_mul_const, hgn_norm1, one_mul] at hle_int
      linarith
    have hev_zero : ∀ᶠ n : ℕ in atTop,
        (∫ x : SpacetimeN 2,
          trS x₀ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 2) x * K_sum x) = 0 := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      obtain ⟨hmem_gn, hgap_gn⟩ := hgn_gap hn
      exact hK_int_zero ⟨_, hmem_gn⟩ (half_pos hτ_m_pos) hgap_gn
    have hK_zero : K_sum x₀ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
    dsimp only [K_sum] at hK_zero
    rw [hx₀_fix] at hK_zero
    have h2_zero : (2 : ℂ) * tubeFn_mixed 1 ξ_sp (wickDiff 1 x₀) = 0 := by
      linear_combination hK_zero
    have hT_x0 : tubeFn_mixed 1 ξ_sp (wickDiff 1 x₀) = 0 :=
      (mul_eq_zero.mp h2_zero).resolve_left two_ne_zero
    rwa [wickDiff_cumSpacetime 1 τ y] at hT_x0
  have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
  have hW_sp_zero : ∀ H : SchwartzMap (SpacetimeN 2) ℂ, W_mix 2 ξ_sp H = 0 := by
    intro H
    have ht := hbdry 1 ξ_sp timeAxisEta timeAxisEta_mem_forwardCone4D H
    have hev0 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN 2,
          H x * tubeFn_mixed 1 ξ_sp (minkowskiTubeDiff 1 timeAxisEta ε x)) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hcongr : ∀ x : SpacetimeN 2,
          H x * tubeFn_mixed 1 ξ_sp (minkowskiTubeDiff 1 timeAxisEta ε x) = 0 := fun x ↦ by
        rw [htube_zero _ (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j),
          mul_zero]
      simp_rw [hcongr, integral_zero]
    exact tendsto_nhds_unique (ht.congr' hev0) tendsto_const_nhds
  intro f g
  let f1 : SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  let g1 : SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE g
  change ⟪mcGNSState W_mix hpos_W 1 ![embedTag4D .scalar0pp] f1,
      mcGNSState W_mix hpos_W 1 ![embedTag4D .pseudoscalar0mp] g1⟫_ℂ = 0
  rw [mcGNSState_inner_general]
  have hchan_eq : Fin.append (fun k : Fin 1 ↦ (![embedTag4D .scalar0pp] : Fin 1 → _) (Fin.rev k))
      ![embedTag4D .pseudoscalar0mp] = ξ_sp := by
    funext i; fin_cases i <;> rfl
  rw [hchan_eq]
  exact hW_sp_zero _

/-- **Multi-Channel Mass-Gap Limit Bridge (`MCD3j`, `mcOffDiag_hasMassGap_of_mesh_limit`):**
    Transfers mesh cluster contraction at `t = n * δ` (`0 < Δ`, `0 < δ`) from any convergent
    sequence of multi-channel Schwinger families `S_seq m → S_mix` directly to
    `OSHasMassGap (mcOSData hmc_os) Δ` via `osHasMassGap_of_mesh`. -/
theorem mcOffDiag_hasMassGap_of_mesh_limit {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦ S_seq m n αs F) atTop (𝓝 (S_mix n αs F)))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (K : (MCPChain ι →₀ ℝ) → ℝ)
    (hgapE : ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ e : ℕ → ℝ,
      Tendsto κ atTop (𝓝 (K x)) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq m) θ_sign x (mcShiftLin ((n : ℝ) * δ) x) -
            (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ m * Real.exp (-Δ * ((n : ℝ) * δ)) + e m) :
    Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ := by
  have hform_lim : ∀ x y : MCPChain ι →₀ ℝ,
      Tendsto (fun m : ℕ ↦ mcForm (S_seq m) θ_sign x y) atTop (𝓝 ((mcOSData hmc_os).S x y)) := by
    intro x y
    change Tendsto (fun m : ℕ ↦ mcForm (S_seq m) θ_sign x y) atTop (𝓝 (mcForm S_mix θ_sign x y))
    simp_rw [mcForm_apply]
    refine tendsto_finsetSum x.support fun P _ ↦ tendsto_finsetSum y.support fun Q _ ↦ ?_
    have hpv : ∀ A B : MCPChain ι,
        Tendsto (fun m : ℕ ↦ (mcPairVal (S_seq m) θ_sign A B).re)
          atTop (𝓝 ((mcPairVal S_mix θ_sign A B).re)) := fun A B ↦ by
      unfold mcPairVal
      exact (Complex.continuous_re.tendsto _).comp
        ((hconv (A.1 + B.1) (mcPairChan A B) _).const_mul _)
    exact (((hpv P Q).add (hpv Q P)).div_const 2).const_mul (x P * y Q)
  refine osHasMassGap_of_mesh (mcOSData hmc_os) hΔ hδ K fun x n ↦ ?_
  obtain ⟨κ, e, hκ, he, hev⟩ := hgapE x n
  have h1 := hform_lim x (mcShiftLin ((n : ℝ) * δ) x)
  have h2 := hform_lim x (Finsupp.single (mcVac ι) 1)
  have hL := (h1.sub (h2.pow 2)).abs
  have hR := (hκ.mul_const (Real.exp (-Δ * ((n : ℝ) * δ)))).add he
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto hL hR hev

/-- **Short-Distance Radial Asymptotic-Freedom Discharge
    (`MCD3i`, `shortDistanceAF_of_lattice_siteCorr_model`):**
    Proves `ShortDistanceAsymptoticFreedomClause4D G L core` with `c_AF = c_AF_ym G L > 0`
    (`≥ 9 / π⁴`) directly from finite-lattice short-distance `siteCorr` asymptotic agreement with
    `twoPointAFModel G L` along any two-loop asymptotic coupling schedule. -/
def shortDistanceAF_of_lattice_siteCorr_model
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
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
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
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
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
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → δ < r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x -
            twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ShortDistanceAsymptoticFreedomClause4D G L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
        hEuclid hgap) :=
  let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
  let rad := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
  have hModel_diff : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * (rad r - twoPointAFModel G L r))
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
    let D_rad : ℝ → ℝ := fun s ↦ rad s - twoPointAFModel G L s
    have hD_cont_on : ContinuousOn D_rad (Set.Ioi 0) :=
      (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal).sub
        (twoPointAFModel_cont_pos_and_af_limit G L).2.2.2.2.1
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
    have hδ_lt_r : δ_k < r := by linarith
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
    have hint_mod := integrable_offDiag2_mul_radial G_k
      (twoPointAFModel_cont_pos_and_af_limit G L).2.2.2.2.1
    let fac_r : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2
    have hfac_nn : 0 ≤ fac_r := by dsimp [fac_r]; positivity
    have hlat_tend : Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        fac_r * ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 gk -
          ∫ x : SpacetimeN 2, gk x * (twoPointAFModel G L (euclidNorm4 (x 0 - x 1)) : ℂ)‖)
        atTop (𝓝 (fac_r * ‖(∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
          ∫ x : SpacetimeN 2, gk x * (twoPointAFModel G L (euclidNorm4 (x 0 - x 1)) : ℂ)‖)) := by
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
          ∫ x : SpacetimeN 2, gk x * (twoPointAFModel G L (euclidNorm4 (x 0 - x 1)) : ℂ)‖) ≤
          ε / 2 := by
      filter_upwards [hr₀_af r hr_oi hr_le hδ_k_pos hδ_lt_r] with m hm
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      dsimp only
      rw [latticeSchwinger_apply_siteCorr]
      have hint_sc : Integrable (fun x : SpacetimeN 2 ↦ gk x *
          ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 x : ℝ) : ℂ)) volume := by
        -- `siteCorr` equals `latticeMixedSiteCorr` at `n = 2`!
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
              gk x * (twoPointAFModel G L (euclidNorm4 (x 0 - x 1)) : ℂ)‖ ≤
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
                (φ_lat m) 2 x - twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤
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
          (∫ x : SpacetimeN 2, gk x * (twoPointAFModel G L (euclidNorm4 (x 0 - x 1)) : ℂ)) =
          ∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ) := by
        rw [← integral_sub hint_rad hint_mod]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [D_rad]; push_cast; ring
      rw [← hsub_eq]
      exact le_of_tendsto hlat_tend hev_af
    -- Bound oscillation `‖(∫ gk * D_rad) - D_rad r‖ ≤ (ε / 4) / W_r`!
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
  shortDistanceAFClause_of_twoPointAFModel (core := core) hΛ_pos hTwoLoop
    (fun f ↦ (hSchw1_zero f).trans (zero_mul _)) rad
    (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal)
    (fun F ↦ schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal F)
    hModel_diff

end ContinuumDischarges

/-!
## Section 4 (`MCD4`): Unpacked and Glaser–UV Two-Loop Synthesis Bridges (`MC6a`, `MC6b`, `CP-9`)
-/

section SynthesisBridges

/-- **Complete Unpacked Synthesis for `(G, L)` and Every Faithful Companion `(G, F_faith)`
    (`MCD4a`, `nonempty_clayComplete_and_faithful_of_unpacked_euclidean`):**
    Combines `reconstruct_jw1_and_cp10_from_euclidean`, `reconstruct_jw2_from_twoLoop_and_radial`,
    `reconstruct_jw3_from_ward_and_plateau`, `reconstruct_jw4_from_wilson_ope`,
    `wightman_stress_symm_of_lattice_origin`, `stress00_nonzero_of_trace_anomaly`, and
    `faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange` (zero Lie-dimension, `hW_symm`, or
    `hStress00_nonzero` hypotheses!) to inhabit BOTH `Nonempty (ClayCompleteYangMills4D G L)` and
    `Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)`. -/
theorem nonempty_clayComplete_and_faithful_of_unpacked_euclidean
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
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
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n
          F_s.1)
        atTop (𝓝 (S n F_s)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF_pos : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * a_lat m))))
      atTop (𝓝 0))
    (hAF_lim : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF))
    (renorm : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_lat renorm (αs i) m) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_lat renorm (αs i) m) y| ≤
            M_shell n αs δ)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hTube_mixed_holo_on : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hTube_mixed_poly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hTube_scalar_eq : ∀ m : ℕ,
      tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) =
        (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
          hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
          r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
          hEuclid hgap).tubeFn m)
    (hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (fun _ ↦ 1) (αs i)) * S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hLocality_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (i : Fin n) (hi : i.1 + 1 < n) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      (∀ x : SpacetimeN n, F_s x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
          (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
          (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F_s) =
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n αs F_s)
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (hpos_W : MCBorchersPosDef
      (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly))
    (L_alg : ProperOrthochronousLorentz4 →
      (MCBorchersAlg FullChannelIdx4D →ₗ[ℂ] MCBorchersAlg FullChannelIdx4D))
    (hL_one : L_alg 1 = LinearMap.id)
    (hL_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4,
      L_alg (Λ₁ * Λ₂) = (L_alg Λ₁).comp (L_alg Λ₂))
    (hL_vac : ∀ Λ : ProperOrthochronousLorentz4,
      L_alg Λ (DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0) =
        DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0)
    (hL_shift : ∀ (Λ : ProperOrthochronousLorentz4) (a : Spacetime4)
      (φ : MCBorchersAlg FullChannelIdx4D),
      L_alg Λ (mcBorchersShift a φ) = mcBorchersShift (Matrix.mulVec Λ.mat a) (L_alg Λ φ))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg FullChannelIdx4D),
      mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          (L_alg Λ φ) (L_alg Λ ψ) =
        mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          φ ψ)
    (hL_scalar : ∀ (Λ : ProperOrthochronousLorentz4) (n : ℕ) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      L_alg Λ (DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ F_s) =
        DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ (schwartzLorentzN n Λ⁻¹ F_s))
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    {θ_sign : FullChannelIdx4D → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full)
    (J_os : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W →ₗᵢ[ℂ]
      Aperanton.OSRealTime.OSHilbertC (mcOSData hmc_os))
    (hJ_vac : J_os (mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W) =
      Aperanton.OSRealTime.osVacuumC (mcOSData hmc_os))
    (hJ_time : ∀ (t : ℝ) (v : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W),
      J_os (mcGNSPoincare
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W
          (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hTube_mixed_holo_on
              hTube_mixed_poly).2.2
          L_alg hL_form ⟨![t, 0, 0, 0], 1⟩ v) =
        Aperanton.OSRealTime.osRealTime (mcOSData hmc_os) (-t) (J_os v))
    (hCurvQuad_antisymm_left : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad j i k l)) =
        -mcGNSChannelState
            (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
            hpos_W (embedTag4D (.curvQuad i j k l)))
    (hCurvQuad_antisymm_right : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad i j l k)) =
        -mcGNSChannelState
            (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
            hpos_W (embedTag4D (.curvQuad i j k l)))
    (hCurvQuad_pair_symm : ∀ i j k l : Fin 4,
      mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad k l i j)) =
        mcGNSChannelState
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W (embedTag4D (.curvQuad i j k l)))
    (hExcited_curvQuad_weyl :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • ch (embedTag4D (.stress2pp μ ν)) f)
    (hParity_orthog :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ f g : SchwartzMap Spacetime4 ℂ,
        ⟪ch (embedTag4D .scalar0pp) f, ch (embedTag4D .pseudoscalar0mp) g⟫_ℂ = 0)
    (hExcited_scalar0pp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .scalar0pp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .scalar0pp) f ≠ 0)
    (hExcited_pseudoscalar0mp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
      (ν : Fin 4) (F_r : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (embedTag4D (.stress2pp μ ν)) βs))
          (schwartzStarRevProd r (s + 1) F_r
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    {c_trace_anom : ℝ} (hc_trace_anom_ne_zero : c_trace_anom ≠ 0)
    (hQuantum_trace_anomaly :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch (embedTag4D (.stress2pp μ μ)) f) =
          (c_trace_anom : ℂ) • ch (embedTag4D .scalar0pp) f)
    (hWeak_plateau :
      let W := boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
      let ms := mcGNSState W hpos_W
      ∀ (r : ℕ) (αs : Fin r → FullChannelIdx4D)
        (F_r : SchwartzMap (SpacetimeN r) ℂ)
        (φ : mcSeparableHilbert W hpos_W) (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ, ms (r + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) αs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) F_r)⟫_ℂ)
          atTop
          (𝓝 ⟪φ, Complex.I • ms r αs
            (schwartzDirDerivCLM (fun _ : Fin r ↦ basisVec4 ν_dir) F_r)⟫_ℂ))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K : ℕ) (k : Fin K) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K k z‖ ≤
          ampBound a b K k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K, wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K k) γs) F_center)‖ ≤
          remConst a b K n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K)) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
  let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let pair := reconstruct_jw1_and_cp10_from_euclidean L N_lat hN_pos a_lat ha_pos
    ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv
    hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws
    ho4 hreal hEuclid hgap F_faith.rep renorm S_mix hLat_mix M_shell hM_shell
    tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hTube_scalar_eq
    hTube_mixed_schwinger_bridge hLocality_mixed hPseudo_so4 hStress_so4 hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    hmc_os hgap_mc J_os hJ_vac hJ_time hCurvQuad_antisymm_left hCurvQuad_antisymm_right
    hCurvQuad_pair_symm hExcited_curvQuad_weyl hParity_orthog hExcited_scalar0pp
    hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_lat a_lat β_lat
    φ_lat renorm (fun _ ↦ 1) S_mix hLat_mix tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
    hTube_mixed_schwinger_bridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hc_trace_anom_ne_zero hQuantum_trace_anomaly
  let jw2 := reconstruct_jw2_from_twoLoop_and_radial L N_lat hN_pos a_lat ha_pos
    ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv
    hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws
    ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF_pos hTwoLoop hAF_lim
  have hWeak_jw1 : ∀ (r : ℕ) (αs : Fin r → pair.1.ChannelIdx)
      (F_r : SchwartzMap (SpacetimeN r) ℂ) (φ : pair.1.H_full) (ν_dir : Fin 4),
      let hψ := mixedState_mem_D_borchers pair.1 r αs F_r
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ, stressBorchersOp pair.1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
          ⟨pair.1.mixedState r αs F_r, hψ⟩⟫_ℂ)
        atTop (𝓝 ⟪φ, P_borchers pair.1 ν_dir ⟨pair.1.mixedState r αs F_r, hψ⟩⟫_ℂ) := by
    intro r αs F_r φ ν_dir
    dsimp only
    simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
    exact hWeak_plateau r αs F_r φ ν_dir
  let jw3 := reconstruct_jw3_from_ward_and_plateau pair.1 hW_symm hW_div
    hc_trace_anom_ne_zero hQuantum_trace_anomaly hStress00_nonzero hWeak_jw1
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := pair.1) (jw2 := jw2)
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := pair.1
      jw2_asymptotic_freedom := jw2
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := pair.2 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  exact ⟨⟨Q⟩,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm.Z_auxLoop
       hZ_faithfulLoop_pos := renorm.hZ_auxLoop_pos
       faithfulLoopMix := renorm.auxLoopMix
       c_faithfulLoop := renorm.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩⟩

/-- **Two-Loop Schedule Synthesis Discharging All `MCD1`–`MCD3` Obligations
    (`MCD4b`, `nonempty_clayComplete_and_faithful_of_glaser_and_uv_inputs`):**
    Along `(twoLoopTorusSide M₀ K (ν k), twoLoopSpacing ℓ_conf M₀ (ν k), twoLoopBetaSchedule G L
    β_cross δβ (ν k))` with `rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) ...)`,
    automatically discharges:
    - `Λ_YM = transmutedLambdaYM G L ℓ_conf M₀ β_cross > 0` and Caswell–Jones `51 / 121` two-loop
      scaling (`twoLoopBetaSchedule_subseq_asymptotics`),
    - `ShortDistanceAsymptoticFreedomClause4D` with `c_AF = c_AF_ym G L > 0`
      (`shortDistanceAF_of_lattice_siteCorr_model`),
    - `hCurvQuad_antisymm_left`, `hCurvQuad_antisymm_right`, `hCurvQuad_pair_symm`
      (`curvQuad_channelState_symmetries_of_renorm`),
    - `hExcited_scalar0pp` (`excited_scalar0pp_of_pos_variance`),
    - `hParity_orthog` (`parity_orthog_of_lattice_reflAxis3_and_so3`),
    - `hW_symm` (`wightman_stress_symm_of_lattice_origin`),
    - `hc_trace_anom_ne_zero`, `hQuantum_trace_anomaly` (`quantum_trace_anomaly_of_renorm`),
    - `hStress00_nonzero` (`stress00_nonzero_of_trace_anomaly`),
    - `hLieDim` (`faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange`),
    accepting ONLY the multi-channel Glaser/OS boost-tube bundle and the UV composite/Ward/OPE
    bundle from `MultiChannelGlaserBoostAndOPE4D`! -/
theorem nonempty_clayComplete_and_faithful_of_glaser_and_uv_inputs
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → δ < r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ k : ℕ, renorm.c_trace_sub k = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.Z_curvQuad j i k l k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad i j l k k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad k l i j k_idx = renorm.Z_curvQuad i j k l k_idx)
    (hMix_zero : ∀ i j k l k_idx a b c d', renorm.curvQuadMix i j k l k_idx a b c d' = 0)
    (hTr_zero : ∀ i j k l k_idx, renorm.c_curvQuad_trace i j k l k_idx = 0)
    (hSub_zero : ∀ i j k l k_idx, renorm.c_curvQuad_sub i j k l k_idx = 0)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ twoLoopTorusSide M₀ K (ν j))
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
              (twoLoopBetaSchedule G L β_cross δβ (ν j))
              (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₀ K (ν k) : ℝ) *
              twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) y| ≤
            M_shell n αs δ)
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hTube_mixed_holo_on : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hTube_mixed_poly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hTube_scalar_eq : ∀ m : ℕ,
      tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) = tubeKernel hC₀ hlaws ho4 hreal m)
    (hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (fun _ ↦ 1) (αs i)) * S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hLocality_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (i : Fin n) (hi : i.1 + 1 < n) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      (∀ x : SpacetimeN n, F_s x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
          (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
          (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F_s) =
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n αs F_s)
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (hpos_W : MCBorchersPosDef
      (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly))
    (L_alg : ProperOrthochronousLorentz4 →
      (MCBorchersAlg FullChannelIdx4D →ₗ[ℂ] MCBorchersAlg FullChannelIdx4D))
    (hL_one : L_alg 1 = LinearMap.id)
    (hL_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4,
      L_alg (Λ₁ * Λ₂) = (L_alg Λ₁).comp (L_alg Λ₂))
    (hL_vac : ∀ Λ : ProperOrthochronousLorentz4,
      L_alg Λ (DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0) =
        DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0)
    (hL_shift : ∀ (Λ : ProperOrthochronousLorentz4) (a : Spacetime4)
      (φ : MCBorchersAlg FullChannelIdx4D),
      L_alg Λ (mcBorchersShift a φ) = mcBorchersShift (Matrix.mulVec Λ.mat a) (L_alg Λ φ))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg FullChannelIdx4D),
      mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          (L_alg Λ φ) (L_alg Λ ψ) =
        mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          φ ψ)
    (hL_scalar : ∀ (Λ : ProperOrthochronousLorentz4) (n : ℕ) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      L_alg Λ (DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ F_s) =
        DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ (schwartzLorentzN n Λ⁻¹ F_s))
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    {θ_sign : FullChannelIdx4D → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full)
    (J_os : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W →ₗᵢ[ℂ]
      Aperanton.OSRealTime.OSHilbertC (mcOSData hmc_os))
    (hJ_vac : J_os (mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W) =
      Aperanton.OSRealTime.osVacuumC (mcOSData hmc_os))
    (hJ_time : ∀ (t : ℝ) (v : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W),
      J_os (mcGNSPoincare
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W
          (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hTube_mixed_holo_on
              hTube_mixed_poly).2.2
          L_alg hL_form ⟨![t, 0, 0, 0], 1⟩ v) =
        Aperanton.OSRealTime.osRealTime (mcOSData hmc_os) (-t) (J_os v))
    (hExcited_curvQuad_weyl :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • ch (embedTag4D (.stress2pp μ ν)) f)
    (hExcited_pseudoscalar0mp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
      (ν_dir : Fin 4) (F_r : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (embedTag4D (.stress2pp μ ν_dir)) βs))
          (schwartzStarRevProd r (s + 1) F_r
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    (hWeak_plateau :
      let W := boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
      let ms := mcGNSState W hpos_W
      ∀ (r : ℕ) (αs : Fin r → FullChannelIdx4D)
        (F_r : SchwartzMap (SpacetimeN r) ℂ)
        (φ : mcSeparableHilbert W hpos_W) (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ, ms (r + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) αs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) F_r)⟫_ℂ)
          atTop
          (𝓝 ⟪φ, Complex.I • ms r αs
            (schwartzDirDerivCLM (fun _ : Fin r ↦ basisVec4 ν_dir) F_r)⟫_ℂ))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ twoLoopTorusSide_pos hM₀ K (ν k)
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ (twoLoopSpacing_properties hℓ hM₀).1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₀).2.2.2.comp hν.tendsto_atTop
  have hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2.comp hν.tendsto_atTop
  have hβ_pos : ∀ k : ℕ, 0 < β_sub k :=
    fun k ↦ (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 (ν k)
  have hβ_top : Tendsto β_sub atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2.comp hν.tendsto_atTop
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun k x g U ↦ by unfold φ_sub rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun k x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hΛ_pos := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hTwoLoop := (twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν).1
  let jw2_af := shortDistanceAF_of_lattice_siteCorr_model L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hTwoLoop hLat_af
  have hCurv := curvQuad_channelState_symmetries_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_zero hTr_zero hSub_zero (fun _ ↦ 1) (fun _ ↦ norm_one)
    S_mix hLat_mix tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hTube_mixed_schwinger_bridge
    hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hTube_scalar_eq hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm (fun _ ↦ 1) S_mix hLat_mix hSO3_sp tubeFn_mixed hTube_mixed_holo_on
    hTube_mixed_poly hTube_mixed_schwinger_bridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim (fun _ ↦ 1) S_mix hLat_mix tubeFn_mixed
    hTube_mixed_holo_on hTube_mixed_poly hTube_mixed_schwinger_bridge hpos_W
  exact nonempty_clayComplete_and_faithful_of_unpacked_euclidean L F_faith N_sub hN_pos a_sub
    ha_pos ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc
    hφ_cont S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hUrs hSchw1_zero hΛ_pos jw2_af.hc_AF_pos
    hTwoLoop jw2_af.hShortDistance_af_limit renorm S_mix hLat_mix M_shell hM_shell tubeFn_mixed
    hTube_mixed_holo_on hTube_mixed_poly hTube_scalar_eq hTube_mixed_schwinger_bridge
    hLocality_mixed hPseudo_so4 hStress_so4 hCurv_so4 hpos_W L_alg hL_one hL_mul hL_vac hL_shift
    hL_form hL_scalar hΔ_full_pos hΔ_full_le hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1
    hCurv.2.2 hExcited_curvQuad_weyl hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01
    hPoly_excited q_norm hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
    hW_div hAnom.1 hAnom.2 hWeak_plateau
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder

end SynthesisBridges

end

end Aperanton.MultiChannelContinuumDischarges4D

