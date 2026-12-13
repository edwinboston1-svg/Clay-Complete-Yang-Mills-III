/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
import Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

/-!
# Walsh-Site Block-Origin Parity, Read-Schedule Linear Coupling Bands and Top-Rung Single-Ball
# Slope Refutation, and Unconditional Two-Case All-Rung Plaquette-Cell Shield

## What it binds

The Walsh fine site, its binary digit schedule and integer coordinate, the 24-face hypercube
boundary cell observable and its matrix-carrier avatar, the two-loop and last-cold read schedules,
Root 1008's capped single-ball shield and stride-group shield on one-rung slice expectations and
wide-slice reference pickups, Root 953's dyadic cushion budget, and the finest-level pyramid
conditional expectation.

## What this file proves

1. **Section 1 — Walsh-site even-coordinate block-origin identity and odd-corner locality foil**
   (`walshBit_zero_eq_false`, `even_walshCoordNat_succ`, `walshCoordNat_succ_mod_two_eq_zero`,
   `walshSite_succ_eq_blockSite4D_zeroParity`, `walshSite_succ_eq_dblSite4D`,
   `plaqCubeCellCarrier4D_walshSite_eq`, `oddCornerFoilSite4D`, `oddCornerFoilOutLink4D`,
   `plaqCubeCellField_oddCorner_not_coreBlock_local`,
   `plaqCubeCellField_oddCorner_not_coreBlock_local_lie`):
   - **Proves**: at rung index zero, every axis digit vanishes (`walshBit_zero_eq_false`), so
     every Walsh coordinate at positive ladder height is even (`even_walshCoordNat_succ`,
     `walshCoordNat_succ_mod_two_eq_zero`) and the Walsh site at positive ladder height coincides
     identically with the zero-parity block origin of its coarse block
     (`walshSite_succ_eq_blockSite4D_zeroParity`, `walshSite_succ_eq_dblSite4D`). Pulling the
     matrix-carrier cell observable back along the carrier quotient at that coarse block therefore
     recovers the 24-face cell field at the Walsh site (`plaqCubeCellCarrier4D_walshSite_eq`) with
     single-block locality and innermost-shell Lipschitz constant six over the square root of the
     carrier dimension. Conversely, at the odd-offset site `oddCornerFoilSite4D`, perturbing the
     exterior bond `oddCornerFoilOutLink4D` moves three of the twenty-four faces and breaks
     single-block locality for every nontrivial symmetric class function and every compact
     connected simple Lie group (`plaqCubeCellField_oddCorner_not_coreBlock_local`,
     `plaqCubeCellField_oddCorner_not_coreBlock_local_lie`).
   - **Domain**: all positive coarse grid sides and ladder heights for the Walsh parity and
     block-origin theorems; every group with a nontrivial symmetric class function and every
     compact connected simple Lie group on the four-by-four grid over two-by-two for the
     odd-corner foil.

2. **Section 2 — Read-schedule linear coupling bounds and top-rung single-ball slope refutation**
   (`faithfulTwoLoopBetaSchedule_linear_floor`,
   `faithfulTwoLoopBetaSchedule_eventually_linear_band`,
   `singleBall_padRadius_exceeds_linearCap_at_topRung`,
   `asymptotic_lastColdSchedule_eventually_linear_floor`,
   `bounded_schedule_fails_linear_floor_foil`):
   - **Proves**: every two-loop schedule with standard initial and remainder bounds satisfies a
     uniform linear lower bound at all rungs and an eventual two-sided linear band; whenever the
     single-ball linear cap slope times the one-loop log-two slope is smaller than the per-rung
     linear cushion factor, the top-rung linear pad radius eventually exceeds the single-ball
     linear cap (`singleBall_padRadius_exceeds_linearCap_at_topRung`, proving that Root 1008's
     single-ball radius cap alone cannot cover all rungs up to the top rung); every
     two-loop-asymptotic schedule satisfies the same eventual linear lower bound; and any bounded
     foil schedule fails every positive linear lower bound.
   - **Domain**: every compact group with faithful non-abelian carrier for the two-loop schedule
     and slope-refutation theorems; arbitrary real sequences for the asymptotic two-loop and
     bounded-coupling foil theorems.

3. **Section 3 — Unconditional two-case all-rung one-over-thirty-two plaquette-cell shield and
   dyadic base-radius capacity weld**
   (`stepSetCondExpect_plaqCubeCell_capped_shield_all_outsides`,
   `stepSetCondExpect_plaqCubeCell_strideGroups_shield_all_outsides`,
   `allRung_twoCase_plaqCubeCell_shield_le_inv32_pow`,
   `allRung_twoCase_shield_fits_dyadicBaseRadius`,
   `pyrCondExpect_walshSite_twoCase_plaqCubeCell_shield`):
   - **Proves**: instantiates both Root 1008 shield theorems directly on the 24-face cell field at
     any block origin, combines Case 1 (linear radius below Root 1008's single-ball cap) with
     Case 2 (linear radius above the single-ball cap and coupling above the linear read-schedule
     floor, where stride groups of linear thickness and linear count place the coupling in a
     two-sided linear band so both the chart-slope ceiling and the rough-group half-contraction
     hold automatically) to deliver an unconditional one-over-thirty-two geometric all-outside
     shield across every rung with zero upper cap on rung index or coupling
     (`allRung_twoCase_plaqCubeCell_shield_le_inv32_pow`), welds it with Root 953's dyadic cushion
     budget so a fixed coarsest base radius accommodates every rung simultaneously
     (`allRung_twoCase_shield_fits_dyadicBaseRadius`), and states it beside the bound `1` of the
     absolute value of the finest-slice pyramid conditional expectation, with no relation
     between the two (`pyrCondExpect_walshSite_twoCase_plaqCubeCell_shield`).
   - **Domain**: every compact connected simple Lie group across all doubled 4D tori and all
     cubic pyramid rungs with positive stapled kernel coupling ratio inside the standard carrier
     bound and positive linear coupling floor.
GRADE AT ENTRY: ColdReadSchedulePadRadiusAndPlaqPickupShield4D

Written by hand on 2026-12-10 at 02:20 EST, on the operator's paste of that night (Stage 1,
item 1: the staged modules that are ready). The text is the concurrent session's, staged at
00:55 (1950 lines); records LEAN_RC=0 (module), LEAN_RC=0 (probe), LEAN_RC=1 (control).

READ AT THE LETTER: the header, the list of declarations, and the statements of
singleBall_padRadius_exceeds_linearCap_at_topRung,
allRung_twoCase_plaqCubeCell_shield_le_inv32_pow,
allRung_twoCase_shield_fits_dyadicBaseRadius,
pyrCondExpect_walshSite_twoCase_plaqCubeCell_shield,
linearChartCap_of_pow_five_mul_le (added 2026-12-10). The proofs: the kernel's record.

WHAT IT PROVES, with no named hypothesis:
  1. The Walsh site at a positive height is the block origin of its coarse block (every digit
     of the rung 0 is false), so the cell field there reads one block; at an odd corner it
     does not (the foil of Section 1).
  2. Along a two-loop read schedule the coupling is at least linear in the rung, and Root
     1008's single-ball cap `rho <= c_sw beta` is passed by the pad radius at the top rungs
     (the reason a second case is asked).
  3. THE SHIELD OF THE CELL FIELD AT EVERY RUNG. There are `C_rad, C_split, C_lin, c_sw,
     T_c_max, beta_all, C_all` such that at every rung `j`, on every cubic doubled torus that
     holds the ball of `C_rad (j+1)^2 + 4` cells, for every slice that holds the ball of
     `C_rad (j+1)^2` cells, every coarse field whose plaquettes on the collar have pair
     deficit at most `T_c` (`T_c <= T_c_max`; the chart cap `_hcap` is asked ONLY where
     `C_split (j+1)^6 <= c_sw beta`, and at the LINEAR radius `C_lin (j+1)`: a `T_c` of the
     order `(j+1)^-5` meets it, and `beta T_c` is then at least of the order `j+1`),
     every coupling `beta >= beta_all`, `beta >= c_lin (j+1)`, and EVERY outside:
       |stepSetCondExpect (cell at the block origin) - wideSliceRefPickup| <= C_all (1/32)^(j+1)
     at the sharpness `a_ker beta`, `0 < a_ker <= 1/(10^17 d^2)`. The radii fit Root 953's
     dyadic budget from the base radius `4 C_rad`.

AGAINST THE PLAN'S PART (a) (section 3 of the plan of the seven statements). The plan types
(a) for any bounded pickup of the core with the rate `theta_sh^rho`. This module has it for
the cell field at a block origin, at the radii `C_rad (j+1)^2`, with the rate `(1/32)^(j+1)`,
and without Root 1008's cap on the radius. THE COUNT R2: the plan's rule of 2026-12-09 reads
"1 of 4 until Task A5's weld reads part (a) in that form"; no weld of this module reads it
into the finish line, so the count as the plan reads it stays 1 of 4, and the weld that reads
this shield into `WalshRungTermsAlongReadSchedulesHyp` is the act that moves it.

DEGENERATE INSTANCE READ: the unit coarse field with `T_c = 0` meets `_hVc` and `_hcap` at
every rung; the hypotheses of item 3 are not empty.

CHANGED ON 2026-12-10 (the operator's message on S3, its second module). At entry the cap was
asked at every coupling and at the radius `C_rad (j+1)^2 + 4`, which let `T_c` be at most of
the order `(j+1)^-10`. The proof reads the cap in its first case only, at the radius
`C_split (j+1) + D_sh + 4`; its second case (the stride groups) reads the upper bound of the
coupling at one site, inside a bound of a power of `j+1` times a geometric factor, and holds
for `beta < (C_split / c_sw) (j+1)^6` with that power raised from 9 to 14. So the cases are
split at `C_split (j+1)^6 <= c_sw beta`, the cap is asked under that condition at the linear
radius, and the three constants `C_split`, `C_lin`, `c_sw` are in the statement. The other
two statements of item 3 carry the same change.
-/

set_option autoImplicit false

namespace Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.CubeFieldWindow4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D

noncomputable section

/-! ## Section 1 (`CRPS1`): Walsh-Site Even Parity, Block-Origin Identity, and Odd-Corner Foil -/

/-- **`CRPS1` (`walshBit_zero_eq_false`).**
    At rung index `0`, the Walsh binary digit vanishes on every spacetime axis `μ : Fin 4`. -/
theorem walshBit_zero_eq_false (μ : Fin 4) : walshBit μ 0 = false := by
  fin_cases μ <;> decide

/-- **`CRPS1` (`even_walshCoordNat_succ`).**
    At every positive ladder height `r + 1`, `walshCoordNat (r + 1) μ` is an even natural number
    on every axis `μ : Fin 4`. -/
theorem even_walshCoordNat_succ (r : ℕ) (μ : Fin 4) :
    ∃ k : ℕ, walshCoordNat (r + 1) μ = 2 * k := by
  refine ⟨∑ i ∈ Finset.range r, if walshBit μ (i + 1) then 2 ^ i else 0, ?_⟩
  unfold walshCoordNat
  rw [Finset.sum_range_succ', walshBit_zero_eq_false μ]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases walshBit μ (i + 1)
  · simp
  · simp [pow_succ']

/-- **`CRPS1` (`walshCoordNat_succ_mod_two_eq_zero`).**
    Remainder form of `even_walshCoordNat_succ`: `walshCoordNat (r + 1) μ % 2 = 0`. -/
theorem walshCoordNat_succ_mod_two_eq_zero (r : ℕ) (μ : Fin 4) :
    walshCoordNat (r + 1) μ % 2 = 0 := by
  obtain ⟨k, hk⟩ := even_walshCoordNat_succ r μ
  rw [hk, Nat.mul_mod_right]

local instance neZero_scaleBox4D_cube4 (M_c : ℕ) [NeZero M_c] (s : ℕ) (μ : Fin 4) :
    NeZero (scaleBox4D s (cube4 M_c) μ) := by
  induction s with
  | zero => exact inferInstanceAs (NeZero M_c)
  | succ s ih => exact ⟨Nat.mul_ne_zero two_ne_zero ih.out⟩

/-- **`CRPS1` (`walshSite_succ_eq_blockSite4D_zeroParity`).**
    At every positive ladder height `r + 1`, `walshSite M_c (r + 1)` equals the zero-parity block
    origin `blockSite4D z₀ (fun _ ↦ false)` of its coarse block
    `z₀ = fineBlock4D (fun _ ↦ rfl) (walshSite M_c (r + 1))`. -/
theorem walshSite_succ_eq_blockSite4D_zeroParity (M_c : ℕ) [NeZero M_c] (r : ℕ) :
    walshSite M_c (r + 1) =
      blockSite4D (Nf := scaleBox4D (r + 1) (cube4 M_c))
        (fineBlock4D (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
          (fun _ : Fin 4 ↦ rfl) (walshSite M_c (r + 1)))
        (fun _ ↦ false) := by
  have hNf : ∀ μ : Fin 4,
      scaleBox4D (r + 1) (cube4 M_c) μ = 2 * scaleBox4D r (cube4 M_c) μ := fun _ ↦ rfl
  set y := walshSite M_c (r + 1)
  have hsym := (blockSiteEquiv hNf).apply_symm_apply y
  have hpar : ((blockSiteEquiv hNf).symm y).2 = (fun _ ↦ false) := by
    funext μ
    change decide ((y μ).val % 2 = 1) = false
    obtain ⟨k, hk⟩ := even_walshCoordNat_succ r μ
    have hy_val : (y μ).val = (2 * k) % (2 * scaleBox4D r (cube4 M_c) μ) := by
      dsimp only [y, walshSite]
      rw [hk, ZMod.val_natCast]
      rfl
    rw [hy_val, Nat.mul_mod_mul_left, Nat.mul_mod_right]
    decide
  change y = blockSite4D ((blockSiteEquiv hNf).symm y).1 (fun _ ↦ false)
  conv_lhs => rw [← hsym]
  change blockSite4D ((blockSiteEquiv hNf).symm y).1 ((blockSiteEquiv hNf).symm y).2 = _
  rw [hpar]

/-- **`CRPS1` (`walshSite_succ_eq_dblSite4D`).**
    Equivalent `dblSite4D` form of `walshSite_succ_eq_blockSite4D_zeroParity`. -/
theorem walshSite_succ_eq_dblSite4D (M_c : ℕ) [NeZero M_c] (r : ℕ) :
    walshSite M_c (r + 1) =
      dblSite4D (Nf := scaleBox4D (r + 1) (cube4 M_c))
        (fineBlock4D (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
          (fun _ : Fin 4 ↦ rfl) (walshSite M_c (r + 1))) :=
  (walshSite_succ_eq_blockSite4D_zeroParity M_c r).trans (blockSite4D_zeroParity _)

/-- **`CRPS1` (`plaqCubeCellCarrier4D_walshSite_eq`).**
    At every positive ladder height `r + 1`, `plaqCubeCellCarrier4D` at the coarse block of
    `walshSite M_c (r + 1)` pulls back along `carrierOnto L` identically to
    `plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1))`. -/
theorem plaqCubeCellCarrier4D_walshSite_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (M_c : ℕ) [NeZero M_c] (r : ℕ)
    (U : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G) :
    plaqCubeCellCarrier4D L (Nf := scaleBox4D (r + 1) (cube4 M_c))
        (Nc := scaleBox4D r (cube4 M_c)) (fun _ : Fin 4 ↦ rfl)
        (fineBlock4D (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
          (fun _ : Fin 4 ↦ rfl) (walshSite M_c (r + 1)))
        (fun e ↦ carrierOnto L (U e)) =
      plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1)) U := by
  have h1 := plaqCubeCellCarrier4D_carrierOnto_eq L
    (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
    (fun _ : Fin 4 ↦ rfl)
    (fineBlock4D (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
      (fun _ : Fin 4 ↦ rfl) (walshSite M_c (r + 1))) U
  exact h1.trans (congrArg (fun x ↦ plaqCubeCellField L.carrier.wilsonPlaq x U)
    (walshSite_succ_eq_blockSite4D_zeroParity M_c r).symm)

/-- **`CRPS1` (`oddCornerFoilSite4D`).**
    Odd-parity fine site `(1, 1, 1, 1)` on `cube4 4` inside coarse block `0` of `cube4 2`. -/
def oddCornerFoilSite4D : Site4D (cube4 4) :=
  fun _ ↦ 1

/-- **`CRPS1` (`oddCornerFoilOutLink4D`).**
    Fine link `((1, 2, 1, 1), 0)` on `cube4 4`, based in neighboring coarse block `(0, 1, 0, 0) ≠ 0`
    yet read by `3` of the `24` faces of `plaqCubeCellField` at `oddCornerFoilSite4D`. -/
def oddCornerFoilOutLink4D : Link4D (cube4 4) :=
  (fun μ ↦ if μ = (1 : Fin 4) then (2 : ZMod 4) else (1 : ZMod 4), (0 : Fin 4))

private def isOddCornerOutLinkBool (e : Link4D (cube4 4)) : Bool :=
  decide ((e.1 0).val = 1) && decide ((e.1 1).val = 2) &&
    decide ((e.1 2).val = 1) && decide ((e.1 3).val = 1) &&
    decide (e.2 = (0 : Fin 4))

private lemma isOddCornerOutLinkBool_eq_true_iff (e : Link4D (cube4 4)) :
    isOddCornerOutLinkBool e = true ↔ e = oddCornerFoilOutLink4D := by
  constructor
  · intro h
    unfold isOddCornerOutLinkBool at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hd⟩
    refine Prod.ext (funext fun μ ↦ ?_) hd
    fin_cases μ
    · exact ZMod.val_injective (cube4 4 0) h0
    · exact ZMod.val_injective (cube4 4 1) h1
    · exact ZMod.val_injective (cube4 4 2) h2
    · exact ZMod.val_injective (cube4 4 3) h3
  · rintro rfl
    decide

private def oddCornerFaceHitBool (f : CubeFace4D) : Bool :=
  let p : Plaquette4D (cube4 4) := (cubeShiftSite oddCornerFoilSite4D f.1.1, f.1.2)
  isOddCornerOutLinkBool (p.1, p.2.1.1) ||
    isOddCornerOutLinkBool (shiftSite4D p.1 p.2.1.2, p.2.1.1)

private lemma oddCorner_face_four_links_cases (f : CubeFace4D) :
    let p : Plaquette4D (cube4 4) := (cubeShiftSite oddCornerFoilSite4D f.1.1, f.1.2)
    let b0 := isOddCornerOutLinkBool (p.1, p.2.1.1)
    let b1 := isOddCornerOutLinkBool (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    let b2 := isOddCornerOutLinkBool (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    let b3 := isOddCornerOutLinkBool (p.1, p.2.1.2)
    (oddCornerFaceHitBool f = true ∧
      ((b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false) ∨
       (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false))) ∨
    (oddCornerFaceHitBool f = false ∧
      b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) := by
  revert f
  decide

private lemma card_oddCorner_hit_faces :
    (Finset.univ.filter (fun f : CubeFace4D ↦ oddCornerFaceHitBool f = true)).card = 3 := by
  decide

private lemma card_oddCorner_miss_faces :
    (Finset.univ.filter (fun f : CubeFace4D ↦ ¬ (oddCornerFaceHitBool f = true))).card = 21 := by
  decide

/-- **`CRPS1` (`plaqCubeCellField_oddCorner_not_coreBlock_local`).**
    Foil 1A: at the odd-offset site `oddCornerFoilSite4D` on `cube4 4` over `cube4 2`, perturbing
    the single exterior link `oddCornerFoilOutLink4D` leaves every link in the core block `0`
    unchanged yet shifts `plaqCubeCellField` by `(s g - s 1) / (8 * s 1) ≠ 0`. -/
theorem plaqCubeCellField_oddCorner_not_coreBlock_local
    {G : Type*} [Group G] (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {g : G} (hg : s g ≠ s 1) (h1 : s 1 ≠ 0) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    ∃ U₁ U₂ : Link4D (cube4 4) → G,
      (∀ e : Link4D (cube4 4),
        fineBlock4D hNf e.1 = fineBlock4D hNf oddCornerFoilSite4D → U₁ e = U₂ e) ∧
      plaqCubeCellField s oddCornerFoilSite4D U₁ ≠
        plaqCubeCellField s oddCornerFoilSite4D U₂ := by
  intro hNf
  let U₁ : Link4D (cube4 4) → G := fun _ ↦ 1
  let U₂ : Link4D (cube4 4) → G := fun e ↦ if isOddCornerOutLinkBool e = true then g else 1
  have hout_block : fineBlock4D hNf oddCornerFoilOutLink4D.1 ≠
      fineBlock4D hNf oddCornerFoilSite4D := by
    intro heq
    have h1_coord := congrFun heq (1 : Fin 4)
    revert h1_coord
    decide
  refine ⟨U₁, U₂, fun e he ↦ ?_, ?_⟩
  · have hne : e ≠ oddCornerFoilOutLink4D := fun h ↦ hout_block (h ▸ he)
    have hbf : isOddCornerOutLinkBool e ≠ true :=
      fun ht ↦ hne ((isOddCornerOutLinkBool_eq_true_iff e).mp ht)
    dsimp [U₁, U₂]
    rw [ite_eq_right hbf]
  · have hU₁_val : ∀ f : CubeFace4D,
        s (plaquetteHolonomy4D U₁ (cubeShiftSite oddCornerFoilSite4D f.1.1, f.1.2)) = s 1 := by
      intro f
      unfold plaquetteHolonomy4D
      simp [U₁]
    have hU₂_val : ∀ f : CubeFace4D,
        s (plaquetteHolonomy4D U₂ (cubeShiftSite oddCornerFoilSite4D f.1.1, f.1.2)) =
          if oddCornerFaceHitBool f = true then s g else s 1 := by
      intro f
      rcases oddCorner_face_four_links_cases f with
        ⟨hhit, ⟨hb0, hb1, hb2, hb3⟩ | ⟨hb0, hb1, hb2, hb3⟩⟩ |
        ⟨hmiss, hb0, hb1, hb2, hb3⟩
      · rw [ite_eq_left hhit]
        unfold plaquetteHolonomy4D
        dsimp [U₂]
        simp [hb0, hb1, hb2, hb3]
      · rw [ite_eq_left hhit]
        unfold plaquetteHolonomy4D
        dsimp [U₂]
        simp [hb0, hb1, hb2, hb3, hs_inv]
      · have hnot : ¬ (oddCornerFaceHitBool f = true) := by simp [hmiss]
        rw [ite_eq_right hnot]
        unfold plaquetteHolonomy4D
        dsimp [U₂]
        simp [hb0, hb1, hb2, hb3]
    have hsum1 : (∑ _f : CubeFace4D, s 1) = 24 * s 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; ring
    have hsum2 : (∑ f : CubeFace4D, if oddCornerFaceHitBool f = true then s g else s 1) =
        3 * s g + 21 * s 1 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        card_oddCorner_hit_faces, card_oddCorner_miss_faces]
      simp [nsmul_eq_mul]
    intro heq_field
    unfold plaqCubeCellField at heq_field
    simp only [hU₁_val, hU₂_val] at heq_field
    rw [hsum1, hsum2] at heq_field
    have h24 : (24 * s 1) ≠ 0 := mul_ne_zero (by norm_num) h1
    rw [div_left_inj' h24] at heq_field
    exact hg (by linarith)

/-- **`CRPS1` (`plaqCubeCellField_oddCorner_not_coreBlock_local_lie`).**
    Unconditional instantiation of `plaqCubeCellField_oddCorner_not_coreBlock_local` for every
    compact connected simple Lie group `(G, L)`. -/
theorem plaqCubeCellField_oddCorner_not_coreBlock_local_lie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    ∃ U₁ U₂ : Link4D (cube4 4) → G,
      (∀ e : Link4D (cube4 4),
        fineBlock4D hNf e.1 = fineBlock4D hNf oddCornerFoilSite4D → U₁ e = U₂ e) ∧
      plaqCubeCellField L.carrier.wilsonPlaq oddCornerFoilSite4D U₁ ≠
        plaqCubeCellField L.carrier.wilsonPlaq oddCornerFoilSite4D U₂ := by
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hs1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) := by
    change charPlaq G L.carrier.rep 1 = (L.repDim : ℝ)
    exact charPlaq_one_eq L.carrier.rep
  have hex_g : ∃ g : G, L.carrier.wilsonPlaq g ≠ L.carrier.wilsonPlaq 1 := by
    by_contra hall_not
    have hall : ∀ g : G, L.carrier.wilsonPlaq g = L.carrier.wilsonPlaq 1 :=
      fun g ↦ Classical.not_not.mp fun hne ↦ hall_not ⟨g, hne⟩
    apply ker_carrierHom_ne_top L
    rw [eq_top_iff]
    intro g _
    rw [MonoidHom.mem_ker]
    have hdef := unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq (carrierHom L g)
    have htr_eq : ((carrierHom L g : Matrix (Fin L.repDim) (Fin L.repDim) ℂ).trace).re =
        L.carrier.wilsonPlaq g := rfl
    have hg1 : ((carrierHom L g : Matrix (Fin L.repDim) (Fin L.repDim) ℂ).trace).re =
        (L.repDim : ℝ) := by
      rw [htr_eq, hall g, hs1]
    have hf0 : frobNorm ((carrierHom L g : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) = 0 := by
      have hsq0 :
          frobNorm ((carrierHom L g : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 = 0 := by
        linarith
      exact sq_eq_zero_iff.mp hsq0
    have hsub0 : (carrierHom L g : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 = 0 := by
      by_contra hne
      exact (frobNorm_pos_iff.mpr hne).ne' hf0
    ext i j
    have hij := congrFun (congrFun hsub0 i) j
    simpa [sub_eq_zero] using hij
  obtain ⟨g, hg⟩ := hex_g
  exact plaqCubeCellField_oddCorner_not_coreBlock_local L.carrier.wilsonPlaq
    L.carrier.wilsonPlaq_inv hg (by rw [hs1]; exact hd_pos.ne')

/-! ## Section 2 (`CRPS2`): Read-Schedule Linear Coupling Bands and Top-Rung Slope Refutation -/

private lemma faithfulOneLoopSlope_pos_crps
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d) : 0 < faithfulOneLoopSlope F_sc := by
  unfold faithfulOneLoopSlope
  have := F_sc.hc_R_pos
  positivity

/-- **`CRPS2` (`faithfulTwoLoopBetaSchedule_linear_floor`).**
    Along every `faithfulTwoLoopBetaSchedule F_sc β₁ δβ` with `2 * c₁ ≤ β₁` and `-c₁ ≤ δβ m`,
    `c₁ + (c₁ * Real.log 2) * (m : ℝ) ≤ faithfulTwoLoopBetaSchedule F_sc β₁ δβ m` for all `m`. -/
theorem faithfulTwoLoopBetaSchedule_linear_floor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {β₁ : ℝ} (hβ₁ : 2 * faithfulOneLoopSlope F_sc ≤ β₁)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (m : ℕ) :
    faithfulOneLoopSlope F_sc + (faithfulOneLoopSlope F_sc * Real.log 2) * (m : ℝ) ≤
      faithfulTwoLoopBetaSchedule F_sc β₁ δβ m := by
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := faithfulOneLoopSlope_pos_crps F_sc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinner : 1 ≤ β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2 := by
    have h2 : (2 : ℝ) ≤ β₁ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr (by linarith)
    have hm : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
    linarith
  have hlog_nn : 0 ≤ Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) :=
    Real.log_nonneg hinner
  have h51_nn : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
      Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) := by positivity
  unfold faithfulTwoLoopBetaSchedule
  have hδ := hδ_lo m
  linarith

/-- **`CRPS2` (`faithfulTwoLoopBetaSchedule_eventually_linear_band`).**
    Whenever `2 * c₁ ≤ β₁`, `-c₁ ≤ δβ m`, and `Tendsto δβ atTop (𝓝 0)`, the schedule
    `faithfulTwoLoopBetaSchedule F_sc β₁ δβ` eventually lies inside the two-sided linear band
    `[((c₁ * log 2) / 2) * (m + 1), (2 * (c₁ * log 2) + β₁) * (m + 1)]`. -/
theorem faithfulTwoLoopBetaSchedule_eventually_linear_band
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {β₁ : ℝ} (hβ₁ : 2 * faithfulOneLoopSlope F_sc ≤ β₁)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop,
      ((faithfulOneLoopSlope F_sc * Real.log 2) / 2) * ((m : ℝ) + 1) ≤
        faithfulTwoLoopBetaSchedule F_sc β₁ δβ m ∧
      faithfulTwoLoopBetaSchedule F_sc β₁ δβ m ≤
        (2 * (faithfulOneLoopSlope F_sc * Real.log 2) + β₁) * ((m : ℝ) + 1) := by
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := faithfulOneLoopSlope_pos_crps F_sc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have hexp := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at hexp
  have hδ_ev : ∀ᶠ m : ℕ in atTop, |δβ m| ≤ faithfulOneLoopSlope F_sc * Real.log 2 := by
    have hpos : 0 < faithfulOneLoopSlope F_sc * Real.log 2 := mul_pos hc₁ hlog2
    exact (Metric.tendsto_nhds.mp hδ_zero _ hpos).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero] at hm
      exact hm.le
  filter_upwards [hδ_ev, eventually_ge_atTop (Nat.ceil (β₁ / (faithfulOneLoopSlope F_sc *
      Real.log 2)) + 2)] with m hδm hm_ge
  constructor
  · have hfl := faithfulTwoLoopBetaSchedule_linear_floor F_sc hβ₁ hδ_lo m
    have hc_log : faithfulOneLoopSlope F_sc * Real.log 2 ≤ faithfulOneLoopSlope F_sc :=
      mul_le_of_le_one_right hc₁.le hlog2_le1
    have hsm : 0 ≤ (faithfulOneLoopSlope F_sc * Real.log 2) * (m : ℝ) := by positivity
    linarith
  · unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hinner_pos : 0 < β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2 := by
      have h2 : (2 : ℝ) ≤ β₁ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr (by linarith)
      have hm0 : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
      linarith
    have hlog_le : Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) ≤
        β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos hinner_pos
      linarith
    have h51 : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) ≤
        (51 / 121 : ℝ) * β₁ + (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
          (m : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog_le
        (by positivity : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ))
      have hrw : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) =
          (51 / 121 : ℝ) * β₁ + (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
            (m : ℝ) := by
        field_simp [hc₁.ne']
      rwa [hrw] at hm
    have hδ_up : δβ m ≤ faithfulOneLoopSlope F_sc * Real.log 2 := (abs_le.mp hδm).2
    have hsm_nn : 0 ≤ (faithfulOneLoopSlope F_sc * Real.log 2) * (m : ℝ) := by positivity
    have hβ₁_nn : 0 ≤ β₁ := by linarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hβ_le_βm : β₁ ≤ β₁ * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hm_ge1 hβ₁_nn
      linarith
    have hc₁_nn : 0 ≤ faithfulOneLoopSlope F_sc * Real.log 2 := (mul_pos hc₁ hlog2).le
    have hcomm : (m : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) =
        (faithfulOneLoopSlope F_sc * Real.log 2) * (m : ℝ) := mul_comm _ _
    have hrhs : (2 * (faithfulOneLoopSlope F_sc * Real.log 2) + β₁) * ((m : ℝ) + 1) =
        2 * (faithfulOneLoopSlope F_sc * Real.log 2) * (m : ℝ) +
          2 * (faithfulOneLoopSlope F_sc * Real.log 2) + β₁ * (m : ℝ) + β₁ := by
      ring
    linarith

/-- **`CRPS2` (`singleBall_padRadius_exceeds_linearCap_at_topRung`).**
    Kernel refutation of the single-ball top-rung slope assumption: whenever
    `c_sw * (c₁ * Real.log 2) < (C₀ : ℝ)` (which holds whenever `1 ≤ C₀` and
    `c_sw * c₁ * log 2 < 1`), along `faithfulTwoLoopBetaSchedule F_sc β₁ δβ` with `δβ → 0`,
    the top-rung pad radius `C₀ * (m + 1)` eventually exceeds `c_sw * β_sc(m)`. -/
theorem singleBall_padRadius_exceeds_linearCap_at_topRung
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {β₁ c_sw : ℝ} {C₀ : ℕ}
    (hcsw_nn : 0 ≤ c_sw)
    (hslope_lt : c_sw * (faithfulOneLoopSlope F_sc * Real.log 2) < (C₀ : ℝ))
    (hβ₁ : 2 * faithfulOneLoopSlope F_sc ≤ β₁)
    {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop,
      c_sw * faithfulTwoLoopBetaSchedule F_sc β₁ δβ m < ((C₀ * (m + 1) : ℕ) : ℝ) := by
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := faithfulOneLoopSlope_pos_crps F_sc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set s₀ : ℝ := faithfulOneLoopSlope F_sc * Real.log 2
  have hs₀_pos : 0 < s₀ := mul_pos hc₁ hlog2
  set gap : ℝ := (C₀ : ℝ) - c_sw * s₀
  have hgap_pos : 0 < gap := sub_pos.mpr hslope_lt
  have hδ_ev : ∀ᶠ m : ℕ in atTop, |δβ m| ≤ 1 :=
    (Metric.tendsto_nhds.mp hδ_zero 1 zero_lt_one).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero] at hm; exact hm.le
  let ε : ℝ := gap / (4 * (c_sw + 1) * (s₀ + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let M_cut : ℕ := Nat.ceil ((c_sw * (|β₁| + 1 +
      faithfulOneLoopSlope F_sc * (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) +
        |Real.log (1 / ε)|)) + 1) / (gap / 2)) + 2
  filter_upwards [hδ_ev, eventually_ge_atTop M_cut] with m hδm hm_ge
  have hinner_pos : 0 < β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2 := by
    have h2 : (2 : ℝ) ≤ β₁ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr (by linarith)
    have hm0 : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
    linarith
  have hlog_eps : Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) ≤
      ε * (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) + Real.log (1 / ε) := by
    have hprod_pos : 0 < ε * (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) :=
      mul_pos hε_pos hinner_pos
    have h1 := Real.log_le_sub_one_of_pos hprod_pos
    rw [Real.log_mul hε_pos.ne' hinner_pos.ne'] at h1
    have hinv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  have h51_le : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
        Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) ≤
      faithfulOneLoopSlope F_sc *
        (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) + |Real.log (1 / ε)|) +
      s₀ * ε * (m : ℝ) := by
    have h51_1 : (51 / 121 : ℝ) ≤ 1 := by norm_num
    have hlog_nn : 0 ≤ Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) := by
      apply Real.log_nonneg
      have h2 : (2 : ℝ) ≤ β₁ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr (by linarith)
      have hm0 : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
      linarith
    have hstep1 : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) ≤
        faithfulOneLoopSlope F_sc *
          Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) := by
      nlinarith
    have hstep2 := mul_le_mul_of_nonneg_left hlog_eps hc₁.le
    have habs_b : β₁ / faithfulOneLoopSlope F_sc ≤ |β₁| / faithfulOneLoopSlope F_sc + 1 := by
      have hb : β₁ ≤ |β₁| := le_abs_self β₁
      have hd := div_le_div_of_nonneg_right hb hc₁.le
      linarith
    have habs_l : Real.log (1 / ε) ≤ |Real.log (1 / ε)| := le_abs_self _
    have hstep3 : faithfulOneLoopSlope F_sc *
          (ε * (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) + Real.log (1 / ε)) ≤
        faithfulOneLoopSlope F_sc *
          (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1 + (m : ℝ) * Real.log 2) +
            |Real.log (1 / ε)|) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le) habs_l) hc₁.le
    have hrew : faithfulOneLoopSlope F_sc *
          (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1 + (m : ℝ) * Real.log 2) +
            |Real.log (1 / ε)|) =
        faithfulOneLoopSlope F_sc *
          (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) + |Real.log (1 / ε)|) +
          s₀ * ε * (m : ℝ) := by
      dsimp only [s₀]; ring
    linarith [hstep1, hstep2, hstep3, hrew]
  have hε_small : c_sw * (s₀ * ε) ≤ gap / 2 := by
    have hnum : c_sw * s₀ ≤ (c_sw + 1) * (s₀ + 1) := by nlinarith [hs₀_pos]
    have hd_pos : 0 < 4 * (c_sw + 1) * (s₀ + 1) := by positivity
    dsimp only [ε]
    calc c_sw * (s₀ * (gap / (4 * (c_sw + 1) * (s₀ + 1))))
        = gap * ((c_sw * s₀) / (4 * (c_sw + 1) * (s₀ + 1))) := by ring
      _ ≤ gap * (((c_sw + 1) * (s₀ + 1)) / (4 * (c_sw + 1) * (s₀ + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hgap_pos.le
          exact div_le_div_of_nonneg_right hnum hd_pos.le
      _ = gap / 4 := by
          have hne : (c_sw + 1) * (s₀ + 1) ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ gap / 2 := by linarith
  have hm_big : c_sw * (|β₁| + 1 +
      faithfulOneLoopSlope F_sc * (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) +
        |Real.log (1 / ε)|)) + 1 ≤ (gap / 2) * (m : ℝ) := by
    have hceil := Nat.le_ceil ((c_sw * (|β₁| + 1 +
      faithfulOneLoopSlope F_sc * (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) +
        |Real.log (1 / ε)|)) + 1) / (gap / 2))
    have hm_cast : (M_cut : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hlt_m : ((c_sw * (|β₁| + 1 +
        faithfulOneLoopSlope F_sc * (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) +
          |Real.log (1 / ε)|)) + 1) / (gap / 2)) ≤ (m : ℝ) := by
      dsimp only [M_cut] at hm_cast
      push_cast at hm_cast
      linarith
    have hg2 : 0 < gap / 2 := by linarith
    have hmp := (div_le_iff₀ hg2).mp hlt_m
    linarith [show (m : ℝ) * (gap / 2) = (gap / 2) * (m : ℝ) by ring]
  unfold faithfulTwoLoopBetaSchedule
  dsimp only
  have hδ_up : δβ m ≤ 1 := (abs_le.mp hδm).2
  have hβ_abs : β₁ ≤ |β₁| := le_abs_self β₁
  have hmul_sched := mul_le_mul_of_nonneg_left
    (show β₁ + (m : ℝ) * s₀ +
        faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β₁ / faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2) + δβ m ≤
      |β₁| + 1 +
        faithfulOneLoopSlope F_sc *
          (ε * (|β₁| / faithfulOneLoopSlope F_sc + 1) + |Real.log (1 / ε)|) +
        (s₀ + s₀ * ε) * (m : ℝ) by linarith [h51_le, hδ_up, hβ_abs])
    hcsw_nn
  have hC0_nn : (0 : ℝ) ≤ (C₀ : ℝ) := Nat.cast_nonneg C₀
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmul_m := mul_le_mul_of_nonneg_right hε_small hm_nn
  push_cast
  dsimp only [s₀, gap] at hmul_sched hmul_m hm_big ⊢
  linarith

/-- **`CRPS2` (`asymptotic_lastColdSchedule_eventually_linear_floor`).**
    Any schedule `β_sc : ℕ → ℝ` within bounded remainder `C_a` of a two-loop trajectory with
    positive slope `c₁ > 0` eventually satisfies
    `((c₁ * Real.log 2) / 2) * ((m : ℝ) + 1) ≤ β_sc m`. -/
theorem asymptotic_lastColdSchedule_eventually_linear_floor
    {c₁ b₀ C_a : ℝ} (hc₁ : 0 < c₁) {β_sc : ℕ → ℝ}
    (hasymp : ∀ᶠ m : ℕ in atTop,
      |β_sc m - (b₀ + (m : ℝ) * (c₁ * Real.log 2) +
        c₁ * (51 / 121 : ℝ) * Real.log ((m : ℝ) + 2))| ≤ C_a) :
    ∀ᶠ m : ℕ in atTop, ((c₁ * Real.log 2) / 2) * ((m : ℝ) + 1) ≤ β_sc m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs_pos : 0 < (c₁ * Real.log 2) / 2 := by positivity
  let M₀ : ℕ := Nat.ceil ((|b₀| + |C_a| + c₁ * Real.log 2) / ((c₁ * Real.log 2) / 2)) + 2
  filter_upwards [hasymp, eventually_ge_atTop M₀] with m hm hm_ge
  have hlo : b₀ + (m : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log ((m : ℝ) + 2) - C_a ≤ β_sc m := by
    have h := (abs_le.mp hm).1; linarith
  have hlog_nn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log ((m : ℝ) + 2) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  have hm_big : |b₀| + |C_a| + c₁ * Real.log 2 ≤ ((c₁ * Real.log 2) / 2) * (m : ℝ) := by
    have hceil := Nat.le_ceil ((|b₀| + |C_a| + c₁ * Real.log 2) / ((c₁ * Real.log 2) / 2))
    have hcast : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hdiv : (|b₀| + |C_a| + c₁ * Real.log 2) / ((c₁ * Real.log 2) / 2) ≤ (m : ℝ) := by
      dsimp only [M₀] at hcast; push_cast at hcast; linarith
    have hmp := (div_le_iff₀ hs_pos).mp hdiv
    linarith [show (m : ℝ) * ((c₁ * Real.log 2) / 2) = ((c₁ * Real.log 2) / 2) * (m : ℝ) by ring]
  have hb_lo : -|b₀| ≤ b₀ := neg_abs_le b₀
  have hC_up : C_a ≤ |C_a| := le_abs_self C_a
  linarith

/-- **`CRPS2` (`bounded_schedule_fails_linear_floor_foil`).**
    Foil 2A (abelian `U(1)` / finite-group bounded-coupling plateau): any schedule `β_foil`
    bounded above by `B_max` fails every positive eventual linear lower bound. -/
theorem bounded_schedule_fails_linear_floor_foil
    {β_foil : ℕ → ℝ} {B_max c_lin : ℝ}
    (hbd : ∀ m : ℕ, β_foil m ≤ B_max) (hc_pos : 0 < c_lin) :
    ¬ (∀ᶠ m : ℕ in atTop, c_lin * ((m : ℝ) + 1) ≤ β_foil m) := by
  intro hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let m₁ : ℕ := max N₀ (Nat.ceil (max 0 B_max / c_lin) + 1)
  have h1 := hN₀ m₁ (le_max_left _ _)
  have h2 := hbd m₁
  have hm_gt : max 0 B_max / c_lin < (m₁ : ℝ) := by
    have hle : Nat.ceil (max 0 B_max / c_lin) + 1 ≤ m₁ := le_max_right _ _
    have hc : (Nat.ceil (max 0 B_max / c_lin) : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hle
    have hceil := Nat.le_ceil (max 0 B_max / c_lin)
    linarith
  have hmul : max 0 B_max < c_lin * (m₁ : ℝ) := by
    have h := (div_lt_iff₀ hc_pos).mp hm_gt
    linarith
  have hB : B_max ≤ max 0 B_max := le_max_right 0 B_max
  nlinarith

/-! ## Section 3 (`CRPS3`): Direct `plaqCubeCellField` Root-1008 Instantiations and Unconditional
    Two-Case All-Rung `(1 / 32) ^ (j + 1)` Shield -/

/-- **`CRPS3` (`stepSetCondExpect_plaqCubeCell_capped_shield_all_outsides`).**
    Direct instantiation of Root 1008's `oneRung_mean_near_refPickup_all_outsides` on the 24-face
    hypercube boundary cell observable `plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)`
    with `B = 1` and `C_lip = 6 / √(L.repDim)` discharged unconditionally via
    `plaqCubeCellCarrier4D_laws`. -/
theorem stepSetCondExpect_plaqCubeCell_capped_shield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw T_c_max β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {M_c : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
        (z₀ : Site4D (cube4 M_c)) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        (_hMc : 2 * (ρ + D_sh + 4) + 1 < M_c)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh) → S e)
        (Vc : Link4D (cube4 M_c) → G) {T_c : ℝ}
        (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hcap : 12 * (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (_hVc : ∀ P_c : Plaquette4D (cube4 M_c),
          P_c.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq
              (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc| ≤
          C_sh * θ_sh ^ ρ := by
  let C_lip : ℝ := 6 / Real.sqrt (L.repDim : ℝ)
  have hClip_nn : 0 ≤ C_lip := by dsimp [C_lip]; positivity
  obtain ⟨D_sh, r_sf, c_sw, T_c_max, β_sh, C_sh, θ_sh,
      hD_pos, hrsf_pos, hrm100, hcsw_pos, hTc_pos, hβ_1, hCsh_pos, hθ_pos, hθ_lt1, hmain⟩ :=
    oneRung_mean_near_refPickup_all_outsides L ha_pos ha_max hClip_nn
  refine ⟨D_sh, c_sw, T_c_max, β_sh, C_sh, θ_sh,
    hD_pos, hcsw_pos, hTc_pos, hβ_1, hCsh_pos, hθ_pos, hθ_lt1, ?_⟩
  intro M_c _ Nf _ hNf z₀ ρ hρ hMc S _ hS Vc T_c hTc_nn hTc_le hcap hVc β hβ hρ_sw U
  obtain ⟨hΨ_c, hΨ_bd, hΨ_inv_all, hΨ_loc, hΨ_lip_gen⟩ := plaqCubeCellCarrier4D_laws L hNf z₀
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
    hrm100.trans (by norm_num : (1 / 100 : ℝ) ≤ 1 / 16)
  have hraw := hmain hNf z₀ hρ hMc S hS Vc hTc_nn hTc_le hcap hVc hβ hρ_sw
    (plaqCubeCellCarrier4D L hNf z₀) (B := 1) hΨ_c hΨ_bd hΨ_loc
    (fun γ _ U' ↦ hΨ_inv_all γ U')
    (fun y y' hy hy' ↦ by
      have hl := hΨ_lip_gen ρ
        (nonTreeBgToGroupField L (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
        hrsf_pos hr16 y y' hy hy'
      simpa [C_lip] using hl)
    U
  have hfn : (fun U' : Link4D Nf → G ↦
        plaqCubeCellCarrier4D L hNf z₀ (fun e ↦ carrierOnto L (U' e))) =
      plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀) := by
    funext U'
    rw [plaqCubeCellCarrier4D_carrierOnto_eq, blockSite4D_zeroParity]
  rw [hfn, one_mul] at hraw
  exact hraw

/-- **`CRPS3` (`stepSetCondExpect_plaqCubeCell_strideGroups_shield_all_outsides`).**
    Direct instantiation of Root 1008's `oneRung_strideGroups_shield_all_outsides` on
    `plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)` across **every** doubled 4D torus
    `Nf = 2 * Nc` (general anisotropic `Nc`, zero `ρ ≤ c_sw * β` cap). -/
theorem stepSetCondExpect_plaqCubeCell_strideGroups_shield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g δ_max : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (K + 1) e → S e)
        (_hS₀ : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (concentricBlockAnnulus4D z₀ 0 (n + 1))) → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ n (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < K,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2)
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (6 / Real.sqrt (L.repDim : ℝ)) * chainSlopeConst κ ℓ_c lam₀ n / κ
        let p_rough := g * Real.exp (-(c_gain * β / 4))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc| ≤
          2 * ε₁ + 4 * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1)) := by
  obtain ⟨r_sf, _, _, D₀, c_gain, T_c_max, β_c,
      hrsf_pos, hrm100, _, _, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hstride⟩ :=
    oneRung_strideGroups_shield_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c,
    hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep K g δ_max hg₀ hg S _ hS_nest hS₀ hS
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ hδ_max hδ_le hθ_half U
  obtain ⟨hΨ_c, hΨ_bd, hΨ_inv_all, hΨ_loc, hΨ_lip_gen⟩ := plaqCubeCellCarrier4D_laws L hNf z₀
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
    hrm100.trans (by norm_num : (1 / 100 : ℝ) ≤ 1 / 16)
  have hLG_nn : 0 ≤ 6 / Real.sqrt (L.repDim : ℝ) := by positivity
  have hraw := hstride hNf z₀ n h0 hstep K hg₀ hg S hS_nest hS₀ hS
    Vc hTc_nn hTc_le hVc₀ hVc hβ
    (plaqCubeCellCarrier4D L hNf z₀) (BΨ := 1) (L_G := 6 / Real.sqrt (L.repDim : ℝ))
    (δ_max := δ_max) hΨ_c hLG_nn hΨ_bd hΨ_loc
    (fun γ _ U' ↦ hΨ_inv_all γ U')
    (fun y y' hy hy' ↦ hΨ_lip_gen n
      (nonTreeBgToGroupField L (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
      hrsf_pos hr16 y y' hy hy')
    hδ_max hδ_le hθ_half U
  dsimp only at hraw ⊢
  have hfn : (fun U' : Link4D Nf → G ↦
        plaqCubeCellCarrier4D L hNf z₀ (fun e ↦ carrierOnto L (U' e))) =
      plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀) := by
    funext U'
    rw [plaqCubeCellCarrier4D_carrierOnto_eq, blockSite4D_zeroParity]
  rw [hfn, mul_one] at hraw
  exact hraw

private lemma card_concentricBlockBall4D_le_crps {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R : ℕ) :
    (concentricBlockBall4D z₀ R).card ≤ (2 * R + 1) ^ 4 := by
  let emb : (Fin 4 → Fin (2 * R + 1)) → Site4D Nc :=
    fun f μ ↦ z₀ μ - (R : ZMod (Nc μ)) + ((f μ : ℕ) : ZMod (Nc μ))
  have hsub : concentricBlockBall4D z₀ R ⊆ Finset.univ.image emb := by
    intro w hw
    have hd : siteInfDist z₀ w ≤ R := (Finset.mem_filter.mp hw).2
    have hcoord : ∀ μ : Fin 4, ∃ i : Fin (2 * R + 1),
        w μ = z₀ μ - (R : ZMod (Nc μ)) + ((i : ℕ) : ZMod (Nc μ)) := fun μ ↦ by
      have hμ : torusCoordDist (Nc μ) (z₀ μ) (w μ) ≤ R := by
        unfold siteInfDist at hd
        exact (Finset.le_sup (f := fun ν ↦ torusCoordDist (Nc ν) (z₀ ν) (w ν))
          (Finset.mem_univ μ)).trans hd
      unfold torusCoordDist at hμ
      rcases min_cases ((z₀ μ - w μ).val) ((w μ - z₀ μ).val) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hμ
        let t := (z₀ μ - w μ).val
        refine ⟨⟨R - t, by omega⟩, ?_⟩
        have ht : ((t : ℕ) : ZMod (Nc μ)) = z₀ μ - w μ := ZMod.natCast_zmod_val (z₀ μ - w μ)
        have hsub_nat : ((R - t : ℕ) : ZMod (Nc μ)) = (R : ZMod (Nc μ)) - (t : ZMod (Nc μ)) :=
          Nat.cast_sub hμ
        rw [hsub_nat, ht]
        ring
      · rw [hm] at hμ
        let t := (w μ - z₀ μ).val
        refine ⟨⟨R + t, by omega⟩, ?_⟩
        have ht : ((t : ℕ) : ZMod (Nc μ)) = w μ - z₀ μ := ZMod.natCast_zmod_val (w μ - z₀ μ)
        push_cast
        rw [ht]
        ring
    choose f hf using hcoord
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, funext fun μ ↦ (hf μ).symm⟩
  calc (concentricBlockBall4D z₀ R).card
      ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4 → Fin (2 * R + 1))).card := Finset.card_image_le
    _ = (2 * R + 1) ^ 4 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma annulusShellDim4D_le_ball_crps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n k R : ℕ) (hR : r_in + (n + 1) ≤ R) :
    (annulusShellDim4D L hNf z₀ r_in (n + 1) k : ℝ) ≤
      ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
  have hsub : annulusBlockShell4D z₀ r_in (n + 1) k ⊆ concentricBlockBall4D z₀ R := by
    intro w hw
    unfold annulusBlockShell4D at hw
    by_cases hk : k ≤ n + 1
    · rw [ite_eq_left hk] at hw
      have hdist : siteInfDist z₀ w = r_in + (n + 1 - k) := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
    · rw [ite_eq_right hk] at hw
      exact absurd hw (Finset.notMem_empty w)
  have hc : (annulusBlockShell4D z₀ r_in (n + 1) k).card ≤ (2 * R + 1) ^ 4 :=
    (Finset.card_le_card hsub).trans (card_concentricBlockBall4D_le_crps z₀ R)
  have hdim : annulusShellDim4D L hNf z₀ r_in (n + 1) k =
      (49 * blockFibreLieDim L) * (annulusBlockShell4D z₀ r_in (n + 1) k).card := by
    change Fintype.card (NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ r_in (n + 1) k)) *
        blockFibreLieDim L = _
    rw [card_nonTreeIn4D_eq_fortyNine_mul hNf]; ring
  have hnat : annulusShellDim4D L hNf z₀ r_in (n + 1) k ≤
      (49 * blockFibreLieDim L) * (2 * R + 1) ^ 4 := by
    rw [hdim]; exact Nat.mul_le_mul_left _ hc
  exact_mod_cast hnat

private lemma nat_le_two_pow_real (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

private lemma regCollarBlocks_mono_crps {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (A : Finset (Site4D Nc)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    regCollarBlocks Nc r₁ A ⊆ regCollarBlocks Nc r₂ A := by
  intro w hw
  obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, y, hy, hwy.trans hr⟩

private lemma sqrt_pow_crps {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, Real.sqrt (x ^ m) = Real.sqrt x ^ m
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), sqrt_pow_crps hx m, pow_succ]

set_option maxHeartbeats 800000 in
-- Under the library module name Lake ended this proof in a heartbeat timeout at the default
-- limit of 200,000 (record `unify/agy/land/land_r1030.refused.*.out`, 2026-12-10); the scratch
-- compile of the same text passed at the default. The limit is raised fourfold, not counted.
/-- **`CRPS3` (`allRung_twoCase_plaqCubeCell_shield_le_inv32_pow`).**
    Unconditional two-case all-rung `(1 / 32) ^ (j + 1)` shield for `plaqCubeCellField` at a
    block origin on `stepSetCondExpect`: combines Case 1 (`C_split * (j + 1) ^ 6 ≤ c_sw * β`,
    Root 1008 single-ball shield at the radius `C_split * (j + 1)`, the chart cap asked there
    alone and at the linear radius `C_lin * (j + 1)`) with Case 2
    (`c_sw * β < C_split * (j + 1) ^ 6` and `c_lin * (j + 1) ≤ β`, Root 1008 stride-group
    shield with `n = C_n * (j + 1)` and `K = 5 * (j + 1)`, no chart cap), eliminating the
    `ρ ≤ c_sw * β` ceiling across **all** rungs `j : ℕ` along every linearly growing coupling
    schedule. -/
theorem allRung_twoCase_plaqCubeCell_shield_le_inv32_pow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {c_lin : ℝ} (hclin_pos : 0 < c_lin) :
    ∃ (C_rad C_split C_lin : ℕ) (c_sw T_c_max β_all C_all : ℝ),
      0 < C_rad ∧ 0 < C_split ∧ 0 < C_lin ∧ 0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_all ∧
      0 < C_all ∧
      ∀ (j : ℕ) {M_j : ℕ} [NeZero M_j]
        (_hMj : 2 * (C_rad * (j + 1) ^ 2 + 4) + 1 < M_j)
        {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_j μ)
        (z₀ : Site4D (cube4 M_j))
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := cube4 M_j) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (C_rad * (j + 1) ^ 2) → S e)
        (Vc : Link4D (cube4 M_j) → G) {T_c : ℝ}
        (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max) {β : ℝ}
        (_hcap : (C_split : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 6 ≤ c_sw * β →
          12 * (2 * ((C_lin * (j + 1) : ℕ) : ℝ) + 1) ^ 2 *
            Real.sqrt (2 * ((C_lin * (j + 1) : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (_hVc : ∀ P_c : Plaquette4D (cube4 M_j),
          P_c.1 ∈ concentricBlockBall4D z₀ (C_rad * (j + 1) ^ 2 + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hβ_all : β_all ≤ β) (_hβ_lin : c_lin * ((j + 1 : ℕ) : ℝ) ≤ β)
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_j) L.carrier.wilsonPlaq
              (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc| ≤
          C_all * (1 / 32 : ℝ) ^ (j + 1) := by
  obtain ⟨D_sh, c_sw, T_c_1, β_sh, C_sh, θ_sh,
      hDsh_pos, hcsw_pos, hTc1_pos, hβsh_1, hCsh_pos, hθ_pos, hθ_lt1, hcase1⟩ :=
    stepSetCondExpect_plaqCubeCell_capped_shield_all_outsides L ha_pos ha_max
  obtain ⟨r_sf, D₀, c_gain, T_c_2, β_c2,
      hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc2_pos, hβc2_1, hcase2⟩ :=
    stepSetCondExpect_plaqCubeCell_strideGroups_shield_all_outsides L ha_pos ha_max
  have hθ_tend : Tendsto (fun m : ℕ ↦ θ_sh ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1
  obtain ⟨C₀_raw, hC₀_raw⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hθ_tend (1 / 32) (by norm_num)).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hθ_pos.le m)] at hm
      exact hm.le)
  let C₀ : ℕ := max 1 C₀_raw
  have hC₀_pos : 1 ≤ C₀ := le_max_left 1 C₀_raw
  have hθ_C₀ : θ_sh ^ C₀ ≤ 1 / 32 := hC₀_raw C₀ (le_max_right 1 C₀_raw)
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_eff : ℝ := max (Real.sqrt (annulusCleanContractionRatio L a_ker)) (1 / 2)
  have hqeff_pos : 0 < q_eff := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hqeff_lt1 : q_eff < 1 :=
    max_lt ((Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one) (by norm_num)
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hsq_d_pos : 0 < Real.sqrt (L.repDim : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (L.repDim : ℝ) := by
    have h2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
    linarith
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  obtain ⟨Cℓ, hCℓ_def⟩ : ∃ x : ℝ,
      x = 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker := ⟨_, rfl⟩
  obtain ⟨Clam, hClam_def⟩ : ∃ x : ℝ,
      x = 72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker := ⟨_, rfl⟩
  obtain ⟨Cκ, hCκ_def⟩ : ∃ x : ℝ,
      x = (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker := ⟨_, rfl⟩
  have hCκ_pos : 0 < Cκ := by rw [hCκ_def]; positivity
  have hCℓ_pos : 0 < Cℓ := by
    have hck := cleanStapledKerCrossConst_pos L; rw [hCℓ_def]; positivity
  have hClam_pos : 0 < Clam := by rw [hClam_def]; positivity
  obtain ⟨Base_pre, hBase_def⟩ : ∃ x : ℝ, x =
      (4 * (Cℓ * Clam / Cκ) * ((49 * blockFibreLieDim L : ℕ) : ℝ) * r_sf * ((C₀ : ℝ) / c_sw) +
        12 * (Cℓ * Clam / Cκ ^ 2) *
          Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)) *
        ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hbf_pos : 0 < blockFibreLieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hBase_pos : 0 < Base_pre := by
    rw [hBase_def]
    have hsq49 : 0 < Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by decide) hbf_pos))
    have h49 : 0 < ((49 * blockFibreLieDim L : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by decide) hbf_pos)
    positivity
  let s_mid : ℝ := (1 + q_eff) / 2
  have hsmid_pos : 0 < s_mid := by dsimp [s_mid]; linarith
  have hsmid_lt1 : s_mid < 1 := by dsimp [s_mid]; linarith
  have hq_lt_s : q_eff < s_mid := by dsimp [s_mid]; linarith
  let r_rat : ℝ := q_eff / s_mid
  have hrr_pos : 0 < r_rat := div_pos hqeff_pos hsmid_pos
  have hrr_lt1 : r_rat < 1 := (div_lt_one hsmid_pos).mpr hq_lt_s
  let α_r : ℝ := Real.log (1 / r_rat)
  have hαr_pos : 0 < α_r := Real.log_pos ((one_lt_div hrr_pos).mpr hrr_lt1)
  let M_p : ℝ := max 9 (8 / α_r)
  have hMp_pos : 0 < M_p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hpoly_all : ∀ m : ℕ, ((2 * m + 9 : ℕ) : ℝ) ^ 4 * q_eff ^ m ≤ M_p ^ 4 * s_mid ^ m := by
    intro m
    have hlin : ((2 * m + 9 : ℕ) : ℝ) ≤ M_p * (1 + (α_r / 4) * (m : ℝ)) := by
      have h9 : (9 : ℝ) ≤ M_p := le_max_left _ _
      have h8 : 8 / α_r ≤ M_p := le_max_right _ _
      have hm_eq : 2 * (m : ℝ) = (8 / α_r) * ((α_r / 4) * (m : ℝ)) := by
        field_simp [hαr_pos.ne']; ring
      have hm_le : 2 * (m : ℝ) ≤ M_p * ((α_r / 4) * (m : ℝ)) := by
        rw [hm_eq]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
      push_cast; linarith
    have hp4 : ((2 * m + 9 : ℕ) : ℝ) ^ 4 ≤ M_p ^ 4 * (1 + (α_r / 4) * (m : ℝ)) ^ 4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 4).trans_eq (mul_pow _ _ 4)
    have hexp1 : 1 + (α_r / 4) * (m : ℝ) ≤ Real.exp ((α_r / 4) * (m : ℝ)) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    have hexp4 : (1 + (α_r / 4) * (m : ℝ)) ^ 4 ≤ (1 / r_rat) ^ m := by
      calc (1 + (α_r / 4) * (m : ℝ)) ^ 4
          ≤ (Real.exp ((α_r / 4) * (m : ℝ))) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hexp1 4
        _ = Real.exp ((4 : ℕ) * ((α_r / 4) * (m : ℝ))) :=
            (Real.exp_nat_mul ((α_r / 4) * (m : ℝ)) 4).symm
        _ = Real.exp ((m : ℝ) * α_r) := by push_cast; congr 1; ring
        _ = (Real.exp α_r) ^ m := Real.exp_nat_mul α_r m
        _ = (1 / r_rat) ^ m := by dsimp [α_r]; rw [Real.exp_log (div_pos zero_lt_one hrr_pos)]
    have hcancel : (1 / r_rat) ^ m * q_eff ^ m = s_mid ^ m := by
      rw [← mul_pow]; dsimp [r_rat]
      congr 1; field_simp [hqeff_pos.ne', hsmid_pos.ne']
    calc ((2 * m + 9 : ℕ) : ℝ) ^ 4 * q_eff ^ m
        ≤ (M_p ^ 4 * (1 + (α_r / 4) * (m : ℝ)) ^ 4) * q_eff ^ m :=
          mul_le_mul_of_nonneg_right hp4 (pow_nonneg hqeff_pos.le m)
      _ ≤ (M_p ^ 4 * (1 / r_rat) ^ m) * q_eff ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp4 (pow_nonneg hMp_pos.le 4))
            (pow_nonneg hqeff_pos.le m)
      _ = M_p ^ 4 * ((1 / r_rat) ^ m * q_eff ^ m) := mul_assoc _ _ _
      _ = M_p ^ 4 * s_mid ^ m := by rw [hcancel]
  have hs_tend : Tendsto (fun m : ℕ ↦ s_mid ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hsmid_pos.le hsmid_lt1
  obtain ⟨target_s, hts_def⟩ : ∃ x : ℝ,
      x = 1 / (16384 * 256 * ((Base_pre + 1) * M_p ^ 4)) := ⟨_, rfl⟩
  have hts_pos : 0 < target_s := by rw [hts_def]; positivity
  obtain ⟨C_n_raw, hCn_raw⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hs_tend target_s hts_pos).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hsmid_pos.le m)] at hm
      exact hm.le)
  let C_n : ℕ := max 1 C_n_raw
  have hCn_pos : 1 ≤ C_n := le_max_left 1 C_n_raw
  have hs_Cn : s_mid ^ C_n ≤ target_s := hCn_raw C_n (le_max_right 1 C_n_raw)
  let C_rad : ℕ := max (C₀ + D_sh + 8) (7 * (D₀ + 9) * (2 * C_n + 9))
  have hCrad_pos : 0 < C_rad := lt_of_lt_of_le (by omega) (le_max_left _ _)
  let T_c_max : ℝ := min T_c_1 T_c_2
  have hTc_pos : 0 < T_c_max := lt_min hTc1_pos hTc2_pos
  obtain ⟨c_ec, hcec_def⟩ : ∃ x : ℝ, x = c_gain / 4 := ⟨_, rfl⟩
  have hcec_pos : 0 < c_ec := by rw [hcec_def]; exact div_pos hcg_pos (by norm_num)
  obtain ⟨G_pre, hGpre_def⟩ : ∃ x : ℝ, x = ((3 * C_rad : ℕ) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hGpre_pos : 0 < G_pre := by rw [hGpre_def]; positivity
  obtain ⟨K_theta, hKth_def⟩ : ∃ x : ℝ,
      x = 2 * (1 + 2 * Real.exp 1) * G_pre * (16 / (c_ec * c_lin)) ^ 8 := ⟨_, rfl⟩
  obtain ⟨β_theta, hβth_def⟩ : ∃ x : ℝ,
      x = (2 / c_ec) * Real.log (max 1 K_theta) + 1 := ⟨_, rfl⟩
  let β_all : ℝ := max β_sh (max β_c2 β_theta)
  have hβall_1 : 1 ≤ β_all := hβsh_1.trans (le_max_left _ _)
  let C_all : ℝ := max C_sh (5 + 16 * Real.exp 1 ^ 2)
  have hCall_pos : 0 < C_all := lt_of_lt_of_le hCsh_pos (le_max_left _ _)
  refine ⟨C_rad, C₀, C₀ + D_sh + 4, c_sw, T_c_max, β_all, C_all, hCrad_pos, by omega,
    by omega, hcsw_pos, hTc_pos, hβall_1, hCall_pos, ?_⟩
  intro j M_j _ hMj Nf _ hNf z₀ S _ hS Vc T_c hTc_nn hTc_le β hcap hVc hβ_all hβ_lin U
  set k : ℕ := j + 1
  have hk_pos : 1 ≤ k := Nat.succ_pos j
  have hkR_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  by_cases hsw6 : (C₀ : ℝ) * (k : ℝ) ^ 6 ≤ c_sw * β
  · have hsw : ((C₀ * k : ℕ) : ℝ) ≤ c_sw * β := by
      have hk6 : (k : ℝ) ≤ (k : ℝ) ^ 6 := by
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hkR_pos (by decide : 1 ≤ 6)
      push_cast
      exact (mul_le_mul_of_nonneg_left hk6 (Nat.cast_nonneg C₀)).trans hsw6
    let ρ : ℕ := C₀ * k
    have hρ_pos : 1 ≤ ρ := Nat.mul_pos hC₀_pos hk_pos
    have hrad_lin : ρ + D_sh + 4 ≤ (C₀ + D_sh + 4) * k := by
      have h1 : (D_sh + 4) * 1 ≤ (D_sh + 4) * k := Nat.mul_le_mul_left _ hk_pos
      dsimp only [ρ]
      calc C₀ * k + D_sh + 4 = C₀ * k + (D_sh + 4) * 1 := by ring
        _ ≤ C₀ * k + (D_sh + 4) * k := Nat.add_le_add_left h1 _
        _ = (C₀ + D_sh + 4) * k := by ring
    have hrad1 : ρ + D_sh + 4 ≤ C_rad * k ^ 2 + 4 := by
      have h1 : C₀ + D_sh + 8 ≤ C_rad := le_max_left _ _
      have hk2 : k ≤ k ^ 2 := by nlinarith only [hk_pos]
      dsimp only [ρ]
      nlinarith only [h1, hk_pos, hk2]
    have hMj1 : 2 * (ρ + D_sh + 4) + 1 < M_j := by omega
    have hS1 : ∀ e : Link4D Nf,
        e ∉ treeLinkFinset (Nc := cube4 M_j) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh) → S e := by
      intro e hnt he
      have hd := (Finset.mem_filter.mp he).2
      exact hS e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hcap1 : 12 * (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
        localCarrierLogRadius L := by
      have hcast : ((ρ + D_sh + 4 : ℕ) : ℝ) ≤ (((C₀ + D_sh + 4) * k : ℕ) : ℝ) := by
        exact_mod_cast hrad_lin
      have hsq : (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 ≤
          (2 * (((C₀ + D_sh + 4) * k : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hrt : Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) ≤
          Real.sqrt (2 * (((C₀ + D_sh + 4) * k : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hprod := mul_le_mul
        (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 12))
        hrt (Real.sqrt_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg T_c)).trans (hcap hsw6)
    have hVc1 : ∀ P_c : Plaquette4D (cube4 M_j),
        P_c.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh + 4) →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := by
      intro P_c hPc
      have hd := (Finset.mem_filter.mp hPc).2
      exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have h1 := hcase1 hNf z₀ hρ_pos hMj1 S hS1 Vc hTc_nn
      (hTc_le.trans (min_le_left _ _)) hcap1 hVc1
      ((le_max_left _ _).trans hβ_all) hsw U
    have hpow : θ_sh ^ ρ ≤ (1 / 32 : ℝ) ^ k := by
      dsimp only [ρ]
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hθ_pos.le C₀) hθ_C₀ k
    exact h1.trans (mul_le_mul (le_max_left _ _) hpow (pow_nonneg hθ_pos.le ρ) hCall_pos.le)
  · have hsw' : c_sw * β < (C₀ : ℝ) * (k : ℝ) ^ 6 := lt_of_not_ge hsw6
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβall_1.trans hβ_all)
    have hβ_up : β < ((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6 := by
      have hsw_c : β * c_sw < (C₀ : ℝ) * (k : ℝ) ^ 6 := by linarith only [hsw']
      have h : β < ((C₀ : ℝ) * (k : ℝ) ^ 6) / c_sw := (lt_div_iff₀ hcsw_pos).mpr hsw_c
      have heq_div : ((C₀ : ℝ) * (k : ℝ) ^ 6) / c_sw = ((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6 := by
        ring
      linarith only [h, heq_div]
    let n : ℕ := C_n * k
    let K : ℕ := 5 * k
    let idx : ℕ → ℕ := fun i ↦ (i + 1) * (D₀ + 2)
    have h0_idx : D₀ + 2 ≤ idx 0 := by dsimp only [idx]; omega
    have hstep_idx : ∀ i : ℕ, idx i + (D₀ + 2) ≤ idx (i + 1) := fun i ↦ by
      dsimp only [idx]
      exact (Nat.succ_mul (i + 1) (D₀ + 2)).symm.le
    let R_used : ℕ := (K + 1) * (D₀ + 2) * (n + 9) + n + D₀ + 8
    have hR_le_Crad : R_used ≤ C_rad * k ^ 2 := by
      have h2 : 7 * (D₀ + 9) * (2 * C_n + 9) ≤ C_rad := le_max_right _ _
      have hK1 : K + 1 ≤ 6 * k := by dsimp only [K]; omega
      have hn9 : n + 9 ≤ (2 * C_n + 9) * k := by dsimp only [n]; nlinarith only [hk_pos]
      have hprod1 : (K + 1) * (D₀ + 2) ≤ 6 * (D₀ + 9) * k := by
        calc (K + 1) * (D₀ + 2) ≤ (6 * k) * (D₀ + 9) := Nat.mul_le_mul hK1 (by omega)
          _ = 6 * (D₀ + 9) * k := by ring
      have hprod2 : (K + 1) * (D₀ + 2) * (n + 9) ≤ 6 * (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by
        calc (K + 1) * (D₀ + 2) * (n + 9)
            ≤ (6 * (D₀ + 9) * k) * ((2 * C_n + 9) * k) := Nat.mul_le_mul hprod1 hn9
          _ = 6 * (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by ring
      have htail : n + D₀ + 8 ≤ (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by
        have hk2 : k ≤ k ^ 2 := by nlinarith only [hk_pos]
        have h1 : n + D₀ + 8 ≤ (C_n + D₀ + 8) * k ^ 2 := by
          calc n + D₀ + 8 = C_n * k + (D₀ + 8) * 1 := by dsimp only [n]; ring
            _ ≤ C_n * k ^ 2 + (D₀ + 8) * k ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left C_n hk2)
                  (Nat.mul_le_mul_left (D₀ + 8) (by nlinarith only [hk_pos]))
            _ = (C_n + D₀ + 8) * k ^ 2 := by ring
        have h2c : C_n + D₀ + 8 ≤ (D₀ + 9) * (2 * C_n + 9) := by nlinarith only [hCn_pos]
        exact h1.trans (Nat.mul_le_mul_right (k ^ 2) h2c)
      calc R_used
          ≤ 6 * (D₀ + 9) * (2 * C_n + 9) * k ^ 2 + (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by
            dsimp only [R_used]; omega
        _ = (7 * (D₀ + 9) * (2 * C_n + 9)) * k ^ 2 := by ring
        _ ≤ C_rad * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) h2
    have h2R_le : ((2 * R_used + 1 : ℕ) : ℝ) ≤
        ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) * ((2 * C_n + 9 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
      have hK1 : K + 1 ≤ 6 * k := by dsimp only [K]; omega
      have hn9 : n + 9 ≤ (2 * C_n + 9) * k := by dsimp only [n]; nlinarith only [hk_pos]
      have hprod1 : (K + 1) * (D₀ + 2) ≤ 6 * (D₀ + 9) * k := by
        calc (K + 1) * (D₀ + 2) ≤ (6 * k) * (D₀ + 9) := Nat.mul_le_mul hK1 (by omega)
          _ = 6 * (D₀ + 9) * k := by ring
      have hprod2 : (K + 1) * (D₀ + 2) * (n + 9) ≤ 6 * (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by
        calc (K + 1) * (D₀ + 2) * (n + 9)
            ≤ (6 * (D₀ + 9) * k) * ((2 * C_n + 9) * k) := Nat.mul_le_mul hprod1 hn9
          _ = 6 * (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by ring
      have htail : n + D₀ + 8 ≤ (D₀ + 9) * (2 * C_n + 9) * k ^ 2 := by
        have hk2 : k ≤ k ^ 2 := by nlinarith only [hk_pos]
        have h1 : n + D₀ + 8 ≤ (C_n + D₀ + 8) * k ^ 2 := by
          calc n + D₀ + 8 = C_n * k + (D₀ + 8) * 1 := by dsimp only [n]; ring
            _ ≤ C_n * k ^ 2 + (D₀ + 8) * k ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left C_n hk2)
                  (Nat.mul_le_mul_left (D₀ + 8) (by nlinarith only [hk_pos]))
            _ = (C_n + D₀ + 8) * k ^ 2 := by ring
        have h2c : C_n + D₀ + 8 ≤ (D₀ + 9) * (2 * C_n + 9) := by nlinarith only [hCn_pos]
        exact h1.trans (Nat.mul_le_mul_right (k ^ 2) h2c)
      have hnat : 2 * R_used + 1 ≤ (14 * (D₀ + 9) + 1) * (2 * C_n + 9) * k ^ 2 := by
        have hk2_pos : 1 ≤ (2 * C_n + 9) * k ^ 2 :=
          Nat.mul_pos (by omega) (by nlinarith only [hk_pos])
        dsimp only [R_used]
        nlinarith only [hprod2, htail, hk2_pos]
      exact_mod_cast hnat
    let g : ℝ := ((2 * R_used + 1 : ℕ) : ℝ) ^ 4
    let δ_max : ℝ := (1 / 256 : ℝ) ^ k
    have hδ_nn : 0 ≤ δ_max := by dsimp [δ_max]; positivity
    have hδ_le1 : δ_max ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsub_ball0 : regCollarBlocks (cube4 M_j) (D₀ + 4)
        (regCollarBlocks (cube4 M_j) 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))) ⊆
        concentricBlockBall4D z₀ R_used := by
      intro w hw
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
      have hzx := (Finset.mem_filter.mp hx).2.2
      rw [siteInfDist_symm w y] at hwy
      rw [siteInfDist_symm y x] at hyx
      have h1 := siteInfDist_triangle z₀ x y
      have h2 := siteInfDist_triangle z₀ y w
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      dsimp only [R_used]; omega
    have hsub_ball_i : ∀ i < K,
        regCollarBlocks (cube4 M_j) (D₀ + 4)
          (regCollarBlocks (cube4 M_j) 3 (strideShellGroup4D z₀ n (idx i))) ⊆
          concentricBlockBall4D z₀ R_used := by
      intro i hi w hw
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
      have hzx := (Finset.mem_filter.mp hx).2.2
      rw [siteInfDist_symm w y] at hwy
      rw [siteInfDist_symm y x] at hyx
      have h1 := siteInfDist_triangle z₀ x y
      have h2 := siteInfDist_triangle z₀ y w
      have hidx_le : idx i * (n + 9) ≤ (K + 1) * (D₀ + 2) * (n + 9) := by
        have hi1 : i + 1 ≤ K + 1 := by omega
        dsimp [idx]
        exact Nat.mul_le_mul_right (n + 9) (Nat.mul_le_mul_right (D₀ + 2) hi1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      dsimp only [R_used]; omega
    have hg₀ : ((regCollarBlocks (cube4 M_j) 3
        (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g := by
      have hs : regCollarBlocks (cube4 M_j) 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆
          concentricBlockBall4D z₀ R_used := fun w hw ↦ by
        obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
        have hzy := (Finset.mem_filter.mp hy).2.2
        rw [siteInfDist_symm w y] at hwy
        have h1 := siteInfDist_triangle z₀ y w
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        dsimp only [R_used]; omega
      have hc := (Finset.card_le_card hs).trans (card_concentricBlockBall4D_le_crps z₀ R_used)
      dsimp [g]; exact_mod_cast hc
    have hg : ∀ i < K,
        ((regCollarBlocks (cube4 M_j) 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g := by
      intro i hi
      have hs : regCollarBlocks (cube4 M_j) 3 (strideShellGroup4D z₀ n (idx i)) ⊆
          concentricBlockBall4D z₀ R_used := fun w hw ↦ by
        obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
        have hzy := (Finset.mem_filter.mp hy).2.2
        rw [siteInfDist_symm w y] at hwy
        have h1 := siteInfDist_triangle z₀ y w
        have hidx_le : idx i * (n + 9) ≤ (K + 1) * (D₀ + 2) * (n + 9) := by
          have hi1 : i + 1 ≤ K + 1 := by omega
          dsimp [idx]
          exact Nat.mul_le_mul_right (n + 9) (Nat.mul_le_mul_right (D₀ + 2) hi1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        dsimp only [R_used]; omega
      have hc := (Finset.card_le_card hs).trans (card_concentricBlockBall4D_le_crps z₀ R_used)
      dsimp [g]; exact_mod_cast hc
    have hS_from_R : ∀ e : Link4D Nf,
        e ∉ treeLinkFinset (Nc := cube4 M_j) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ R_used → S e := by
      intro e hnt he
      have hd := (Finset.mem_filter.mp he).2
      exact hS e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans hR_le_Crad⟩)
    have hS_nest : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ n idx (K + 1) e → S e := by
      intro e ⟨hnt, hmem⟩
      have hK_ge1 : 1 ≤ K := by dsimp [K]; omega
      obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [hK'] at hmem
      change fineBlock4D hNf e.1 ∈
        Finset.univ.filter (fun z ↦ siteInfDist z₀ z ≤ idx K' * (n + 9) + n + 3) at hmem
      have hd := (Finset.mem_filter.mp hmem).2
      have hidx : idx K' * (n + 9) ≤ (K + 1) * (D₀ + 2) * (n + 9) := by
        have h1 : K' + 1 ≤ K + 1 := by omega
        dsimp [idx]
        exact Nat.mul_le_mul_right (n + 9) (Nat.mul_le_mul_right (D₀ + 2) h1)
      refine hS_from_R e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      dsimp only [R_used]; omega
    have hS₀ : ∀ e : Link4D Nf,
        e ∉ treeLinkFinset (Nc := cube4 M_j) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈
          regCollarBlocks (cube4 M_j) D₀ (regCollarBlocks (cube4 M_j) 3
            (concentricBlockAnnulus4D z₀ 0 (n + 1))) → S e := by
      intro e hnt he
      exact hS_from_R e hnt
        (hsub_ball0 (regCollarBlocks_mono_crps _ (Nat.le_add_right D₀ 4) he))
    have hS_i : ∀ i < K, ∀ e : Link4D Nf,
        e ∉ treeLinkFinset (Nc := cube4 M_j) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈
          regCollarBlocks (cube4 M_j) D₀ (regCollarBlocks (cube4 M_j) 3
            (strideShellGroup4D z₀ n (idx i))) → S e := by
      intro i hi e hnt he
      exact hS_from_R e hnt
        (hsub_ball_i i hi (regCollarBlocks_mono_crps _ (Nat.le_add_right D₀ 4) he))
    have hVc₀ : ∀ P_c : Plaquette4D (cube4 M_j),
        P_c.1 ∈ regCollarBlocks (cube4 M_j) (D₀ + 4) (regCollarBlocks (cube4 M_j) 3
          (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := by
      intro P_c hPc
      have hd := (Finset.mem_filter.mp (hsub_ball0 hPc)).2
      exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hd.trans hR_le_Crad).trans (Nat.le_add_right _ 4)⟩)
    have hVc_i : ∀ i < K, ∀ P_c : Plaquette4D (cube4 M_j),
        P_c.1 ∈ regCollarBlocks (cube4 M_j) (D₀ + 4) (regCollarBlocks (cube4 M_j) 3
          (strideShellGroup4D z₀ n (idx i))) →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := by
      intro i hi P_c hPc
      have hd := (Finset.mem_filter.mp (hsub_ball_i i hi hPc)).2
      exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hd.trans hR_le_Crad).trans (Nat.le_add_right _ 4)⟩)
    have hmaster_decay :
        Base_pre * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n ≤
          (1 / 256 : ℝ) ^ k := by
      have hk9 : (k : ℝ) ^ 14 ≤ (16384 : ℝ) ^ k := by
        calc (k : ℝ) ^ 14 ≤ ((2 : ℝ) ^ k) ^ 14 :=
              pow_le_pow_left₀ (Nat.cast_nonneg k) (nat_le_two_pow_real k) 14
          _ = ((2 : ℝ) ^ 14) ^ k := by rw [← pow_mul, mul_comm k 14, pow_mul]
          _ = (16384 : ℝ) ^ k := by norm_num
      have hqn : q_eff ^ n = (q_eff ^ C_n) ^ k := by dsimp [n]; rw [pow_mul]
      have h1_step : ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * q_eff ^ C_n ≤ M_p ^ 4 * target_s :=
        (hpoly_all C_n).trans (mul_le_mul_of_nonneg_left hs_Cn (by positivity))
      have hb_pow : Base_pre ≤ (Base_pre + 1) ^ k := by
        calc Base_pre ≤ (Base_pre + 1) ^ 1 := by linarith only [hBase_pos]
          _ ≤ (Base_pre + 1) ^ k := pow_le_pow_right₀ (by linarith only [hBase_pos]) hk_pos
      have hprod_k : (((2 * C_n + 9 : ℕ) : ℝ) ^ 4) ^ 1 ≤
          (((2 * C_n + 9 : ℕ) : ℝ) ^ 4) ^ k := by
        have h1_le : (1 : ℝ) ≤ ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * C_n + 9))
        exact pow_le_pow_right₀ h1_le hk_pos
      rw [pow_one] at hprod_k
      calc Base_pre * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n
          ≤ ((Base_pre + 1) ^ k * (((2 * C_n + 9 : ℕ) : ℝ) ^ 4) ^ k) *
              (16384 : ℝ) ^ k * (q_eff ^ C_n) ^ k := by
            rw [hqn]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hb_pow hprod_k (by positivity) (by positivity))
                hk9 (by positivity) (by positivity))
              (by positivity)
        _ = ((Base_pre + 1) * (((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * q_eff ^ C_n) * 16384) ^ k := by
            simp only [mul_pow]; ring
        _ ≤ ((Base_pre + 1) * (M_p ^ 4 * target_s) * 16384) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_step (by positivity)) (by norm_num)
        _ = (1 / 256 : ℝ) ^ k := by
            congr 1
            rw [hts_def]
            have hne1 : Base_pre + 1 ≠ 0 := by positivity
            have hne2 : M_p ^ 4 ≠ 0 := by positivity
            field_simp [hne1, hne2]
    -- Common bound on `chainSlopeConst` ratio and rate
    have hκ_ge : Cκ * β ≤ kappaStapledChart L a_ker β := by
      have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
      rw [hCκ_def]; unfold kappaStapledChart; linarith only [hkr_pos]
    have hκ_pos : 0 < kappaStapledChart L a_ker β :=
      lt_of_lt_of_le (mul_pos hCκ_pos hβ_pos) hκ_ge
    have hℓ_eq : annulusCleanCrossConst L (a_ker * β) β = Cℓ * β := by
      rw [hCℓ_def]; unfold annulusCleanCrossConst; ring
    have hrat_le : annulusCleanCrossConst L (a_ker * β) β / kappaStapledChart L a_ker β ≤
        Cℓ / Cκ := by
      rw [hℓ_eq]
      have h1 : (Cℓ * β) / kappaStapledChart L a_ker β ≤ (Cℓ * β) / (Cκ * β) :=
        div_le_div_of_nonneg_left (mul_nonneg hCℓ_pos.le hβ_pos.le) (mul_pos hCκ_pos hβ_pos) hκ_ge
      refine h1.trans_eq ?_
      field_simp [hβ_pos.ne', hCκ_pos.ne']
    have hrate_n :
        Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
          ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
            (kappaStapledChart L a_ker β) ^ 2)) ^ n) ≤ q_eff ^ n := by
      have h1 := pow_le_pow_left₀
        (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (hq_le hβ_pos.le) n
      calc Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
              ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
                (kappaStapledChart L a_ker β) ^ 2)) ^ n)
          ≤ Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := Real.sqrt_le_sqrt h1
        _ = (Real.sqrt (annulusCleanContractionRatio L a_ker)) ^ n := sqrt_pow_crps hq_nn n
        _ ≤ q_eff ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
    have h2R_pow4 : ((2 * R_used + 1 : ℕ) : ℝ) ^ 4 ≤
        ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 8 := by
      calc ((2 * R_used + 1 : ℕ) : ℝ) ^ 4
          ≤ (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) * ((2 * C_n + 9 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h2R_le 4
        _ = ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 8 := by
            ring
    have hδ_le_all : ∀ i < K,
        let r_in := idx i * (n + 9)
        let D_i := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_m := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam_i := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_i 0 : ℝ)
        2 * (chainSlopeConst κ_m ℓ_c lam_i n * (Real.sqrt (D_i (n + 1) : ℝ) * (2 * r_sf))) ≤
          δ_max := by
      intro i hi r_in D_i κ_m ℓ_c lam_i
      have hr_in_le : r_in + (n + 1) ≤ R_used := by
        have hi1 : i + 1 ≤ K + 1 := by omega
        have hidx : idx i * (n + 9) ≤ (K + 1) * (D₀ + 2) * (n + 9) := by
          dsimp [idx]
          exact Nat.mul_le_mul_right (n + 9) (Nat.mul_le_mul_right (D₀ + 2) hi1)
        dsimp [r_in, R_used]; omega
      have hD0 := annulusShellDim4D_le_ball_crps L hNf z₀ r_in n 0 R_used hr_in_le
      have hDn := annulusShellDim4D_le_ball_crps L hNf z₀ r_in n (n + 1) R_used hr_in_le
      have hsqrt_prod : Real.sqrt (D_i 0 : ℝ) * Real.sqrt (D_i (n + 1) : ℝ) ≤
          ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R_used + 1 : ℕ) : ℝ) ^ 4 := by
        have hm1 := mul_le_mul (Real.sqrt_le_sqrt hD0) (Real.sqrt_le_sqrt hDn)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact hm1.trans_eq (Real.mul_self_sqrt (by positivity))
      have hlam_eq : lam_i = Clam * β * Real.sqrt (D_i 0 : ℝ) := by
        dsimp [lam_i]; rw [hClam_def]; ring
      have hrew : 2 * (chainSlopeConst κ_m ℓ_c lam_i n *
            (Real.sqrt (D_i (n + 1) : ℝ) * (2 * r_sf))) =
          4 * (ℓ_c / κ_m) * Clam * r_sf * β *
            (Real.sqrt (D_i 0 : ℝ) * Real.sqrt (D_i (n + 1) : ℝ)) *
            Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ_m ^ 2)) ^ n) := by
        dsimp [κ_m, ℓ_c]
        rw [hlam_eq]; unfold chainSlopeConst; ring
      rw [hrew]
      have h1 : 4 * (ℓ_c / κ_m) * Clam * r_sf * β ≤
          4 * (Cℓ * Clam / Cκ) * r_sf * (((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6) := by
        have ha : ℓ_c / κ_m ≤ Cℓ / Cκ := hrat_le
        have hb : β ≤ ((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6 := hβ_up.le
        have hrew2 : 4 * (Cℓ / Cκ) * Clam * r_sf = 4 * (Cℓ * Clam / Cκ) * r_sf := by ring
        have hma_rhs_nn : 0 ≤ 4 * (Cℓ * Clam / Cκ) * r_sf := by positivity
        have hm_a := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 4)) hClam_pos.le)
          hrsf_pos.le
        rw [hrew2] at hm_a
        exact mul_le_mul hm_a hb hβ_pos.le hma_rhs_nn
      have h2 : (Real.sqrt (D_i 0 : ℝ) * Real.sqrt (D_i (n + 1) : ℝ)) ≤
          ((49 * blockFibreLieDim L : ℕ) : ℝ) *
            (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
              ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 8) :=
        hsqrt_prod.trans (mul_le_mul_of_nonneg_left h2R_pow4 (Nat.cast_nonneg _))
      have h12_rhs_nn : 0 ≤ 4 * (Cℓ * Clam / Cκ) * r_sf * (((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6) := by
        positivity
      have h12 := mul_le_mul h1 h2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h12_rhs_nn
      have h12_prod_nn : 0 ≤ (4 * (Cℓ * Clam / Cκ) * r_sf * (((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6)) *
          (((49 * blockFibreLieDim L : ℕ) : ℝ) *
            (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
              ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 8)) := by positivity
      have h123 := mul_le_mul h12 hrate_n (Real.sqrt_nonneg _) h12_prod_nn
      refine h123.trans (le_trans ?_ hmaster_decay)
      have hnonneg_extra : 0 ≤ 12 * (Cℓ * Clam / Cκ ^ 2) *
          Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
          ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
          ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n := by positivity
      have heq_base :
          4 * (Cℓ * Clam / Cκ) * r_sf * (((C₀ : ℝ) / c_sw) * (k : ℝ) ^ 6) *
            (((49 * blockFibreLieDim L : ℕ) : ℝ) *
              (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 8)) *
            q_eff ^ n +
          12 * (Cℓ * Clam / Cκ ^ 2) * Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
            ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
            ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n =
          Base_pre * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n := by
        rw [hBase_def]; ring
      linarith only [hnonneg_extra, heq_base]
    -- Verify `_hθ_half`
    have hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2 := by
      have hexp_d : 1 + 2 * Real.exp δ_max ≤ 1 + 2 * Real.exp 1 := by
        have he_le := Real.exp_le_exp.mpr hδ_le1
        linarith only [he_le]
      have hg_le : g ≤ G_pre * (k : ℝ) ^ 8 := by
        have h3R : 2 * R_used + 1 ≤ 3 * C_rad * k ^ 2 := by
          have hk2_pos : 1 ≤ C_rad * k ^ 2 := Nat.mul_pos hCrad_pos (by nlinarith only [hk_pos])
          linarith only [hR_le_Crad, hk2_pos]
        have hc : ((2 * R_used + 1 : ℕ) : ℝ) ≤ ((3 * C_rad : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
          have hcast : ((2 * R_used + 1 : ℕ) : ℝ) ≤ ((3 * C_rad * k ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast h3R
          push_cast at hcast ⊢; exact hcast
        dsimp [g]; rw [hGpre_def]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 4).trans_eq (by ring)
      let s_k : ℝ := (c_ec * c_lin / 16) * (k : ℝ)
      have hsk_nn : 0 ≤ s_k := by dsimp [s_k]; positivity
      have hk8_exp : (k : ℝ) ^ 8 ≤
          (16 / (c_ec * c_lin)) ^ 8 * Real.exp ((c_ec / 2) * β) := by
        have hs_exp : s_k ≤ Real.exp s_k := by
          have h1 := Real.add_one_le_exp s_k; linarith only [h1]
        have hs8 : s_k ^ 8 ≤ Real.exp (8 * s_k) := by
          calc s_k ^ 8 ≤ (Real.exp s_k) ^ 8 := pow_le_pow_left₀ hsk_nn hs_exp 8
            _ = Real.exp ((8 : ℕ) * s_k) := (Real.exp_nat_mul s_k 8).symm
            _ = Real.exp (8 * s_k) := by push_cast; rfl
        have h8s_le : 8 * s_k ≤ (c_ec / 2) * β := by
          dsimp [s_k]
          have hm := mul_le_mul_of_nonneg_left hβ_lin (by positivity : 0 ≤ c_ec / 2)
          have hrew_s : 8 * ((c_ec * c_lin / 16) * (k : ℝ)) = (c_ec / 2) * (c_lin * (k : ℝ)) := by
            ring
          linarith only [hm, hrew_s]
        have hk_eq : (k : ℝ) = (16 / (c_ec * c_lin)) * s_k := by
          dsimp [s_k]; field_simp [hcec_pos.ne', hclin_pos.ne']
        calc (k : ℝ) ^ 8 = (16 / (c_ec * c_lin)) ^ 8 * s_k ^ 8 := by rw [hk_eq, mul_pow]
          _ ≤ (16 / (c_ec * c_lin)) ^ 8 * Real.exp (8 * s_k) :=
              mul_le_mul_of_nonneg_left hs8 (by positivity)
          _ ≤ (16 / (c_ec * c_lin)) ^ 8 * Real.exp ((c_ec / 2) * β) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h8s_le) (by positivity)
      have hβ_th : β_theta ≤ β :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hβ_all
      have hKth_exp : K_theta * Real.exp (-((c_ec / 2) * β)) ≤ 1 := by
        have hlog_le : Real.log (max 1 K_theta) ≤ (c_ec / 2) * β := by
          rw [hβth_def] at hβ_th
          have hm := mul_le_mul_of_nonneg_left hβ_th (by positivity : 0 ≤ c_ec / 2)
          have hrw : (c_ec / 2) * ((2 / c_ec) * Real.log (max 1 K_theta) + 1) =
              Real.log (max 1 K_theta) + c_ec / 2 := by
            field_simp [hcec_pos.ne']
          rw [hrw] at hm
          linarith only [hm, hcec_pos]
        have hK_le : K_theta ≤ Real.exp ((c_ec / 2) * β) := by
          calc K_theta ≤ max 1 K_theta := le_max_right 1 K_theta
            _ = Real.exp (Real.log (max 1 K_theta)) :=
                (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 K_theta))).symm
            _ ≤ Real.exp ((c_ec / 2) * β) := Real.exp_le_exp.mpr hlog_le
        calc K_theta * Real.exp (-((c_ec / 2) * β))
            ≤ Real.exp ((c_ec / 2) * β) * Real.exp (-((c_ec / 2) * β)) :=
              mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp_split : Real.exp ((c_ec / 2) * β) * Real.exp (-(c_gain * β / 4)) =
          Real.exp (-((c_ec / 2) * β)) := by
        rw [← Real.exp_add]; congr 1; rw [hcec_def]; ring
      calc (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4)))
          ≤ (1 + 2 * Real.exp 1) * ((G_pre * (k : ℝ) ^ 8) * Real.exp (-(c_gain * β / 4))) :=
            mul_le_mul hexp_d
              (mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le)
              (by dsimp [g]; positivity) (by positivity)
        _ ≤ (1 + 2 * Real.exp 1) *
              ((G_pre * ((16 / (c_ec * c_lin)) ^ 8 * Real.exp ((c_ec / 2) * β))) *
                Real.exp (-(c_gain * β / 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk8_exp hGpre_pos.le)
                (Real.exp_pos _).le)
              (by positivity)
        _ = (1 / 2 : ℝ) * (K_theta * Real.exp (-((c_ec / 2) * β))) := by
            rw [hKth_def]
            linear_combination
              (1 + 2 * Real.exp 1) * G_pre * (16 / (c_ec * c_lin)) ^ 8 * hexp_split
        _ ≤ 1 / 2 := by linarith only [hKth_exp]
    have h2_raw := hcase2 hNf z₀ n h0_idx hstep_idx K hg₀ hg S hS_nest hS₀ hS_i
      Vc hTc_nn (hTc_le.trans (min_le_right _ _)) hVc₀ hVc_i
      (((le_max_left _ _).trans (le_max_right _ _)).trans hβ_all)
      hδ_nn hδ_le_all hθ_half U
    dsimp only at h2_raw
    -- Bound each of the three pieces of `h2_raw` by `(1 / 32)^k`
    set D_0 := annulusShellDim4D L hNf z₀ 0 (n + 1)
    set κ := kappaStapledChart L a_ker β
    set ℓ_c := annulusCleanCrossConst L (a_ker * β) β
    set lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
      480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
    have h2ε₁_le : 2 * ((6 / Real.sqrt (L.repDim : ℝ)) * chainSlopeConst κ ℓ_c lam₀ n / κ) ≤
        (1 / 32 : ℝ) ^ k := by
      have h6_le : 6 / Real.sqrt (L.repDim : ℝ) ≤ 6 := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (L.repDim : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_ge1
        exact div_le_self (by norm_num) hsq1
      have hcs_raw := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
        (D₀ := (D_0 0 : ℝ)) n
      have hcs : chainSlopeConst κ ℓ_c lam₀ n / κ ≤
          (Cℓ * Clam / Cκ ^ 2) * Real.sqrt (D_0 0 : ℝ) *
            Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := by
        rw [hCℓ_def, hClam_def, hCκ_def]
        exact hcs_raw
      have hD0_b := annulusShellDim4D_le_ball_crps L hNf z₀ 0 n 0 R_used
        (by dsimp [R_used]; omega)
      have hsq_D0 : Real.sqrt (D_0 0 : ℝ) ≤
          Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
            ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
            ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 := by
        have hs1 := Real.sqrt_le_sqrt hD0_b
        rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hs1
        have hsq_2R : Real.sqrt (((2 * R_used + 1 : ℕ) : ℝ) ^ 4) =
            ((2 * R_used + 1 : ℕ) : ℝ) ^ 2 := by
          have h4 : (((2 * R_used + 1 : ℕ) : ℝ) ^ 4) =
              (((2 * R_used + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
          rw [h4, Real.sqrt_sq (sq_nonneg _)]
        rw [hsq_2R] at hs1
        have h2R_sq : ((2 * R_used + 1 : ℕ) : ℝ) ^ 2 ≤
            ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
              ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 := by
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h2R_le 2
          have h14_ge1 : (1 : ℝ) ≤ ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 2 :=
            one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 14 * (D₀ + 9) + 1))
          have hCn_ge1 : (1 : ℝ) ≤ ((2 * C_n + 9 : ℕ) : ℝ) ^ 2 :=
            one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * C_n + 9))
          have hk4_9 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 14 :=
            pow_le_pow_right₀ hkR_pos (by decide : 4 ≤ 14)
          calc ((2 * R_used + 1 : ℕ) : ℝ) ^ 2
              ≤ (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 2 *
                  ((2 * C_n + 9 : ℕ) : ℝ) ^ 2) * (k : ℝ) ^ 4 := by
                have hsq_eq : (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) *
                    ((2 * C_n + 9 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ 2 =
                  (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 2 *
                    ((2 * C_n + 9 : ℕ) : ℝ) ^ 2) * (k : ℝ) ^ 4 := by ring
                linarith only [hsq, hsq_eq]
            _ ≤ (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                  ((2 * C_n + 9 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ 14 := by
                refine mul_le_mul ?_ hk4_9 (by positivity) (by positivity)
                have h14_4 : ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 2 ≤
                    ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 := by
                  have h4_eq : ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 =
                      ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 2 *
                        ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 2 := by ring
                  rw [h4_eq]
                  exact le_mul_of_one_le_right (sq_nonneg _) h14_ge1
                have hCn_4 : ((2 * C_n + 9 : ℕ) : ℝ) ^ 2 ≤
                    ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 := by
                  have h4_eq : ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 =
                      ((2 * C_n + 9 : ℕ) : ℝ) ^ 2 * ((2 * C_n + 9 : ℕ) : ℝ) ^ 2 := by ring
                  rw [h4_eq]
                  exact le_mul_of_one_le_right (sq_nonneg _) hCn_ge1
                exact mul_le_mul h14_4 hCn_4 (sq_nonneg _) (by positivity)
            _ = ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                  ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 := by ring
        calc Real.sqrt (D_0 0 : ℝ)
            ≤ Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                ((2 * R_used + 1 : ℕ) : ℝ) ^ 2 := hs1
          _ ≤ Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                (((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                  ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14) :=
              mul_le_mul_of_nonneg_left h2R_sq (Real.sqrt_nonneg _)
          _ = Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 := by ring
      have hqn_le : Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) ≤ q_eff ^ n := by
        rw [sqrt_pow_crps hq_nn n]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
      have hcs_nn : 0 ≤ chainSlopeConst κ ℓ_c lam₀ n / κ :=
        div_nonneg (chainSlopeConst_nonneg hκ_pos
          (by rw [hℓ_eq]; exact mul_nonneg hCℓ_pos.le hβ_pos.le)
          (by dsimp only [lam₀]; positivity) n) hκ_pos.le
      calc 2 * ((6 / Real.sqrt (L.repDim : ℝ)) * chainSlopeConst κ ℓ_c lam₀ n / κ)
          = 2 * (6 / Real.sqrt (L.repDim : ℝ)) * (chainSlopeConst κ ℓ_c lam₀ n / κ) := by ring
        _ ≤ 12 * ((Cℓ * Clam / Cκ ^ 2) * Real.sqrt (D_0 0 : ℝ) *
              Real.sqrt (annulusCleanContractionRatio L a_ker ^ n)) := by
            have hm6 : 2 * (6 / Real.sqrt (L.repDim : ℝ)) ≤ 12 := by linarith only [h6_le]
            exact mul_le_mul hm6 hcs hcs_nn (by norm_num)
        _ ≤ 12 * ((Cℓ * Clam / Cκ ^ 2) *
              (Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14) *
              q_eff ^ n) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hsq_D0 (by positivity))
              hqn_le (Real.sqrt_nonneg _) (by positivity)
        _ ≤ Base_pre * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n := by
            have hextra : 0 ≤ 4 * (Cℓ * Clam / Cκ) * ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                r_sf * ((C₀ : ℝ) / c_sw) * ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n := by
              have h49 : 0 ≤ ((49 * blockFibreLieDim L : ℕ) : ℝ) := Nat.cast_nonneg _
              positivity
            have heq_base2 :
                12 * ((Cℓ * Clam / Cκ ^ 2) *
                  (Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                    ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                    ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14) * q_eff ^ n) +
                4 * (Cℓ * Clam / Cκ) * ((49 * blockFibreLieDim L : ℕ) : ℝ) *
                  r_sf * ((C₀ : ℝ) / c_sw) * ((14 * (D₀ + 9) + 1 : ℕ) : ℝ) ^ 4 *
                  ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n =
                Base_pre * ((2 * C_n + 9 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 14 * q_eff ^ n := by
              rw [hBase_def]; ring
            linarith only [hextra, heq_base2]
        _ ≤ (1 / 256 : ℝ) ^ k := hmaster_decay
        _ ≤ (1 / 32 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hexp_sub : Real.exp δ_max - 1 ≤ Real.exp 1 * δ_max := by
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-δ_max))
        (Real.exp_pos δ_max).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      have h2 : Real.exp δ_max ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ_le1
      have h3 : δ_max * Real.exp δ_max ≤ δ_max * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h2 hδ_nn
      linarith only [h1, h3]
    have hmid_term : 4 * (4 * Real.exp δ_max * (Real.exp δ_max - 1)) ≤
        (16 * Real.exp 1 ^ 2) * (1 / 32 : ℝ) ^ k := by
      have he1 : Real.exp δ_max ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ_le1
      have hδ_32 : δ_max ≤ (1 / 32 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hnn_sub : 0 ≤ Real.exp δ_max - 1 := by
        have h1e := Real.one_le_exp hδ_nn
        linarith only [h1e]
      have hm1 := mul_le_mul he1 hexp_sub hnn_sub (Real.exp_pos 1).le
      calc 4 * (4 * Real.exp δ_max * (Real.exp δ_max - 1))
          = 16 * (Real.exp δ_max * (Real.exp δ_max - 1)) := by ring
        _ ≤ 16 * (Real.exp 1 * (Real.exp 1 * δ_max)) :=
            mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 16)
        _ = (16 * Real.exp 1 ^ 2) * δ_max := by ring
        _ ≤ (16 * Real.exp 1 ^ 2) * (1 / 32 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hδ_32
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (Real.exp 1)))
    have hrough_pow :
        4 * (((1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4)))) ^ (K + 1)) ≤
          4 * (1 / 32 : ℝ) ^ k := by
      have hp_nn : 0 ≤ (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) := by
        dsimp only [g]; positivity
      have hp1 := pow_le_pow_left₀ hp_nn hθ_half (K + 1)
      have hp2 : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 32 : ℝ) ^ k := by
        dsimp only [K]
        rw [pow_succ, pow_mul]
        have h5 : ((1 / 2 : ℝ) ^ 5) = 1 / 32 := by norm_num
        rw [h5]
        have hnn32 : (0 : ℝ) ≤ (1 / 32 : ℝ) ^ k := pow_nonneg (by norm_num) k
        calc (1 / 32 : ℝ) ^ k * (1 / 2) ≤ (1 / 32 : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left (by norm_num : (1 / 2 : ℝ) ≤ 1) hnn32
          _ = (1 / 32 : ℝ) ^ k := mul_one _
      exact mul_le_mul_of_nonneg_left (hp1.trans hp2) (by norm_num : (0 : ℝ) ≤ 4)
    have hCall_2 : 5 + 16 * Real.exp 1 ^ 2 ≤ C_all := le_max_right _ _
    have h32_nn : (0 : ℝ) ≤ (1 / 32 : ℝ) ^ k := by positivity
    have hmul_C := mul_le_mul_of_nonneg_right hCall_2 h32_nn
    have h4_dist : 2 * ((6 / Real.sqrt (L.repDim : ℝ)) * chainSlopeConst κ ℓ_c lam₀ n / κ) +
        4 * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
          ((1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4)))) ^ (K + 1)) =
        2 * ((6 / Real.sqrt (L.repDim : ℝ)) * chainSlopeConst κ ℓ_c lam₀ n / κ) +
        4 * (4 * Real.exp δ_max * (Real.exp δ_max - 1)) +
        4 * (((1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4)))) ^ (K + 1)) := by ring
    linarith only [h2_raw, h4_dist, h2ε₁_le, hmid_term, hrough_pow, hmul_C]

/-- **`CRPS3` (`allRung_twoCase_shield_fits_dyadicBaseRadius`).**
    Welds `allRung_twoCase_plaqCubeCell_shield_le_inv32_pow` with Root 953's
    `dyadicCushionBudget_fits_exponential_slice`: a single `m`- and `j`-independent coarsest base
    radius `R_base = 4 * C_rad` ensures `C_rad * (j + 1) ^ 2 ≤ 2 ^ j * R'` across **every**
    pyramid rung `j : ℕ` whenever `R_base ≤ R'`, so every dyadic slice containing
    `concentricBlockBall4D z₀ (2 ^ j * R')` satisfies the `(1 / 32) ^ (j + 1)` all-outside shield
    unconditionally. -/
theorem allRung_twoCase_shield_fits_dyadicBaseRadius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {c_lin : ℝ} (hclin_pos : 0 < c_lin) :
    ∃ (C_rad R_base C_split C_lin : ℕ) (c_sw T_c_max β_all C_all : ℝ),
      0 < C_rad ∧ R_base = 4 * C_rad ∧ 0 < C_split ∧ 0 < C_lin ∧ 0 < c_sw ∧ 0 < T_c_max ∧
      1 ≤ β_all ∧ 0 < C_all ∧
      (∀ {R' : ℕ}, R_base ≤ R' → ∀ j : ℕ, C_rad * (j + 1) ^ 2 ≤ 2 ^ j * R') ∧
      ∀ (j : ℕ) {R' M_j : ℕ} [NeZero M_j]
        (_hR' : R_base ≤ R')
        (_hMj : 2 * (2 ^ j * R' + 4) + 1 < M_j)
        {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_j μ)
        (z₀ : Site4D (cube4 M_j))
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := cube4 M_j) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (2 ^ j * R') → S e)
        (Vc : Link4D (cube4 M_j) → G) {T_c : ℝ}
        (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max) {β : ℝ}
        (_hcap : (C_split : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 6 ≤ c_sw * β →
          12 * (2 * ((C_lin * (j + 1) : ℕ) : ℝ) + 1) ^ 2 *
            Real.sqrt (2 * ((C_lin * (j + 1) : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (_hVc : ∀ P_c : Plaquette4D (cube4 M_j),
          P_c.1 ∈ concentricBlockBall4D z₀ (2 ^ j * R' + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hβ_all : β_all ≤ β) (_hβ_lin : c_lin * ((j + 1 : ℕ) : ℝ) ≤ β)
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_j) L.carrier.wilsonPlaq
              (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z₀)) Vc| ≤
          C_all * (1 / 32 : ℝ) ^ (j + 1) := by
  obtain ⟨C_rad, C_split, C_lin, c_sw, T_c_max, β_all, C_all, hCrad, hCsplit, hClin, hcsw,
    hTc, hβall, hCall, htwo⟩ :=
    allRung_twoCase_plaqCubeCell_shield_le_inv32_pow L ha_pos ha_max hclin_pos
  have hfit : ∀ {R' : ℕ}, 4 * C_rad ≤ R' → ∀ j : ℕ, C_rad * (j + 1) ^ 2 ≤ 2 ^ j * R' :=
    fun hR' j ↦ dyadicCushionBudget_fits_exponential_slice.2 hR' j
  refine ⟨C_rad, 4 * C_rad, C_split, C_lin, c_sw, T_c_max, β_all, C_all, hCrad, rfl, hCsplit,
    hClin, hcsw, hTc, hβall, hCall, hfit, ?_⟩
  intro j R' M_j _ hR' hMj Nf _ hNf z₀ S _ hS Vc T_c hTc_nn hTc_le β hcap hVc hβ_all hβ_lin U
  have hrad_le : C_rad * (j + 1) ^ 2 ≤ 2 ^ j * R' := hfit hR' j
  exact htwo j (by omega) hNf z₀ S
    (fun e hnt he ↦ hS e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he).2.trans hrad_le⟩))
    Vc hTc_nn hTc_le hcap
    (fun P_c hPc ↦ hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hPc).2.trans (Nat.add_le_add_right hrad_le 4)⟩))
    hβ_all hβ_lin U

private lemma scaleBox4D_cube4_eq_crps (M_c : ℕ) :
    ∀ s : ℕ, scaleBox4D s (cube4 M_c) = cube4 (2 ^ s * M_c)
  | 0 => by funext _; simp [scaleBox4D, cube4]
  | s + 1 => by
      funext μ
      change 2 * scaleBox4D s (cube4 M_c) μ = 2 ^ (s + 1) * M_c
      rw [scaleBox4D_cube4_eq_crps M_c s]
      change 2 * (2 ^ s * M_c) = 2 ^ (s + 1) * M_c
      rw [pow_succ']; ring

/-- **`CRPS3` (`pyrCondExpect_walshSite_twoCase_plaqCubeCell_shield`).**
    Two statements side by side at the finest slice of any `(r + 1)`-step pyramid over
    `cube4 M_c`, whenever the finest-level coupling satisfies `β₀ ≥ max β_all (c_lin * (r + 1))`
    and the plaquettes of the coarse field on the ball's collar have pair deficit at most `T_c`:
    the pyramid mean `pyrCondExpect` of
    `plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1))` is at most `1` in absolute
    value; and the one-rung mean `stepSetCondExpect` of the cell field at the block origin is
    within `C_all * (1 / 32) ^ (r + 1)` of `wideSliceRefPickup`, at every outside. The statement
    holds no relation between the pyramid mean and the reference pickup (the docstring of the
    staged text named one; corrected to the statement on 2026-12-10, at the second reading). -/
theorem pyrCondExpect_walshSite_twoCase_plaqCubeCell_shield
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {c_lin : ℝ} (hclin_pos : 0 < c_lin) :
    ∃ (C_rad C_split C_lin : ℕ) (c_sw T_c_max β_all C_all : ℝ),
      0 < C_rad ∧ 0 < C_split ∧ 0 < C_lin ∧ 0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_all ∧
      0 < C_all ∧
      ∀ {M_c : ℕ} [NeZero M_c] (r : ℕ)
        (_hMr : 2 * (C_rad * (r + 1) ^ 2 + 4) + 1 < 2 ^ r * M_c)
        (aSeq : ℕ → ℝ) {β₀ : ℝ}
        (_ha_top : aSeq r = a_ker * β₀)
        (_hβ_all : β_all ≤ β₀) (_hβ_lin : c_lin * ((r + 1 : ℕ) : ℝ) ≤ β₀)
        {R' : ℕ} (z : Site4D (cube4 M_c))
        (Vc : Link4D (cube4 (2 ^ r * M_c)) → G)
        {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hcap : (C_split : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 6 ≤ c_sw * β₀ →
          12 * (2 * ((C_lin * (r + 1) : ℕ) : ℝ) + 1) ^ 2 *
            Real.sqrt (2 * ((C_lin * (r + 1) : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (z_r : Site4D (cube4 (2 ^ r * M_c)))
        (_hVc : ∀ P_c : Plaquette4D (cube4 (2 ^ r * M_c)),
          P_c.1 ∈ concentricBlockBall4D z_r (C_rad * (r + 1) ^ 2 + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (S : Link4D (cube4 (2 * (2 ^ r * M_c))) → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D (cube4 (2 * (2 ^ r * M_c))),
          e ∉ treeLinkFinset (Nc := cube4 (2 ^ r * M_c))
              (Nf := cube4 (2 * (2 ^ r * M_c))) →
          fineBlock4D (fun _ ↦ rfl) e.1 ∈
            concentricBlockBall4D z_r (C_rad * (r + 1) ^ 2) → S e)
        (U : Link4D (cube4 (2 * (2 ^ r * M_c))) → G)
        (V_bot : Link4D (cube4 M_c) → G)
        (ω : TrajLink4D (cube4 M_c) (r + 1) → G),
        |pyrCondExpect G L.carrier.wilsonPlaq aSeq β₀ M_c (r + 1) R' z
            (plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1))) V_bot ω| ≤ 1 ∧
        |stepSetCondExpect G (Nf := cube4 (2 * (2 ^ r * M_c)))
              (Nc := cube4 (2 ^ r * M_c)) L.carrier.wilsonPlaq (a_ker * β₀) β₀ S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z_r)) Vc U -
            wideSliceRefPickup G (Nf := cube4 (2 * (2 ^ r * M_c)))
              (Nc := cube4 (2 ^ r * M_c)) (fun _ ↦ rfl) L.carrier.wilsonPlaq
              (a_ker * β₀) β₀ S
              (plaqCubeCellField L.carrier.wilsonPlaq (dblSite4D z_r)) Vc| ≤
          C_all * (1 / 32 : ℝ) ^ (r + 1) := by
  obtain ⟨C_rad, C_split, C_lin, c_sw, T_c_max, β_all, C_all, hCrad, hCsplit, hClin, hcsw,
    hTc, hβall, hCall, htwo⟩ :=
    allRung_twoCase_plaqCubeCell_shield_le_inv32_pow L ha_pos ha_max hclin_pos
  refine ⟨C_rad, C_split, C_lin, c_sw, T_c_max, β_all, C_all, hCrad, hCsplit, hClin, hcsw,
    hTc, hβall, hCall, ?_⟩
  intro M_c _ r hMr aSeq β₀ _ hβ_all hβ_lin R' z Vc T_c hTc_nn hTc_le hcap z_r hVc S _ hS
    U V_bot ω
  have hMr_pos : 0 < 2 ^ r * M_c := Nat.mul_pos (pow_pos two_pos r) (NeZero.pos M_c)
  have hMr_nz : NeZero (2 ^ r * M_c) := ⟨hMr_pos.ne'⟩
  have hMf_nz : ∀ μ : Fin 4, NeZero (cube4 (2 * (2 ^ r * M_c)) μ) := fun _ ↦
    ⟨Nat.mul_ne_zero two_ne_zero hMr_nz.out⟩
  have hpyr_bd : |pyrCondExpect G L.carrier.wilsonPlaq aSeq β₀ M_c (r + 1) R' z
      (plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1))) V_bot ω| ≤ 1 := by
    rw [pyrCondExpect_eq_trajCondExpect]
    have hpt : ∀ ω' : TrajLink4D (cube4 M_c) (r + 1) → G,
        |plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1))
          (trajTopConfig V_bot ω')| ≤ 1 := fun ω' ↦ by
      rw [← plaqCubeCellCarrier4D_walshSite_eq L M_c r (trajTopConfig V_bot ω')]
      exact (plaqCubeCellCarrier4D_laws L
        (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
        (fun _ : Fin 4 ↦ rfl)
        (fineBlock4D (Nf := scaleBox4D (r + 1) (cube4 M_c)) (Nc := scaleBox4D r (cube4 M_c))
          (fun _ : Fin 4 ↦ rfl) (walshSite M_c (r + 1)))).2.1 _
    have hZ := trajCondPartition_pos G L.carrier.continuous_wilsonPlaq aSeq β₀
      (cube4 M_c) (r + 1) (pyrLinkPred M_c (r + 1) R' z) V_bot ω
    unfold trajCondExpect
    rw [abs_div, abs_of_pos hZ, div_le_one hZ]
    have : IsProbabilityMeasure
        (trajSetHaar G (cube4 M_c) (r + 1) (pyrLinkPred M_c (r + 1) R' z)) := by
      unfold trajSetHaar
      infer_instance
    have hB_c : Continuous (fun u_in : Subtype (pyrLinkPred M_c (r + 1) R' z) → G ↦
        iterTrajBoltzmann G L.carrier.wilsonPlaq aSeq β₀ (cube4 M_c) (r + 1) V_bot
          (patchTraj (pyrLinkPred M_c (r + 1) R' z) u_in ω)) :=
      (continuous_iterTrajBoltzmann G L.carrier.continuous_wilsonPlaq aSeq β₀
        (cube4 M_c) (r + 1) V_bot).comp
        ((continuous_patchTraj_pair G (pyrLinkPred M_c (r + 1) R' z)).comp
          (continuous_const.prodMk continuous_id))
    have hF_c : Continuous (fun u_in : Subtype (pyrLinkPred M_c (r + 1) R' z) → G ↦
        plaqCubeCellField L.carrier.wilsonPlaq (walshSite M_c (r + 1))
          (trajTopConfig V_bot (patchTraj (pyrLinkPred M_c (r + 1) R' z) u_in ω))) :=
      (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq
        (walshSite M_c (r + 1))).comp
        ((continuous_trajTopConfig G V_bot).comp
          ((continuous_patchTraj_pair G (pyrLinkPred M_c (r + 1) R' z)).comp
            (continuous_const.prodMk continuous_id)))
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono
      ((hB_c.mul hF_c).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hB_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u_in ↦ by
        have hBp := (iterTrajBoltzmann_pos G L.carrier.continuous_wilsonPlaq aSeq β₀
          (cube4 M_c) (r + 1) V_bot
          (patchTraj (pyrLinkPred M_c (r + 1) R' z) u_in ω)).le
        rw [abs_mul, abs_of_nonneg hBp]
        exact mul_le_of_le_one_right hBp (hpt _))
  refine ⟨hpyr_bd, ?_⟩
  exact @htwo r (2 ^ r * M_c) hMr_nz hMr (cube4 (2 * (2 ^ r * M_c))) hMf_nz
    (fun _ ↦ rfl) z_r S inferInstance hS Vc T_c hTc_nn hTc_le β₀ hcap hVc hβ_all hβ_lin U

/-- **`CRPS3` (`linearChartCap_of_pow_five_mul_le`).** THE CAP OF THE FIRST CASE IS MET BY A
    COLLAR BOUND OF THE ORDER `(j + 1) ^ (-5)`: for `1 ≤ C_lin` and `0 ≤ r`, every `T_c ≥ 0`
    with `23328 (C_lin (j + 1))⁵ T_c ≤ r²` has
    `12 (2 C_lin (j + 1) + 1)² √(2 C_lin (j + 1)) √T_c ≤ r`. With `r = localCarrierLogRadius L`
    it is the hypothesis `_hcap` of the three statements above. -/
theorem linearChartCap_of_pow_five_mul_le {C_lin j : ℕ} (hC : 1 ≤ C_lin) {r T_c : ℝ}
    (hr : 0 ≤ r) (hT0 : 0 ≤ T_c)
    (hT : 23328 * ((C_lin * (j + 1) : ℕ) : ℝ) ^ 5 * T_c ≤ r ^ 2) :
    12 * (2 * ((C_lin * (j + 1) : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((C_lin * (j + 1) : ℕ) : ℝ)) * Real.sqrt T_c ≤ r := by
  have hx1 : (1 : ℝ) ≤ ((C_lin * (j + 1) : ℕ) : ℝ) := by
    have h : 1 ≤ C_lin * (j + 1) := Nat.mul_pos hC (Nat.succ_pos j)
    exact_mod_cast h
  generalize ((C_lin * (j + 1) : ℕ) : ℝ) = x at hx1 hT ⊢
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsq : (2 * x + 1) ^ 2 ≤ 9 * x ^ 2 := by nlinarith only [hx1]
  have hmerge : Real.sqrt (2 * x) * Real.sqrt T_c = Real.sqrt (2 * x * T_c) :=
    (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * x) T_c).symm
  have hs0 : 0 ≤ Real.sqrt (2 * x * T_c) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 * x * T_c) ^ 2 = 2 * x * T_c := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ 108 * x ^ 2 * Real.sqrt (2 * x * T_c) := by positivity
  have hAsq : (108 * x ^ 2 * Real.sqrt (2 * x * T_c)) ^ 2 ≤ r ^ 2 := by
    have h : (108 * x ^ 2 * Real.sqrt (2 * x * T_c)) ^ 2 = 23328 * x ^ 5 * T_c := by
      rw [mul_pow, hs2]
      ring
    linarith only [h, hT]
  have hA : 108 * x ^ 2 * Real.sqrt (2 * x * T_c) ≤ r := by
    calc 108 * x ^ 2 * Real.sqrt (2 * x * T_c)
        = Real.sqrt ((108 * x ^ 2 * Real.sqrt (2 * x * T_c)) ^ 2) := (Real.sqrt_sq hA0).symm
      _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hAsq
      _ = r := Real.sqrt_sq hr
  calc 12 * (2 * x + 1) ^ 2 * Real.sqrt (2 * x) * Real.sqrt T_c
      = 12 * (2 * x + 1) ^ 2 * Real.sqrt (2 * x * T_c) := by rw [mul_assoc, hmerge]
    _ ≤ 12 * (9 * x ^ 2) * Real.sqrt (2 * x * T_c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hs0
    _ = 108 * x ^ 2 * Real.sqrt (2 * x * T_c) := by ring
    _ ≤ r := hA

end

end Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
