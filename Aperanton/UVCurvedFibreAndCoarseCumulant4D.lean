/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Curved-Fibre Trajectory Markov Factorization & Intrinsic Coarse-Octave `hUrsell4_lb` Weld

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, §11.1
(staked strictly prior to placing this file in `LEAN/`, commit `bc91147fe7`).

## What this file holds

* **Home exports (`UD1`–`UD2`):** exports `faithfulRescaledCubeField`, `faithfulRescaledCubeFam`,
  `killingCouplingRatio`, `uvOctaveScale`, `uvCoarseSide`, `faithfulOneLoopSlope`,
  `faithfulTransmutedLambdaYM`, `faithfulTwoLoopBetaSchedule`, `ballCondPartition`,
  `ballCondExpect`, `annulusCondCentred`, `uvAnnulusRadius`, `o4HaarIsoSchwinger`, `cAFCube`,
  `twoPointRadialAF`, `deepUVAfAlignedBump4D`, and `uvPlanarSquareQuadruple4D` from their single
  home modules with zero duplicate definitions.
* **`UCFC1` (`siteInfDist`, `coarseProjSite`, `TrajLink4D`, `trajHaar4D`, `trajLevelConfig`,
  `trajTopConfig`, `iterTrajBoltzmann`, `iterTrajPartition`, `iterTrajExpect`, `pyrLinkPred`,
  `pyrCondPartition`, `pyrCondExpect`, `iterStapledWeight_eq_traj_integral`,
  `iterTrajPartition_eq_iterStapledBoltzmann4D`, `iterTrajExpect_top_eq_iterCondExpect`,
  `stapledLinkKer_congr_coarse_pair`, `pyrCondExpect_congr_collar`,
  `iterCondExpect_disjoint_pyramids_prod_eq`):**
  Constructs the flat `r`-step multiscale trajectory Gibbs measure over `TrajLink4D Nc r`, proves
  exact Fubini equivalence with `iterStapledBoltzmann4D` and `iterCondExpect` across all `r : ℕ`,
  proves `≤ 1`-cell coarse locality of `stapledLinkKer` and `wilsonBoltzmann4D` so `pyrCondExpect`
  depends only on boundary-collar trajectory links (`torusInfDist M z ≤ R + 2`), and establishes
  exact `k`-pyramid conditional Markov factorization whenever `R i + R j + 3 ≤ torusInfDist M
  (z i) (z j)` (`i ≠ j`).
* **`UCFC2` (`pyrCondExpect_discharges_htail_hfib2_hfib4`, `coarseProjSite_idxSite_cellIdx_eq`,
  `uvPlanarSquare_coarseProjSite_sep`):**
  Proves that a single-pyramid approximation `|pyrCondExpect ... V ω - ψ i V| ≤ ε_pyr` with
  `|ψ i V| ≤ B_loc` simultaneously and unconditionally discharges `htail ≤ ε_pyr`,
  `hfib2 ≤ 4 * ε_pyr ^ 2`, and `hfib4 ≤ 8 * (B_loc + ε_pyr) ^ 3 * ε_pyr` with zero `2^{4m}` bare
  UV divergence, and proves the exact dyadic quotient identity `coarseProjSite r (idxSite
  (scaleBox4D r Nc) (cellIdx a k x i)) = idxSite Nc (cellIdx (2^r * a) k x i)` across all integer
  signs together with unconditional `2 * R + 3 ≤ torusInfDist` separation on the support of
  `uvPlanarSquareQuadruple4D` whenever `80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁`.
* **`UCFC3` (`pyrTransferErrPoly`, `pyrTransferErrPoly_zero_and_le_linear`,
  `faithful_hUrsell4_lb_of_pyramid_and_coarse_octave`,
  `faithful_layer2_full_bundle_of_uv_and_pyramid`):**
  Welds `UCFC2a`, `UCFC2b`, `faithful_uv_jacobian_prod_enclosure`, and
  `faithful_planar_square_uv_box_cumulant_asymptotic` directly on `(L_sc, F_sc)` along
  `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁` with zero auxiliary quotient group `(G, L)`,
  zero `hfib2` hypothesis, and zero `hfib4` hypothesis, and packages the complete intrinsic
  Layer-2A + Layer-2B scalar UV bundle alongside `USAA4a`.
* **`UCFC4` (`pyrCollarOsc`, `abs_pyrCondExpect_le`, `pyrCollarOsc_and_goodEvent_deviation_le`,
  `iterCondCov2_coinciding_center_pos_foil`):**
  Proves the trajectory boundary-collar oscillation bound and measurable good small-field event
  decomposition `|pyrCondExpect ... V ω - iterCondExpect ... V| ≤ ε_osc + 2 * B_raw *
  P_V(G_goodᶜ)`, together with the coinciding-center (`torusInfDist = 0`, `1 ≤ r`) strict
  positivity control `0 < iterCondCov2 G s aSeq β₀ (cube4 M) r F F V` whenever `F U₁ ≠ F U₂`.

## What this file does not prove

* `faithful_hUrsell4_lb_of_pyramid_and_coarse_octave` takes the ultraviolet step-Jacobian bound
  `hε_jac` and the coarse-pyramid / coarse-octave hypothesis `hdesc_pyr` (comprising local bound
  `|Φ m x i V| ≤ M_loc m`, single-pyramid localization `|pyrCondExpect ... - ζ * Φ m x i V| ≤
  ε_pyr m`, and coarse-octave `s₁` box cumulant bound `|iterCoarseCumulant4 ... - ymFreeUrsell4
  ... * (g_eff m)^4| ≤ (1 / 16) * ...`) as explicit hypotheses; those bounds are not proved
  unconditionally from the bare 4D Wilson measure here.
* `faithful_layer2_full_bundle_of_uv_and_pyramid` additionally takes the three Layer-2A UV
  hypotheses `hann_uv`, `hsym_ge2`, and `hLat_af` (`4 * δ ≤ r`) as explicit hypotheses, and
  `pyrCollarOsc_and_goodEvent_deviation_le` takes the good-event oscillation bound `hgood` as an
  explicit hypothesis.
* `(UNB)` is not proved. Unconditional discharges of `hUrsell4_lb`, `hoffB`, `hrot`, `hv_floor`,
  `hpyr`, or `hcoarse_s1` without the named UV hypotheses are not proved. The four-dimensional
  continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedFibreAndCoarseCumulant4D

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
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVPlanarSquareCumulantWeld4D

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)
export Aperanton.UVOctaveScales4D (killingCouplingRatio uvOctaveScale uvCoarseSide)
export Aperanton.GroundedYangMillsSimplyConnected4D
  (faithfulOneLoopSlope faithfulTransmutedLambdaYM faithfulTwoLoopBetaSchedule)
export Aperanton.UVCompositeOperatorLocalization4D
  (ballCondPartition ballCondExpect annulusCondCentred uvAnnulusRadius)
export Aperanton.UVPropagatorAndAnisotropySymanzik4D (o4HaarIsoSchwinger)
export Aperanton.UVShortDistanceAFAndAnnulus4D
  (cAFCube twoPointRadialAF deepUVAfAlignedBump4D)
export Aperanton.UVPlanarSquareCumulantDischarge4D (uvPlanarSquareQuadruple4D)

noncomputable section

/-! ## Part 1. Coarse Site Projection `halfSite4D` & `coarseProjSite` Across `r` Doublings -/

/-- Periodic `ℓ^∞` site distance on a general 4D torus `Site4D N` (agrees definitionally with
    `torusInfDist M` when `N = cube4 M`). -/
def siteInfDist {N : Fin 4 → ℕ} (x y : Site4D N) : ℕ :=
  Finset.univ.sup (fun μ : Fin 4 ↦ torusCoordDist (N μ) (x μ) (y μ))

@[simp]
lemma siteInfDist_cube4 (M : ℕ) (x y : Site4D (cube4 M)) :
    siteInfDist x y = torusInfDist M x y := rfl

lemma siteInfDist_self {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) :
    siteInfDist x x = 0 := by
  unfold siteInfDist
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun μ _ ↦ (torusCoordDist_self (N μ) (x μ)).le

lemma siteInfDist_symm {N : Fin 4 → ℕ} (x y : Site4D N) :
    siteInfDist x y = siteInfDist y x := by
  unfold siteInfDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_symm (N μ) (x μ) (y μ)

lemma siteInfDist_triangle {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x y z : Site4D N) :
    siteInfDist x z ≤ siteInfDist x y + siteInfDist y z := by
  unfold siteInfDist
  refine Finset.sup_le fun μ _ ↦ (torusCoordDist_triangle (x μ) (y μ) (z μ)).trans ?_
  exact add_le_add
    (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (N ν) (x ν) (y ν)) (Finset.mem_univ μ))
    (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (N ν) (y ν) (z ν)) (Finset.mem_univ μ))

private lemma zmod_val_natCast_le_local {M : ℕ} [NeZero M] (n : ℕ) :
    ((n : ZMod M).val) ≤ n := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rw [ZMod.val_natCast]; exact Nat.mod_le n (m + 1)

lemma siteInfDist_shiftSite4D_le_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x : Site4D N) (μ : Fin 4) :
    siteInfDist x (shiftSite4D x μ) ≤ 1 := by
  unfold siteInfDist
  refine Finset.sup_le fun ρ _ ↦ ?_
  by_cases hρ : ρ = μ
  · subst hρ
    let xρ : ZMod (N ρ) := x ρ
    have hupd : shiftSite4D x ρ ρ = xρ + 1 := by
      unfold shiftSite4D; rw [Function.update_self]
    rw [hupd]
    unfold torusCoordDist
    have hsub : xρ + 1 - xρ = ((1 : ℕ) : ZMod (N ρ)) := by push_cast; ring
    rw [hsub]
    exact (min_le_right _ _).trans (zmod_val_natCast_le_local 1)
  · have hupd : shiftSite4D x μ ρ = x ρ := Function.update_of_ne hρ _ _
    rw [hupd, torusCoordDist_self (N ρ) (x ρ)]
    exact Nat.zero_le 1

lemma siteNear4D_imp_siteInfDist_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r : ℕ}
    {x y : Site4D N} (h : SiteNear4D N r x y) :
    siteInfDist x y ≤ r := by
  rcases h with ⟨d, hd_le, hd_eq⟩
  unfold siteInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  have hμ : y μ = x μ + (d μ : ZMod (N μ)) := hd_eq μ
  set k : ℕ := (d μ).natAbs
  have hk_le : k ≤ r := by
    have h1 : (k : ℤ) = |d μ| := Int.natCast_natAbs (d μ)
    have h2 := hd_le μ
    omega
  rcases Int.natAbs_eq (d μ) with hp | hn
  · have hy : y μ - x μ = (k : ZMod (N μ)) := by
      rw [hμ, hp, Int.cast_natCast]; ring
    rw [torusCoordDist_symm]
    unfold torusCoordDist
    rw [hy]
    exact (min_le_left _ _).trans ((zmod_val_natCast_le_local k).trans hk_le)
  · have hx : x μ - y μ = (k : ZMod (N μ)) := by
      rw [hμ, hn, Int.cast_neg, Int.cast_natCast]; ring
    unfold torusCoordDist
    rw [hx]
    exact (min_le_left _ _).trans ((zmod_val_natCast_le_local k).trans hk_le)

/-- Single-step dyadic quotient `Site4D (2 · Nc) → Site4D Nc` dividing each coordinate by `2`. -/
def halfSite4D {Nc : Fin 4 → ℕ} (x : Site4D (fun μ ↦ 2 * Nc μ)) : Site4D Nc :=
  fun μ ↦ (((x μ).val / 2 : ℕ) : ZMod (Nc μ))

private lemma boolStep_le_one_local (b : Bool) : boolStep b ≤ 1 := by
  cases b <;> decide

lemma halfSite4D_blockSite4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (η : Fin 4 → Bool) :
    halfSite4D (blockSite4D (Nf := fun μ ↦ 2 * Nc μ) z η) = z := by
  funext μ
  have hz_lt : (z μ).val < Nc μ := ZMod.val_lt (z μ)
  have hb_le : boolStep (η μ) ≤ 1 := boolStep_le_one_local (η μ)
  have hlt : 2 * (z μ).val + boolStep (η μ) < 2 * Nc μ := by omega
  have hcast : blockSite4D (Nf := fun μ ↦ 2 * Nc μ) z η μ =
      ((2 * (z μ).val + boolStep (η μ) : ℕ) : ZMod (2 * Nc μ)) := by
    simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
  have : NeZero (2 * Nc μ) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  unfold halfSite4D
  rw [hcast, ZMod.val_natCast_of_lt hlt]
  have hdiv : (2 * (z μ).val + boolStep (η μ)) / 2 = (z μ).val := by omega
  rw [hdiv, ZMod.natCast_zmod_val]

lemma halfSite4D_dblSite4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z : Site4D Nc) :
    halfSite4D (dblSite4D (Nf := fun μ ↦ 2 * Nc μ) z) = z := by
  rw [← blockSite4D_zeroParity (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ) z]
  exact halfSite4D_blockSite4D z (fun _ ↦ false)

lemma halfSite4D_shiftSite4D_blockSite4D_false {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) (hη : η μ = false) :
    halfSite4D (shiftSite4D (blockSite4D (Nf := fun ν ↦ 2 * Nc ν) z η) μ) = z := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have hz_lt : (z ν).val < Nc ν := ZMod.val_lt (z ν)
    have hlt : 2 * (z ν).val + 1 < 2 * Nc ν := by omega
    have : NeZero (2 * Nc ν) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc ν))⟩
    have hb0 : boolStep (η ν) = 0 := by simp [hη, boolStep]
    have hsh : shiftSite4D (blockSite4D (Nf := fun ρ ↦ 2 * Nc ρ) z η) ν ν =
        ((2 * (z ν).val + 1 : ℕ) : ZMod (2 * Nc ν)) := by
      unfold shiftSite4D
      rw [Function.update_self]
      simp [blockSite4D, dblSite4D, fineOffset, hb0, Nat.cast_add]
    unfold halfSite4D
    rw [hsh, ZMod.val_natCast_of_lt hlt]
    have hdiv : (2 * (z ν).val + 1) / 2 = (z ν).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  · have hsh : shiftSite4D (blockSite4D (Nf := fun ρ ↦ 2 * Nc ρ) z η) μ ν =
        blockSite4D (Nf := fun ρ ↦ 2 * Nc ρ) z η ν :=
      Function.update_of_ne hν _ _
    unfold halfSite4D
    rw [hsh]
    exact congrFun (halfSite4D_blockSite4D z η) ν

private lemma torusCoordDist_half_add_one_le {M : ℕ} [NeZero M] (w : ZMod (2 * M)) :
    torusCoordDist M (((w.val / 2 : ℕ) : ZMod M)) ((((w + 1).val / 2 : ℕ) : ZMod M)) ≤ 1 := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero (2 * M) := ⟨by omega⟩
  have hw_lt : w.val < 2 * M := ZMod.val_lt w
  by_cases hlast : w.val + 1 < 2 * M
  · have hw1_eq : w + 1 = ((w.val + 1 : ℕ) : ZMod (2 * M)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    have hval1 : (w + 1).val = w.val + 1 := by
      rw [hw1_eq, ZMod.val_natCast_of_lt hlast]
    rw [hval1]
    rcases Nat.even_or_odd w.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hd1 : (k + k) / 2 = k := by omega
      have hd2 : (k + k + 1) / 2 = k := by omega
      rw [hk, hd1, hd2, torusCoordDist_self M]
      exact Nat.zero_le 1
    · have hd1 : (2 * k + 1) / 2 = k := by omega
      have hd2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hk, hd1, hd2, torusCoordDist_symm]
      unfold torusCoordDist
      have hsub : ((k + 1 : ℕ) : ZMod M) - (k : ZMod M) = ((1 : ℕ) : ZMod M) := by
        push_cast; ring
      rw [hsub]
      exact (min_le_left _ _).trans (zmod_val_natCast_le_local 1)
  · have hw_eq : w.val = 2 * M - 1 := by omega
    have hw1_zero : w + 1 = 0 := by
      have h1 : w + 1 = ((w.val + 1 : ℕ) : ZMod (2 * M)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      have h2 : w.val + 1 = 2 * M := by omega
      rw [h1, h2, ZMod.natCast_self]
    have hd1 : (2 * M - 1) / 2 = M - 1 := by omega
    rw [hw_eq, hd1, hw1_zero, ZMod.val_zero]
    have hd0 : (0 : ℕ) / 2 = 0 := by decide
    rw [hd0, Nat.cast_zero]
    unfold torusCoordDist
    have hsub0 : (0 : ZMod M) - ((M - 1 : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_add, show 1 + (M - 1) = M by omega, ZMod.natCast_self]
    rw [hsub0]
    exact (min_le_right _ _).trans (zmod_val_natCast_le_local 1)

private lemma torusCoordDist_half_add_nat_le {M : ℕ} [NeZero M] :
    ∀ (d : ℕ) (w : ZMod (2 * M)),
      torusCoordDist M (((w.val / 2 : ℕ) : ZMod M))
        ((((w + (d : ZMod (2 * M))).val / 2 : ℕ) : ZMod M)) ≤ d
  | 0, w => by simp [torusCoordDist_self]
  | d + 1, w => by
    have hstep : w + ((d + 1 : ℕ) : ZMod (2 * M)) = (w + (d : ZMod (2 * M))) + 1 := by
      push_cast; ring
    rw [hstep]
    have htr := torusCoordDist_triangle (M := M)
      (((w.val / 2 : ℕ) : ZMod M))
      ((((w + (d : ZMod (2 * M))).val / 2 : ℕ) : ZMod M))
      (((((w + (d : ZMod (2 * M))) + 1).val / 2 : ℕ) : ZMod M))
    have hih := torusCoordDist_half_add_nat_le d w
    have h1 := torusCoordDist_half_add_one_le (w + (d : ZMod (2 * M)))
    omega

lemma torusCoordDist_half_le {M : ℕ} [NeZero M] (u v : ZMod (2 * M)) :
    torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) ≤
      torusCoordDist (2 * M) u v := by
  change torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) ≤
    min (u - v).val (v - u).val
  rcases le_total (u - v).val (v - u).val with hle | hle
  · rw [min_eq_left hle]
    have hu : u = v + (((u - v).val : ℕ) : ZMod (2 * M)) := by
      rw [ZMod.natCast_zmod_val]; abel
    conv_lhs => rw [hu]
    rw [torusCoordDist_symm M]
    exact torusCoordDist_half_add_nat_le (u - v).val v
  · rw [min_eq_right hle]
    have hv : v = u + (((v - u).val : ℕ) : ZMod (2 * M)) := by
      rw [ZMod.natCast_zmod_val]; abel
    conv_lhs => rw [hv]
    exact torusCoordDist_half_add_nat_le (v - u).val u

lemma siteInfDist_halfSite4D_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x y : Site4D (fun μ ↦ 2 * Nc μ)) :
    siteInfDist (halfSite4D x) (halfSite4D y) ≤ siteInfDist x y := by
  unfold siteInfDist halfSite4D
  refine Finset.sup_le fun μ _ ↦ (torusCoordDist_half_le (x μ) (y μ)).trans ?_
  exact Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (2 * Nc ν) (x ν) (y ν))
    (Finset.mem_univ μ)

/-- Iterated `r`-step coarse site projection `Site4D (scaleBox4D r Nc) → Site4D Nc`. -/
def coarseProjSite : ∀ (r : ℕ) {Nc : Fin 4 → ℕ}, Site4D (scaleBox4D r Nc) → Site4D Nc
  | 0, _, x => x
  | r + 1, _, x => coarseProjSite r (halfSite4D x)

lemma siteInfDist_coarseProjSite_le :
    ∀ (r : ℕ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (x y : Site4D (scaleBox4D r Nc)),
      siteInfDist (coarseProjSite r x) (coarseProjSite r y) ≤ siteInfDist x y
  | 0, _, _, _, _ => le_rfl
  | r + 1, Nc, _, x, y => by
    unfold coarseProjSite
    exact (siteInfDist_coarseProjSite_le r (halfSite4D x) (halfSite4D y)).trans
      (siteInfDist_halfSite4D_le x y)

lemma torusInfDist_coarseProjSite_shiftSite4D_le_one
    {M : ℕ} [NeZero M] (r : ℕ) (x : Site4D (scaleBox4D r (cube4 M))) (μ : Fin 4) :
    torusInfDist M (coarseProjSite r x) (coarseProjSite r (shiftSite4D x μ)) ≤ 1 := by
  rw [← siteInfDist_cube4]
  exact (siteInfDist_coarseProjSite_le r x (shiftSite4D x μ)).trans
    (siteInfDist_shiftSite4D_le_one x μ)

/-! ## Part 2. Exact Coarse-Cell Locality of `stapledBlockKer` -/

private lemma condStepSite_eq_add_offset {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite y ν b = y + fun ρ ↦ if ρ = ν then (boolStep b : ZMod (Nf ρ)) else 0 := by
  cases b
  · funext ρ; simp [condStepSite, boolStep]
  · funext ρ
    by_cases hρ : ρ = ν
    · subst hρ; simp [condStepSite, shiftSite4D, boolStep]
    · simp [condStepSite, shiftSite4D, hρ, boolStep]

private lemma fwdTransPath_congr_block {G : Type*} [Group G] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)]
    {U₁ U₂ : Link4D (fun μ ↦ 2 * Nc μ) → G} (x : Site4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (hU : ∀ e : Link4D (fun μ ↦ 2 * Nc μ), halfSite4D e.1 = x → U₁ e = U₂ e) :
    fwdTransPath U₁ (dblSite4D (Nf := fun μ ↦ 2 * Nc μ) x) η σ =
      fwdTransPath U₂ (dblSite4D (Nf := fun μ ↦ 2 * Nc μ) x) η σ := by
  have hinj := σ.injective
  let z0 : Site4D (fun μ ↦ 2 * Nc μ) := dblSite4D x
  let b0 : Fin 4 → Bool := fun _ ↦ false
  let b1 : Fin 4 → Bool := Function.update b0 (σ 0) (η (σ 0))
  let b2 : Fin 4 → Bool := Function.update b1 (σ 1) (η (σ 1))
  let b3 : Fin 4 → Bool := Function.update b2 (σ 2) (η (σ 2))
  have hy0 : z0 = blockSite4D (Nf := fun μ ↦ 2 * Nc μ) x b0 :=
    (blockSite4D_zeroParity (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ) x).symm
  have hstep : ∀ (b : Fin 4 → Bool) (ν : Fin 4) (hb : b ν = false) (c : Bool),
      condStepSite (blockSite4D (Nf := fun μ ↦ 2 * Nc μ) x b) ν c =
        blockSite4D (Nf := fun μ ↦ 2 * Nc μ) x (Function.update b ν c) := by
    intro b ν hb c
    funext ρ
    rw [condStepSite_eq_add_offset]
    by_cases hρ : ρ = ν
    · subst hρ
      simp [blockSite4D, fineOffset, hb, boolStep]
    · simp [blockSite4D, fineOffset, hρ]
  have hy1 : condStepSite z0 (σ 0) (η (σ 0)) =
      blockSite4D (Nf := fun μ ↦ 2 * Nc μ) x b1 := by
    rw [hy0]; exact hstep b0 (σ 0) rfl (η (σ 0))
  have hb1_1 : b1 (σ 1) = false := by
    dsimp [b1]; rw [Function.update_of_ne (hinj.ne (by decide : (1 : Fin 4) ≠ 0))]
  have hy2 : condStepSite (condStepSite z0 (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := fun μ ↦ 2 * Nc μ) x b2 := by
    rw [hy1]; exact hstep b1 (σ 1) hb1_1 (η (σ 1))
  have hb2_2 : b2 (σ 2) = false := by
    dsimp [b2, b1]
    rw [Function.update_of_ne (hinj.ne (by decide : (2 : Fin 4) ≠ 1)),
      Function.update_of_ne (hinj.ne (by decide : (2 : Fin 4) ≠ 0))]
  have hy3 : condStepSite (condStepSite (condStepSite z0 (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2)) = blockSite4D (Nf := fun μ ↦ 2 * Nc μ) x b3 := by
    rw [hy2]; exact hstep b2 (σ 2) hb2_2 (η (σ 2))
  have hhol : ∀ {y : Site4D (fun μ ↦ 2 * Nc μ)} (hy : halfSite4D y = x) (ν : Fin 4) (c : Bool),
      condStepHol U₁ y ν c = condStepHol U₂ y ν c := by
    intro y hy ν c
    cases c
    · rfl
    · exact hU (y, ν) hy
  unfold fwdTransPath
  dsimp only
  rw [hhol (halfSite4D_dblSite4D x) (σ 0) (η (σ 0)),
    hhol (by rw [hy1, halfSite4D_blockSite4D]) (σ 1) (η (σ 1)),
    hhol (by rw [hy2, halfSite4D_blockSite4D]) (σ 2) (η (σ 2)),
    hhol (by rw [hy3, halfSite4D_blockSite4D]) (σ 3) (η (σ 3))]

/-- **Exact Coarse-Pair Locality of `stapledLinkKer` (`stapledLinkKer_congr_coarse_pair`):**
    Every fine link read by `stapledLinkKer G s a U ℓ v` on `2 · Nc → Nc` has `halfSite4D` equal
     strictly to either `ℓ.1` or `shiftSite4D ℓ.1 ℓ.2` (zero overhang into any other cell!). -/
theorem stapledLinkKer_congr_coarse_pair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (ℓ : Link4D Nc) (v : G)
    {U₁ U₂ : Link4D (fun μ ↦ 2 * Nc μ) → G}
    (hU : ∀ e : Link4D (fun μ ↦ 2 * Nc μ),
      (halfSite4D e.1 = ℓ.1 ∨ halfSite4D e.1 = shiftSite4D ℓ.1 ℓ.2) → U₁ e = U₂ e) :
    stapledLinkKer G (Nf := fun μ ↦ 2 * Nc μ) (Nc := Nc) s a U₁ ℓ v =
      stapledLinkKer G (Nf := fun μ ↦ 2 * Nc μ) (Nc := Nc) s a U₂ ℓ v := by
  have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy (Nf := fun μ ↦ 2 * Nc μ) (Nc := Nc) U₁ ℓ η σ =
        stapledPathHolonomy (Nf := fun μ ↦ 2 * Nc μ) (Nc := Nc) U₂ ℓ η σ := by
    intro η hη σ
    have hη_false : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hf1 := fwdTransPath_congr_block (U₁ := U₁) (U₂ := U₂) ℓ.1 η σ
      (fun e he ↦ hU e (Or.inl he))
    have hf2 := fwdTransPath_congr_block (U₁ := U₁) (U₂ := U₂) (shiftSite4D ℓ.1 ℓ.2) η σ
      (fun e he ↦ hU e (Or.inr he))
    have hl1 : U₁ (blockSite4D ℓ.1 η, ℓ.2) = U₂ (blockSite4D ℓ.1 η, ℓ.2) :=
      hU _ (Or.inl (halfSite4D_blockSite4D ℓ.1 η))
    have hl2 : U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) =
        U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) :=
      hU _ (Or.inl (halfSite4D_shiftSite4D_blockSite4D_false ℓ.1 η ℓ.2 hη_false))
    unfold stapledPathHolonomy longTwoStep
    rw [hf1, hf2, hl1, hl2]
  have hact : ∀ w : G,
      stapledLinkAct (Nf := fun μ ↦ 2 * Nc μ) (Nc := Nc) s a U₁ ℓ w =
        stapledLinkAct (Nf := fun μ ↦ 2 * Nc μ) (Nc := Nc) s a U₂ ℓ w := by
    intro w
    rw [stapledLinkAct_def, stapledLinkAct_def]
    congr 1
    refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hpath η hη σ]
  unfold stapledLinkKer stapledLinkNorm
  simp_rw [hact]

/-! ## Part 3. Flat `r`-Step Trajectory Space & Fubini Identity with `iterCondExpect` -/

/-- Flat index type for all fine links across Blocking Levels `1 .. r` over `Nc`. -/
abbrev TrajLink4D (Nc : Fin 4 → ℕ) (r : ℕ) : Type :=
  Σ j : Fin r, Link4D (scaleBox4D (j.1 + 1) Nc)

/-- Normalized product Haar probability measure on `r`-step trajectories `TrajLink4D Nc r → G`. -/
def trajHaar4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Measure (TrajLink4D Nc r → G) :=
  Measure.pi (fun _ : TrajLink4D Nc r ↦ probHaar G)

/-- Extracts the level-`k` link configuration (`k = 0` is `V`, `k = j + 1` reads `ω` at `j`). -/
def trajLevelConfig {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ}
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ), k ≤ r → (Link4D (scaleBox4D k Nc) → G)
  | 0, _ => V
  | j + 1, hj => fun e ↦ ω ⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩

/-- Top fine-lattice configuration `Link4D (scaleBox4D r Nc) → G` of trajectory `(V, ω)`. -/
def trajTopConfig {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ}
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : Link4D (scaleBox4D r Nc) → G :=
  trajLevelConfig V ω r le_rfl

/-- Joint `r`-step multiscale Boltzmann weight of trajectory `ω` over coarse configuration `V`. -/
def iterTrajBoltzmann (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : ℝ :=
  wilsonBoltzmann4D s β₀ (trajTopConfig V ω) *
    ∏ j : Fin r,
      stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
        s (aSeq j.1)
        (trajLevelConfig V ω (j.1 + 1) j.isLt)
        (trajLevelConfig V ω j.1 j.isLt.le)

/-- Trajectory partition normalizer `∫ ω, iterTrajBoltzmann ... V ω`. -/
def iterTrajPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) : ℝ :=
  ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β₀ Nc r V ω ∂(trajHaar4D G Nc r)

/-- Trajectory expectation of any continuous trajectory functional `Ψ : (TrajLink4D Nc r → G) → ℝ`
    given coarse configuration `V`. -/
def iterTrajExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) : ℝ :=
  (∫ ω : TrajLink4D Nc r → G,
      iterTrajBoltzmann G s aSeq β₀ Nc r V ω * Ψ ω ∂(trajHaar4D G Nc r)) /
    iterTrajPartition G s aSeq β₀ Nc r V

lemma continuous_trajLevelConfig (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} (V : Link4D Nc → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      Continuous (fun ω : TrajLink4D Nc r → G ↦ trajLevelConfig V ω k hk)
  | 0, _ => continuous_const
  | j + 1, hj =>
    continuous_pi fun e ↦
      continuous_apply (⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩ : TrajLink4D Nc r)

lemma continuous_trajTopConfig (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} (V : Link4D Nc → G) :
    Continuous (trajTopConfig (r := r) V) :=
  continuous_trajLevelConfig G V r le_rfl

lemma continuous_iterTrajBoltzmann (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    Continuous (iterTrajBoltzmann G s aSeq β₀ Nc r V) := by
  unfold iterTrajBoltzmann trajTopConfig
  refine ((continuous_wilsonBoltzmann4D G hs β₀).comp
    (continuous_trajLevelConfig G V r le_rfl)).mul ?_
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  exact (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
    (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc) hs (aSeq j.1)).comp
      ((continuous_trajLevelConfig G V (j.1 + 1) j.isLt).prodMk
        (continuous_trajLevelConfig G V j.1 j.isLt.le))

lemma iterTrajBoltzmann_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    0 < iterTrajBoltzmann G s aSeq β₀ Nc r V ω := by
  unfold iterTrajBoltzmann
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ ↦
    stapledBlockKer_pos G hs (aSeq j.1) _ _)

/-- Equivalence splitting `TrajLink4D Nc (r + 1)` into top fine links `scaleBox4D (r + 1) Nc`
    plus lower trajectory `TrajLink4D Nc r`. -/
private def trajSplitIdxEquiv (Nc : Fin 4 → ℕ) (r : ℕ) :
    Link4D (scaleBox4D (r + 1) Nc) ⊕ TrajLink4D Nc r ≃ TrajLink4D Nc (r + 1) where
  toFun
    | Sum.inl e => ⟨⟨r, Nat.lt_succ_self r⟩, e⟩
    | Sum.inr ⟨⟨j, hj⟩, e⟩ => ⟨⟨j, Nat.lt_succ_of_lt hj⟩, e⟩
  invFun p :=
    if h : p.1.1 = r then
      Sum.inl (by cases p with | mk j e => cases j with | mk jv hj => dsimp at h; subst h; exact e)
    else
      Sum.inr ⟨⟨p.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.1.isLt) h⟩, p.2⟩
  left_inv x := by
    cases x with
    | inl e => simp
    | inr q =>
      rcases q with ⟨⟨j, hj⟩, e⟩
      have hne : j ≠ r := ne_of_lt hj
      simp [hne]
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, e⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl

private def trajSplitMeasEquiv (G : Type*) [MeasurableSpace G] (Nc : Fin 4 → ℕ) (r : ℕ) :
    (Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G) ≃ᵐ
      (TrajLink4D Nc (r + 1) → G) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Link4D (scaleBox4D (r + 1) Nc) ⊕ TrajLink4D Nc r ↦ G)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : TrajLink4D Nc (r + 1) ↦ G)
      (trajSplitIdxEquiv Nc r))

private lemma trajSplitMeasEquiv_inl {G : Type*} [MeasurableSpace G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G)
    (e : Link4D (scaleBox4D (r + 1) Nc)) :
    trajSplitMeasEquiv G Nc r (U, ω) ⟨⟨r, Nat.lt_succ_self r⟩, e⟩ = U e := by
  have hl : (⟨⟨r, Nat.lt_succ_self r⟩, e⟩ : TrajLink4D Nc (r + 1)) =
      trajSplitIdxEquiv Nc r (Sum.inl e) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : TrajLink4D Nc (r + 1) ↦ G) (trajSplitIdxEquiv Nc r)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (U, ω))
    (trajSplitIdxEquiv Nc r (Sum.inl e)) = U e
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma trajSplitMeasEquiv_inr {G : Type*} [MeasurableSpace G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G)
    (j : Fin r) (e : Link4D (scaleBox4D (j.1 + 1) Nc)) :
    trajSplitMeasEquiv G Nc r (U, ω) ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, e⟩ = ω ⟨j, e⟩ := by
  have hl : (⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, e⟩ : TrajLink4D Nc (r + 1)) =
      trajSplitIdxEquiv Nc r (Sum.inr ⟨j, e⟩) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : TrajLink4D Nc (r + 1) ↦ G) (trajSplitIdxEquiv Nc r)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (U, ω))
    (trajSplitIdxEquiv Nc r (Sum.inr ⟨j, e⟩)) = ω ⟨j, e⟩
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma measurePreserving_trajSplitMeasEquiv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    MeasurePreserving (trajSplitMeasEquiv G Nc r)
      ((linkHaar4D G (scaleBox4D (r + 1) Nc)).prod (trajHaar4D G Nc r))
      (trajHaar4D G Nc (r + 1)) := by
  unfold linkHaar4D trajHaar4D trajSplitMeasEquiv
  exact (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : TrajLink4D Nc (r + 1) ↦ probHaar G) (trajSplitIdxEquiv Nc r)).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Link4D (scaleBox4D (r + 1) Nc) ⊕ TrajLink4D Nc r ↦ probHaar G))

private lemma continuous_trajSplitMeasEquiv (G : Type*) [TopologicalSpace G] [MeasurableSpace G]
    (Nc : Fin 4 → ℕ) (r : ℕ) :
    Continuous (trajSplitMeasEquiv G Nc r) := by
  refine continuous_pi fun p ↦ ?_
  obtain ⟨s, rfl⟩ := (trajSplitIdxEquiv Nc r).surjective p
  cases s with
  | inl e =>
    have h : (fun x : (Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G) ↦
        trajSplitMeasEquiv G Nc r x (trajSplitIdxEquiv Nc r (Sum.inl e))) =
        fun x ↦ x.1 e := by
      funext x; exact trajSplitMeasEquiv_inl x.1 x.2 e
    rw [h]; exact (continuous_apply e).comp continuous_fst
  | inr q =>
    rcases q with ⟨j, e⟩
    have h : (fun x : (Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G) ↦
        trajSplitMeasEquiv G Nc r x (trajSplitIdxEquiv Nc r (Sum.inr ⟨j, e⟩))) =
        fun x ↦ x.2 ⟨j, e⟩ := by
      funext x; exact trajSplitMeasEquiv_inr x.1 x.2 j e
    rw [h]; exact (continuous_apply (⟨j, e⟩ : TrajLink4D Nc r)).comp continuous_snd

private lemma trajLevelConfig_split_lower {G : Type*} [MeasurableSpace G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (V : Link4D Nc → G) (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      trajLevelConfig V (trajSplitMeasEquiv G Nc r (U, ω)) k (Nat.le_succ_of_le hk) =
        trajLevelConfig V ω k hk
  | 0, _ => rfl
  | j + 1, hj => by
    funext e
    exact trajSplitMeasEquiv_inr U ω ⟨j, Nat.lt_of_succ_le hj⟩ e

private lemma trajTopConfig_split_succ {G : Type*} [MeasurableSpace G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (V : Link4D Nc → G) (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G) :
    trajTopConfig V (trajSplitMeasEquiv G Nc r (U, ω)) = U := by
  funext e
  exact trajSplitMeasEquiv_inl U ω e

/-- **Exact `r`-Step Trajectory Fubini Theorem (`iterStapledWeight_eq_traj_integral`):**
    Integrating any continuous fine weight `W : (Link4D (scaleBox4D r Nc) → G) → ℝ` against the
    product of all `r` transition kernels over `trajHaar4D G Nc r` equals
    `iterStapledWeight G s aSeq Nc r W V` identically. -/
theorem iterStapledWeight_eq_traj_integral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous W →
      ∀ V : Link4D Nc → G,
        iterStapledWeight G s aSeq Nc r W V =
          ∫ ω : TrajLink4D Nc r → G,
            (∏ j : Fin r,
              stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
                s (aSeq j.1)
                (trajLevelConfig V ω (j.1 + 1) j.isLt)
                (trajLevelConfig V ω j.1 j.isLt.le)) *
              W (trajTopConfig V ω) ∂(trajHaar4D G Nc r)
  | 0, W, _, V => by
    have : IsProbabilityMeasure (trajHaar4D G Nc 0) := by unfold trajHaar4D; infer_instance
    simp [iterStapledWeight, trajTopConfig, trajLevelConfig]
  | r + 1, W, hW, V => by
    unfold iterStapledWeight
    rw [iterStapledWeight_eq_traj_integral G hs aSeq Nc r
      (continuous_stepStapledWeight G hs (aSeq r) hW) V]
    let me := trajSplitMeasEquiv G Nc r
    have hmp := measurePreserving_trajSplitMeasEquiv G Nc r
    have hme_cont := continuous_trajSplitMeasEquiv G Nc r
    have : IsProbabilityMeasure (linkHaar4D G (scaleBox4D (r + 1) Nc)) := by
      unfold linkHaar4D; infer_instance
    have : IsProbabilityMeasure (trajHaar4D G Nc r) := by
      unfold trajHaar4D; infer_instance
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    have hprod_cont : Continuous (fun ω' : TrajLink4D Nc (r + 1) → G ↦
        (∏ j : Fin (r + 1),
          stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
            s (aSeq j.1)
            (trajLevelConfig V ω' (j.1 + 1) j.isLt)
            (trajLevelConfig V ω' j.1 j.isLt.le)) *
          W (trajTopConfig V ω')) := by
      refine (continuous_finsetProd Finset.univ fun j _ ↦ ?_).mul
        (hW.comp (continuous_trajTopConfig G V))
      exact (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
        (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc) hs (aSeq j.1)).comp
          ((continuous_trajLevelConfig G V (j.1 + 1) j.isLt).prodMk
            (continuous_trajLevelConfig G V j.1 j.isLt.le))
    have hint : Integrable (fun p : (Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G) ↦
        (∏ j : Fin (r + 1),
          stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
            s (aSeq j.1)
            (trajLevelConfig V (me p) (j.1 + 1) j.isLt)
            (trajLevelConfig V (me p) j.1 j.isLt.le)) *
          W (trajTopConfig V (me p)))
        ((linkHaar4D G (scaleBox4D (r + 1) Nc)).prod (trajHaar4D G Nc r)) :=
      (hprod_cont.comp hme_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_prod_symm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hsplit_ker : ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∏ j : Fin (r + 1),
          stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
            s (aSeq j.1)
            (trajLevelConfig V (me (U, ω)) (j.1 + 1) j.isLt)
            (trajLevelConfig V (me (U, ω)) j.1 j.isLt.le)) *
          W (trajTopConfig V (me (U, ω))) =
        (∏ j : Fin r,
          stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
            s (aSeq j.1)
            (trajLevelConfig V ω (j.1 + 1) j.isLt)
            (trajLevelConfig V ω j.1 j.isLt.le)) *
          (stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U (trajTopConfig V ω) * W U) := by
      intro U
      rw [Fin.prod_univ_castSucc]
      have hcast_prod :
          (∏ j : Fin r,
            stapledBlockKer G (Nf := scaleBox4D ((Fin.castSucc j).1 + 1) Nc)
              (Nc := scaleBox4D (Fin.castSucc j).1 Nc) s (aSeq (Fin.castSucc j).1)
              (trajLevelConfig V (me (U, ω)) ((Fin.castSucc j).1 + 1) (Fin.castSucc j).isLt)
              (trajLevelConfig V (me (U, ω)) (Fin.castSucc j).1 (Fin.castSucc j).isLt.le)) =
          ∏ j : Fin r,
            stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
              s (aSeq j.1)
              (trajLevelConfig V ω (j.1 + 1) j.isLt)
              (trajLevelConfig V ω j.1 j.isLt.le) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        change stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
            s (aSeq j.1)
            (trajLevelConfig V (me (U, ω)) (j.1 + 1) (Nat.lt_succ_of_lt j.isLt))
            (trajLevelConfig V (me (U, ω)) j.1 (Nat.le_succ_of_le j.isLt.le)) = _
        rw [trajLevelConfig_split_lower V U ω (j.1 + 1) j.isLt,
          trajLevelConfig_split_lower V U ω j.1 j.isLt.le]
      have hlast :
          stapledBlockKer G (Nf := scaleBox4D ((Fin.last r).1 + 1) Nc)
            (Nc := scaleBox4D (Fin.last r).1 Nc) s (aSeq (Fin.last r).1)
            (trajLevelConfig V (me (U, ω)) ((Fin.last r).1 + 1) (Fin.last r).isLt)
            (trajLevelConfig V (me (U, ω)) (Fin.last r).1 (Fin.last r).isLt.le) =
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U (trajTopConfig V ω) := by
        change stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) (trajTopConfig V (me (U, ω)))
            (trajLevelConfig V (me (U, ω)) r (Nat.le_succ_of_le le_rfl)) = _
        rw [trajTopConfig_split_succ V U ω, trajLevelConfig_split_lower V U ω r le_rfl]
        rfl
      rw [hcast_prod, hlast, trajTopConfig_split_succ V U ω, mul_assoc]
    simp_rw [hsplit_ker, integral_const_mul]
    rfl

theorem iterTrajPartition_eq_iterStapledBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    iterTrajPartition G s aSeq β₀ Nc r V = iterStapledBoltzmann4D G s aSeq β₀ Nc r V := by
  unfold iterTrajPartition iterStapledBoltzmann4D iterTrajBoltzmann
  rw [iterStapledWeight_eq_traj_integral G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀) V]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem iterTrajExpect_top_eq_iterCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) (V : Link4D Nc → G) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ F (trajTopConfig V ω)) =
      iterCondExpect G s aSeq β₀ Nc r F V := by
  unfold iterTrajExpect iterCondExpect
  rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V,
    iterStapledWeight_eq_traj_integral G hs aSeq Nc r
      (W := fun U ↦ wilsonBoltzmann4D s β₀ U * F U)
      ((continuous_wilsonBoltzmann4D G hs β₀).mul hF) V]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  unfold iterTrajBoltzmann
  ring

/-! ## Part 4 (`UCFC1`): Coarse-Ball Pyramid Markov Conditioning Across All `r` Levels -/

/-- Trajectory link predicate selecting links `(j, e)` whose coarse projection on `cube4 M` lies
    within `ℓ^∞` distance `≤ R` of center `z : Site4D (cube4 M)`. -/
def pyrLinkPred (M r R : ℕ) (z : Site4D (cube4 M)) (p : TrajLink4D (cube4 M) r) : Prop :=
  torusInfDist M z (coarseProjSite (p.1.1 + 1) p.2.1) ≤ R

instance instDecidablePredPyrLinkPred (M r R : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (pyrLinkPred M r R z) :=
  fun p ↦ Nat.decLe (torusInfDist M z (coarseProjSite (p.1.1 + 1) p.2.1)) R

/-- Patches interior pyramid links `u_in : Subtype (pyrLinkPred M r R z) → G` onto an exterior
    trajectory `ω : TrajLink4D (cube4 M) r → G`. -/
def patchPyrTraj {G : Type*} (M r R : ℕ) (z : Site4D (cube4 M))
    (u_in : Subtype (pyrLinkPred M r R z) → G) (ω : TrajLink4D (cube4 M) r → G) :
    TrajLink4D (cube4 M) r → G :=
  fun p ↦ if hp : pyrLinkPred M r R z p then u_in ⟨p, hp⟩ else ω p

/-- Haar probability measure on interior pyramid links `Subtype (pyrLinkPred M r R z) → G`. -/
def pyrLinkHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Measure (Subtype (pyrLinkPred M r R z) → G) :=
  Measure.pi (fun _ : Subtype (pyrLinkPred M r R z) ↦ probHaar G)

/-- Conditional pyramid partition integral holding `V` and exterior links of `ω` fixed. -/
def pyrCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) : ℝ :=
  ∫ u_in : Subtype (pyrLinkPred M r R z) → G,
    iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω)
      ∂(pyrLinkHaar G M r R z)

/-- Exact conditional expectation of a top-level fine observable `F` over pyramid `Π(z, R)`
    given `(V, ω|_{Π(z, R)^c})`. -/
def pyrCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) : ℝ :=
  (∫ u_in : Subtype (pyrLinkPred M r R z) → G,
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) *
        F (trajTopConfig V (patchPyrTraj M r R z u_in ω)) ∂(pyrLinkHaar G M r R z)) /
    pyrCondPartition G s aSeq β₀ M r R z V ω

lemma continuous_patchPyrTraj_pair (G : Type*) [TopologicalSpace G]
    (M r R : ℕ) (z : Site4D (cube4 M)) :
    Continuous (fun p : (TrajLink4D (cube4 M) r → G) × (Subtype (pyrLinkPred M r R z) → G) ↦
      patchPyrTraj M r R z p.2 p.1) := by
  refine continuous_pi fun q ↦ ?_
  unfold patchPyrTraj
  by_cases hq : pyrLinkPred M r R z q
  · simp only [hq, ↓reduceDIte]
    exact (continuous_apply (⟨q, hq⟩ : Subtype (pyrLinkPred M r R z))).comp continuous_snd
  · simp only [hq, ↓reduceDIte]
    exact (continuous_apply q).comp continuous_fst

theorem pyrCondPartition_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    0 < pyrCondPartition G s aSeq β₀ M r R z V ω := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  let f : (Subtype (pyrLinkPred M r R z) → G) → ℝ :=
    fun u_in ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω)
  have hf_cont : Continuous f :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V).comp
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_const : Continuous fun _ : Subtype (pyrLinkPred M r R z) → G ↦ ω).prodMk
          continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := iterTrajBoltzmann_pos G hs aSeq β₀ (cube4 M) r V _
  have hmono : (∫ _u : Subtype (pyrLinkPred M r R z) → G, f u₀ ∂(pyrLinkHaar G M r R z)) ≤
      pyrCondPartition G s aSeq β₀ M r R z V ω :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

theorem continuous_pyrCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (V : Link4D (cube4 M) → G) :
    Continuous (pyrCondPartition G s aSeq β₀ M r R z V) ∧
    Continuous (pyrCondExpect G s aSeq β₀ M r R z F V) := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  have hpatch := continuous_patchPyrTraj_pair G M r R z
  have hB : Continuous (fun q : (TrajLink4D (cube4 M) r → G) ×
      (Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z q.2 q.1)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V).comp hpatch
  have hF_q : Continuous (fun q : (TrajLink4D (cube4 M) r → G) ×
      (Subtype (pyrLinkPred M r R z) → G) ↦
      F (trajTopConfig V (patchPyrTraj M r R z q.2 q.1))) :=
    (hF.comp (continuous_trajTopConfig G V)).comp hpatch
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (ω : TrajLink4D (cube4 M) r → G) (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω))
    hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hpart : Continuous (pyrCondPartition G s aSeq β₀ M r R z V) := hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (ω : TrajLink4D (cube4 M) r → G) (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) *
        F (trajTopConfig V (patchPyrTraj M r R z u_in ω)))
    (hB.mul hF_q) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact ⟨hpart, hnum_s.div hpart fun ω ↦
    (pyrCondPartition_pos G hs aSeq β₀ M r R z V ω).ne'⟩

/-- Top-level plaquette touch predicate on `scaleBox4D r (cube4 M)` for pyramid `Π(z, R)`. -/
private def topPlaqTouchesPyr (M r R : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (scaleBox4D r (cube4 M))) : Bool :=
  decide (torusInfDist M z (coarseProjSite r p.1) ≤ R ∨
    torusInfDist M z (coarseProjSite r (shiftSite4D p.1 p.2.1.1)) ≤ R ∨
    torusInfDist M z (coarseProjSite r (shiftSite4D p.1 p.2.1.2)) ≤ R)

/-- Level-`j` coarse bond touch predicate for pyramid `Π(z, R)`. -/
private def bondTouchesPyr (M r R : ℕ) (z : Site4D (cube4 M))
    (j : Fin r) (ℓ : Link4D (scaleBox4D j.1 (cube4 M))) : Bool :=
  decide (torusInfDist M z (coarseProjSite j.1 ℓ.1) ≤ R ∨
    torusInfDist M z (coarseProjSite j.1 (shiftSite4D ℓ.1 ℓ.2)) ≤ R)

/-- Local pyramid Boltzmann factor collecting top plaquettes and level-`j` bond kernels touching
    `Π(z, R)`. -/
private def pyrTrajBoltzmann (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) : ℝ :=
  Real.exp (β₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ topPlaqTouchesPyr M r R z p = true),
    s (plaquetteHolonomy4D (trajTopConfig V ω) p)) *
  ∏ j : Fin r, ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ bondTouchesPyr M r R z j ℓ = true),
    stapledLinkKer G (Nf := scaleBox4D (j.1 + 1) (cube4 M)) (Nc := scaleBox4D j.1 (cube4 M))
      s (aSeq j.1)
      (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ
      (trajLevelConfig V ω j.1 j.isLt.le ℓ)

/-- Exterior trajectory Boltzmann factor collecting all plaquettes and bond kernels NOT touching
    `Π(z, R)`. -/
private def extTrajBoltzmann (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) : ℝ :=
  Real.exp (β₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (topPlaqTouchesPyr M r R z p = true)),
    s (plaquetteHolonomy4D (trajTopConfig V ω) p)) *
  ∏ j : Fin r, ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ (bondTouchesPyr M r R z j ℓ = true)),
    stapledLinkKer G (Nf := scaleBox4D (j.1 + 1) (cube4 M)) (Nc := scaleBox4D j.1 (cube4 M))
      s (aSeq j.1)
      (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ
      (trajLevelConfig V ω j.1 j.isLt.le ℓ)

private lemma iterTrajBoltzmann_eq_pyr_mul_ext
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V ω =
      pyrTrajBoltzmann G s aSeq β₀ M r R z V ω *
        extTrajBoltzmann G s aSeq β₀ M r R z V ω := by
  unfold iterTrajBoltzmann pyrTrajBoltzmann extTrajBoltzmann
  have hw : wilsonBoltzmann4D s β₀ (trajTopConfig V ω) =
      Real.exp (β₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ topPlaqTouchesPyr M r R z p = true),
        s (plaquetteHolonomy4D (trajTopConfig V ω) p)) *
      Real.exp (β₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (topPlaqTouchesPyr M r R z p = true)),
        s (plaquetteHolonomy4D (trajTopConfig V ω) p)) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [← Real.exp_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]
  have hk : (∏ j : Fin r,
        stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) (cube4 M)) (Nc := scaleBox4D j.1 (cube4 M))
          s (aSeq j.1) (trajLevelConfig V ω (j.1 + 1) j.isLt) (trajLevelConfig V ω j.1 j.isLt.le)) =
      (∏ j : Fin r, ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ bondTouchesPyr M r R z j ℓ = true),
        stapledLinkKer G s (aSeq j.1)
          (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ω j.1 j.isLt.le ℓ)) *
      (∏ j : Fin r, ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ (bondTouchesPyr M r R z j ℓ = true)),
        stapledLinkKer G s (aSeq j.1)
          (trajLevelConfig V ω (j.1 + 1) j.isLt) ℓ (trajLevelConfig V ω j.1 j.isLt.le ℓ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    unfold stapledBlockKer
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hw, hk]
  ring

private lemma extTrajBoltzmann_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    0 < extTrajBoltzmann G s aSeq β₀ M r R z V ω := by
  unfold extTrajBoltzmann
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun ℓ _ ↦
    stapledLinkKer_pos G hs (aSeq j.1) _ ℓ _)

private lemma extTrajBoltzmann_patchPyrTraj
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G)
    (u_in : Subtype (pyrLinkPred M r R z) → G) (ω : TrajLink4D (cube4 M) r → G) :
    extTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω) =
      extTrajBoltzmann G s aSeq β₀ M r R z V ω := by
  unfold extTrajBoltzmann
  congr 1
  · congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases r with _ | r'
    · rfl
    · have hnot : ¬ (topPlaqTouchesPyr M (r' + 1) R z p = true) := (Finset.mem_filter.mp hp).2
      unfold topPlaqTouchesPyr at hnot
      rw [decide_eq_true_eq] at hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1, h2⟩
      have hout : ∀ e : Link4D (scaleBox4D (r' + 1) (cube4 M)),
          R < torusInfDist M z (coarseProjSite (r' + 1) e.1) →
          trajTopConfig V (patchPyrTraj M (r' + 1) R z u_in ω) e = trajTopConfig V ω e := by
        intro e he
        change patchPyrTraj M (r' + 1) R z u_in ω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ =
          ω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩
        unfold patchPyrTraj
        have hnp : ¬ pyrLinkPred M (r' + 1) R z ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ := not_le.mpr he
        simp only [hnp, ↓reduceDIte]
      congr 1
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hout (p.1, p.2.1.1) h0,
        hout (shiftSite4D p.1 p.2.1.1, p.2.1.2) h1,
        hout (shiftSite4D p.1 p.2.1.2, p.2.1.1) h2,
        hout (p.1, p.2.1.2) h0]
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hnot : ¬ (bondTouchesPyr M r R z j ℓ = true) := (Finset.mem_filter.mp hℓ).2
    unfold bondTouchesPyr at hnot
    rw [decide_eq_true_eq] at hnot
    push Not at hnot
    rcases hnot with ⟨hb0, hb1⟩
    have hv_eq : trajLevelConfig V (patchPyrTraj M r R z u_in ω) j.1 j.isLt.le ℓ =
        trajLevelConfig V ω j.1 j.isLt.le ℓ := by
      rcases j with ⟨_ | j₀, hj⟩
      · rfl
      · change patchPyrTraj M r R z u_in ω ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ =
          ω ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩
        unfold patchPyrTraj
        have hnp : ¬ pyrLinkPred M r R z ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ := not_le.mpr hb0
        simp only [hnp, ↓reduceDIte]
    rw [hv_eq]
    refine stapledLinkKer_congr_coarse_pair G s (aSeq j.1) ℓ _ fun e he ↦ ?_
    change patchPyrTraj M r R z u_in ω ⟨j, e⟩ = ω ⟨j, e⟩
    unfold patchPyrTraj
    have hnp : ¬ pyrLinkPred M r R z ⟨j, e⟩ := by
      unfold pyrLinkPred coarseProjSite
      rcases he with he0 | he1
      · rw [he0]; exact not_le.mpr hb0
      · rw [he1]; exact not_le.mpr hb1
    simp only [hnp, ↓reduceDIte]

private lemma pyrTrajBoltzmann_patchPyrTraj_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G)
    (u_in : Subtype (pyrLinkPred M r R z) → G)
    {ω₁ ω₂ : TrajLink4D (cube4 M) r → G}
    (hω : ∀ q : TrajLink4D (cube4 M) r,
      torusInfDist M z (coarseProjSite (q.1.1 + 1) q.2.1) ≤ R + 2 → ω₁ q = ω₂ q) :
    pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω₁) =
      pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω₂) := by
  have hpatch_eq : ∀ q : TrajLink4D (cube4 M) r,
      torusInfDist M z (coarseProjSite (q.1.1 + 1) q.2.1) ≤ R + 2 →
      patchPyrTraj M r R z u_in ω₁ q = patchPyrTraj M r R z u_in ω₂ q := by
    intro q hq
    unfold patchPyrTraj
    by_cases hp : pyrLinkPred M r R z q
    · simp only [hp, ↓reduceDIte]
    · simp only [hp, ↓reduceDIte, hω q hq]
  unfold pyrTrajBoltzmann
  congr 1
  · congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases r with _ | r'
    · rfl
    · have htouch : topPlaqTouchesPyr M (r' + 1) R z p = true := (Finset.mem_filter.mp hp).2
      unfold topPlaqTouchesPyr at htouch
      rw [decide_eq_true_eq] at htouch
      have hp1_le : torusInfDist M z (coarseProjSite (r' + 1) p.1) ≤ R + 1 := by
        rcases htouch with h0 | h1 | h2
        · omega
        · have hs := torusInfDist_coarseProjSite_shiftSite4D_le_one (r' + 1) p.1 p.2.1.1
          rw [torusInfDist_symm] at hs
          have htr := torusInfDist_triangle z (coarseProjSite (r' + 1) (shiftSite4D p.1 p.2.1.1))
            (coarseProjSite (r' + 1) p.1)
          omega
        · have hs := torusInfDist_coarseProjSite_shiftSite4D_le_one (r' + 1) p.1 p.2.1.2
          rw [torusInfDist_symm] at hs
          have htr := torusInfDist_triangle z (coarseProjSite (r' + 1) (shiftSite4D p.1 p.2.1.2))
            (coarseProjSite (r' + 1) p.1)
          omega
      have hs1_le :
          torusInfDist M z (coarseProjSite (r' + 1) (shiftSite4D p.1 p.2.1.1)) ≤ R + 2 := by
        have htr := torusInfDist_triangle z (coarseProjSite (r' + 1) p.1)
          (coarseProjSite (r' + 1) (shiftSite4D p.1 p.2.1.1))
        have hs := torusInfDist_coarseProjSite_shiftSite4D_le_one (r' + 1) p.1 p.2.1.1
        omega
      have hs2_le :
          torusInfDist M z (coarseProjSite (r' + 1) (shiftSite4D p.1 p.2.1.2)) ≤ R + 2 := by
        have htr := torusInfDist_triangle z (coarseProjSite (r' + 1) p.1)
          (coarseProjSite (r' + 1) (shiftSite4D p.1 p.2.1.2))
        have hs := torusInfDist_coarseProjSite_shiftSite4D_le_one (r' + 1) p.1 p.2.1.2
        omega
      have hp1_le2 : torusInfDist M z (coarseProjSite (r' + 1) p.1) ≤ R + 2 := by omega
      have htop_eq : ∀ e : Link4D (scaleBox4D (r' + 1) (cube4 M)),
          torusInfDist M z (coarseProjSite (r' + 1) e.1) ≤ R + 2 →
          trajTopConfig V (patchPyrTraj M (r' + 1) R z u_in ω₁) e =
            trajTopConfig V (patchPyrTraj M (r' + 1) R z u_in ω₂) e :=
        fun e he ↦ hpatch_eq ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ he
      congr 1
      unfold plaquetteHolonomy4D
      dsimp only
      rw [htop_eq (p.1, p.2.1.1) hp1_le2,
        htop_eq (shiftSite4D p.1 p.2.1.1, p.2.1.2) hs1_le,
        htop_eq (shiftSite4D p.1 p.2.1.2, p.2.1.1) hs2_le,
        htop_eq (p.1, p.2.1.2) hp1_le2]
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have htouch : bondTouchesPyr M r R z j ℓ = true := (Finset.mem_filter.mp hℓ).2
    unfold bondTouchesPyr at htouch
    rw [decide_eq_true_eq] at htouch
    have hb0_le : torusInfDist M z (coarseProjSite j.1 ℓ.1) ≤ R + 1 := by
      rcases htouch with h0 | h1
      · omega
      · have hs := torusInfDist_coarseProjSite_shiftSite4D_le_one j.1 ℓ.1 ℓ.2
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (coarseProjSite j.1 (shiftSite4D ℓ.1 ℓ.2))
          (coarseProjSite j.1 ℓ.1)
        omega
    have hb1_le : torusInfDist M z (coarseProjSite j.1 (shiftSite4D ℓ.1 ℓ.2)) ≤ R + 2 := by
      have htr := torusInfDist_triangle z (coarseProjSite j.1 ℓ.1)
        (coarseProjSite j.1 (shiftSite4D ℓ.1 ℓ.2))
      have hs := torusInfDist_coarseProjSite_shiftSite4D_le_one j.1 ℓ.1 ℓ.2
      omega
    have hv_eq : trajLevelConfig V (patchPyrTraj M r R z u_in ω₁) j.1 j.isLt.le ℓ =
        trajLevelConfig V (patchPyrTraj M r R z u_in ω₂) j.1 j.isLt.le ℓ := by
      rcases j with ⟨_ | j₀, hj⟩
      · rfl
      · exact hpatch_eq ⟨⟨j₀, Nat.lt_of_succ_le hj.le⟩, ℓ⟩ (Nat.le_succ_of_le hb0_le)
    rw [hv_eq]
    refine stapledLinkKer_congr_coarse_pair G s (aSeq j.1) ℓ _ fun e he ↦ ?_
    refine hpatch_eq ⟨j, e⟩ ?_
    change torusInfDist M z (coarseProjSite j.1 (halfSite4D e.1)) ≤ R + 2
    rcases he with he0 | he1
    · rw [he0]; omega
    · rw [he1]; exact hb1_le

/-- **Pyramid Collar Locality (`pyrCondExpect_congr_collar`):**
    For any top-level observable `F` reading only links in `pyrLinkPred M r R z` (when `r ≥ 1`),
    `pyrCondExpect G s aSeq β₀ M r R z F V ω` depends ONLY on trajectory links `q` with
    `torusInfDist M z (coarseProjSite (q.1.1 + 1) q.2.1) ≤ R + 2` across ALL `r : ℕ`! -/
theorem pyrCondExpect_congr_collar (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hF_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F U₁ = F U₂)
    (V : Link4D (cube4 M) → G)
    {ω₁ ω₂ : TrajLink4D (cube4 M) r → G}
    (hω : ∀ q : TrajLink4D (cube4 M) r,
      torusInfDist M z (coarseProjSite (q.1.1 + 1) q.2.1) ≤ R + 2 → ω₁ q = ω₂ q) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω₁ =
      pyrCondExpect G s aSeq β₀ M r R z F V ω₂ := by
  have hext_eq : ∀ ω : TrajLink4D (cube4 M) r → G,
      pyrCondExpect G s aSeq β₀ M r R z F V ω =
        (∫ u_in, pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω) *
            F (trajTopConfig V (patchPyrTraj M r R z u_in ω)) ∂(pyrLinkHaar G M r R z)) /
          (∫ u_in, pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω)
            ∂(pyrLinkHaar G M r R z)) := by
    intro ω
    unfold pyrCondExpect pyrCondPartition
    have hnum_pt : ∀ u_in,
        iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) *
          F (trajTopConfig V (patchPyrTraj M r R z u_in ω)) =
        extTrajBoltzmann G s aSeq β₀ M r R z V ω *
          (pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω) *
            F (trajTopConfig V (patchPyrTraj M r R z u_in ω))) := fun u_in ↦ by
      rw [iterTrajBoltzmann_eq_pyr_mul_ext G s aSeq β₀ M r R z V,
        extTrajBoltzmann_patchPyrTraj G s aSeq β₀ M r R z V u_in ω]
      ring
    have hden_pt : ∀ u_in,
        iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) =
        extTrajBoltzmann G s aSeq β₀ M r R z V ω *
          pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω) := fun u_in ↦ by
      rw [iterTrajBoltzmann_eq_pyr_mul_ext G s aSeq β₀ M r R z V,
        extTrajBoltzmann_patchPyrTraj G s aSeq β₀ M r R z V u_in ω]
      ring
    simp_rw [hnum_pt, hden_pt, integral_const_mul]
    exact mul_div_mul_left _ _ (extTrajBoltzmann_pos G hs aSeq β₀ M r R z V ω).ne'
  rw [hext_eq ω₁, hext_eq ω₂]
  have hF_pt : ∀ u_in,
      F (trajTopConfig V (patchPyrTraj M r R z u_in ω₁)) =
        F (trajTopConfig V (patchPyrTraj M r R z u_in ω₂)) := by
    intro u_in
    rcases r with _ | r'
    · rfl
    · refine hF_loc _ _ fun e he ↦ ?_
      change patchPyrTraj M (r' + 1) R z u_in ω₁ ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ =
        patchPyrTraj M (r' + 1) R z u_in ω₂ ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩
      have hp : pyrLinkPred M (r' + 1) R z ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ := he
      unfold patchPyrTraj
      simp only [hp, ↓reduceDIte]
  have hB_pt : ∀ u_in,
      pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω₁) =
        pyrTrajBoltzmann G s aSeq β₀ M r R z V (patchPyrTraj M r R z u_in ω₂) :=
    fun u_in ↦ pyrTrajBoltzmann_patchPyrTraj_congr G s aSeq β₀ z V u_in hω
  simp_rw [hB_pt, hF_pt]

/-- **Single-Pyramid Markov Tower Law (`iterTrajExpect_mul_pyrCondExpect_eq`):**
    For any continuous `G_ext` independent of `pyrLinkPred M r R z` and any continuous top-level
    observable `F`, `iterTrajExpect (G_ext * F∘top) = iterTrajExpect (G_ext * pyrCondExpect F)`. -/
theorem iterTrajExpect_mul_pyrCondExpect_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (V : Link4D (cube4 M) → G)
    {G_ext : (TrajLink4D (cube4 M) r → G) → ℝ}
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hG_cont : Continuous G_ext) (hF_cont : Continuous F)
    (hG_ext : ∀ ω₁ ω₂ : TrajLink4D (cube4 M) r → G,
      (∀ q : TrajLink4D (cube4 M) r, ¬ pyrLinkPred M r R z q → ω₁ q = ω₂ q) →
        G_ext ω₁ = G_ext ω₂) :
    iterTrajExpect G s aSeq β₀ (cube4 M) r V (fun ω ↦ G_ext ω * F (trajTopConfig V ω)) =
      iterTrajExpect G s aSeq β₀ (cube4 M) r V
        (fun ω ↦ G_ext ω * pyrCondExpect G s aSeq β₀ M r R z F V ω) := by
  unfold iterTrajExpect
  congr 1
  let me := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : TrajLink4D (cube4 M) r ↦ G) (pyrLinkPred M r R z)
  let μ_in := pyrLinkHaar G M r R z
  let μ_out : Measure ({q : TrajLink4D (cube4 M) r // ¬ pyrLinkPred M r R z q} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in pyrLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (trajHaar4D G (cube4 M) r) := by
    unfold trajHaar4D μ_in pyrLinkHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : TrajLink4D (cube4 M) r ↦ probHaar G) (pyrLinkPred M r R z)).symm
  let liftOut : ({q : TrajLink4D (cube4 M) r // ¬ pyrLinkPred M r R z q} → G) →
      (TrajLink4D (cube4 M) r → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype (pyrLinkPred M r R z) → G)
      (w_out : {q : TrajLink4D (cube4 M) r // ¬ pyrLinkPred M r R z q} → G),
      me.symm (u_in, w_out) = patchPyrTraj M r R z u_in (liftOut w_out) := by
    intro u_in w_out; funext q
    by_cases hq : pyrLinkPred M r R z q <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchPyrTraj, liftOut, hq]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun q ↦ ?_
    by_cases hq : pyrLinkPred M r R z q
    · have h1 : (fun p : (Subtype (pyrLinkPred M r R z) → G) ×
          ({q' // ¬ pyrLinkPred M r R z q'} → G) ↦ me.symm p q) =
          fun p ↦ p.1 ⟨q, hq⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
      rw [h1]; exact (continuous_apply (⟨q, hq⟩ : Subtype (pyrLinkPred M r R z))).comp
        continuous_fst
    · have h2 : (fun p : (Subtype (pyrLinkPred M r R z) → G) ×
          ({q' // ¬ pyrLinkPred M r R z q'} → G) ↦ me.symm p q) =
          fun p ↦ p.2 ⟨q, hq⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
      rw [h2]; exact (continuous_apply (⟨q, hq⟩ : {q' // ¬ pyrLinkPred M r R z q'})).comp
        continuous_snd
  have hB_cont := continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V
  have hFtop_cont : Continuous (fun ω ↦ F (trajTopConfig V ω)) :=
    hF_cont.comp (continuous_trajTopConfig G V)
  have hcond_cont := (continuous_pyrCondExpect G hs aSeq β₀ M r R z hF_cont V).2
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (me.symm p) *
      (G_ext (me.symm p) * F (trajTopConfig V (me.symm p)))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hFtop_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (me.symm p) *
      (G_ext (me.symm p) * pyrCondExpect G s aSeq β₀ M r R z F V (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype (pyrLinkPred M r R z) → G,
      G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
    fun u_in ↦ hG_ext _ _ fun q hq ↦ by rw [hme_patch]; simp [patchPyrTraj, hq]
  have hC_indep : ∀ u_in : Subtype (pyrLinkPred M r R z) → G,
      pyrCondExpect G s aSeq β₀ M r R z F V (me.symm (u_in, w_out)) =
        pyrCondExpect G s aSeq β₀ M r R z F V (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype (pyrLinkPred M r R z) → G,
        patchPyrTraj M r R z v_in (me.symm (u_in, w_out)) =
          patchPyrTraj M r R z v_in (liftOut w_out) := by
      intro v_in; funext q
      by_cases hq : pyrLinkPred M r R z q
      · simp only [patchPyrTraj, hq, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchPyrTraj, hq, ↓reduceDIte]
    unfold pyrCondExpect pyrCondPartition
    simp_rw [hp_eq]
  have hlhs_pull : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) * F (trajTopConfig V (me.symm (u_in, w_out)))) ∂μ_in) =
      G_ext (liftOut w_out) *
        ∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
            (patchPyrTraj M r R z u_in (liftOut w_out)) *
          F (trajTopConfig V (patchPyrTraj M r R z u_in (liftOut w_out))) ∂μ_in := by
    have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * F (trajTopConfig V (me.symm (u_in, w_out)))) =
        G_ext (liftOut w_out) *
          (iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
              (patchPyrTraj M r R z u_in (liftOut w_out)) *
            F (trajTopConfig V (patchPyrTraj M r R z u_in (liftOut w_out)))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) *
          pyrCondExpect G s aSeq β₀ M r R z F V (me.symm (u_in, w_out))) ∂μ_in) =
      (G_ext (liftOut w_out) * pyrCondExpect G s aSeq β₀ M r R z F V (liftOut w_out)) *
        pyrCondPartition G s aSeq β₀ M r R z V (liftOut w_out) := by
    have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) *
            pyrCondExpect G s aSeq β₀ M r R z F V (me.symm (u_in, w_out))) =
        (G_ext (liftOut w_out) * pyrCondExpect G s aSeq β₀ M r R z F V (liftOut w_out)) *
          iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
            (patchPyrTraj M r R z u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (pyrCondPartition_pos G hs aSeq β₀ M r R z V (liftOut w_out)).ne'
  unfold pyrCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-- **UCFC1 (`iterCondExpect_disjoint_pyramids_prod_eq` — Exact `k`-Pyramid Markov Factorization):**
    Across ANY number of blocking steps `r : ℕ` and coarse configuration `V : Link4D (cube4 M) → G`,
    whenever `k` coarse centers `z : Fin k → Site4D (cube4 M)` satisfy pairwise separation
    `R i + R j + 3 ≤ torusInfDist M (z i) (z j)` (`i ≠ j`) and each continuous top-level observable
    `F i` reads only fine links projecting into `B_c(z i, R i)`, the `r`-step expectation
    `iterCondExpect ... (∏ i, F i) V` equals the trajectory expectation of the product of pyramid
    conditional expectations `∏ i, pyrCondExpect ... (R i) (z i) (F i) V ω`! -/
theorem iterCondExpect_disjoint_pyramids_prod_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r k : ℕ} [NeZero M] (z : Fin k → Site4D (cube4 M)) (R : Fin k → ℕ)
    (hsep : ∀ i j : Fin k, i ≠ j → R i + R j + 3 ≤ torusInfDist M (z i) (z j))
    (F : Fin k → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (hF_cont : ∀ i : Fin k, Continuous (F i))
    (hF_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R i → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (V : Link4D (cube4 M) → G) :
    iterCondExpect G s aSeq β₀ (cube4 M) r (fun U ↦ ∏ i : Fin k, F i U) V =
      iterTrajExpect G s aSeq β₀ (cube4 M) r V
        (fun ω ↦ ∏ i : Fin k, pyrCondExpect G s aSeq β₀ M r (R i) (z i) (F i) V ω) := by
  rw [← iterTrajExpect_top_eq_iterCondExpect G hs aSeq β₀ (cube4 M) r
    (continuous_finsetProd Finset.univ fun i _ ↦ hF_cont i) V]
  have hgen : ∀ (S : Finset (Fin k)) (G_ext : (TrajLink4D (cube4 M) r → G) → ℝ),
      Continuous G_ext →
      (∀ (i : Fin k), i ∈ S → ∀ ω₁ ω₂ : TrajLink4D (cube4 M) r → G,
        (∀ q : TrajLink4D (cube4 M) r, ¬ pyrLinkPred M r (R i) (z i) q → ω₁ q = ω₂ q) →
          G_ext ω₁ = G_ext ω₂) →
      iterTrajExpect G s aSeq β₀ (cube4 M) r V
          (fun ω ↦ G_ext ω * ∏ i ∈ S, F i (trajTopConfig V ω)) =
        iterTrajExpect G s aSeq β₀ (cube4 M) r V
          (fun ω ↦ G_ext ω * ∏ i ∈ S, pyrCondExpect G s aSeq β₀ M r (R i) (z i) (F i) V ω) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro G_ext _ _
      simp only [Finset.prod_empty]
    | @insert i₀ S' hi₀ ih =>
      intro G_ext hG_cont hG_indep
      have hrew1 : (fun ω ↦ G_ext ω * ∏ i ∈ insert i₀ S', F i (trajTopConfig V ω)) =
          fun ω ↦ (G_ext ω * ∏ j ∈ S', F j (trajTopConfig V ω)) * F i₀ (trajTopConfig V ω) := by
        funext ω; rw [Finset.prod_insert hi₀]; ring
      have hFtop : ∀ j : Fin k, Continuous (fun ω ↦ F j (trajTopConfig V ω)) := fun j ↦
        (hF_cont j).comp (continuous_trajTopConfig G V)
      have hprod_S'_cont : Continuous (fun ω ↦ ∏ j ∈ S', F j (trajTopConfig V ω)) :=
        continuous_finsetProd S' fun j _ ↦ hFtop j
      have hstep1 := iterTrajExpect_mul_pyrCondExpect_eq G hs aSeq β₀ (z i₀) V
        (R := R i₀) (G_ext := fun ω ↦ G_ext ω * ∏ j ∈ S', F j (trajTopConfig V ω))
        (hG_cont.mul hprod_S'_cont) (hF_cont i₀) fun ω₁ ω₂ hω ↦ by
          have hg := hG_indep i₀ (Finset.mem_insert_self i₀ S') ω₁ ω₂ hω
          have hp : (∏ j ∈ S', F j (trajTopConfig V ω₁)) =
              ∏ j ∈ S', F j (trajTopConfig V ω₂) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rcases r with _ | r'
            · rfl
            · refine hF_loc j _ _ fun e hej ↦ hω ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ fun hei₀ ↦ ?_
              have hji₀ : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
              have htr := torusInfDist_triangle (z j) (coarseProjSite (r' + 1) e.1) (z i₀)
              rw [torusInfDist_symm M (coarseProjSite (r' + 1) e.1) (z i₀)] at htr
              have hs_ij := hsep j i₀ hji₀
              unfold pyrLinkPred at hei₀
              change torusInfDist M (z i₀) (coarseProjSite (r' + 1) e.1) ≤ R i₀ at hei₀
              omega
          rw [hg, hp]
      rw [hrew1, hstep1]
      have hrew2 : (fun ω ↦ (G_ext ω * ∏ j ∈ S', F j (trajTopConfig V ω)) *
            pyrCondExpect G s aSeq β₀ M r (R i₀) (z i₀) (F i₀) V ω) =
          fun ω ↦ (G_ext ω * pyrCondExpect G s aSeq β₀ M r (R i₀) (z i₀) (F i₀) V ω) *
            ∏ j ∈ S', F j (trajTopConfig V ω) := by
        funext ω; ring
      rw [hrew2]
      have hcond_cont :=
        (continuous_pyrCondExpect G hs aSeq β₀ M r (R i₀) (z i₀) (hF_cont i₀) V).2
      have hstep2 := ih
        (fun ω ↦ G_ext ω * pyrCondExpect G s aSeq β₀ M r (R i₀) (z i₀) (F i₀) V ω)
        (hG_cont.mul hcond_cont) fun j hj ω₁ ω₂ hω ↦ by
          have hg := hG_indep j (Finset.mem_insert_of_mem hj) ω₁ ω₂ hω
          have hji₀ : i₀ ≠ j := fun h ↦ hi₀ (h ▸ hj)
          have hcb := pyrCondExpect_congr_collar G hs aSeq β₀ (z i₀) (hF_loc i₀) V
            (ω₁ := ω₁) (ω₂ := ω₂) fun q hq_col ↦ hω q fun hq_j ↦ by
              have htr := torusInfDist_triangle (z i₀)
                (coarseProjSite (q.1.1 + 1) q.2.1) (z j)
              rw [torusInfDist_symm M (coarseProjSite (q.1.1 + 1) q.2.1) (z j)] at htr
              have hs_ij := hsep i₀ j hji₀
              unfold pyrLinkPred at hq_j
              omega
          rw [hg, hcb]
      rw [hstep2]
      congr 1
      funext ω
      rw [Finset.prod_insert hi₀]
      ring
  have h1 := hgen Finset.univ (fun _ ↦ 1) continuous_const (fun _ _ _ _ _ ↦ rfl)
  simpa only [one_mul] using h1

/-! ## Part 5 (`UCFC2a`): Unconditional Elimination of `hfib2` & `hfib4` from Pyramid Bound -/

lemma iterTrajExpect_pos_den (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    0 < iterTrajPartition G s aSeq β₀ Nc r V := by
  rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V]
  exact iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
    (fun _ ↦ Real.exp_pos _) V

lemma iterTrajExpect_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) (c : ℝ) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun _ ↦ c) = c := by
  have hZ := iterTrajExpect_pos_den G hs aSeq β₀ Nc r V
  unfold iterTrajExpect
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ c hZ.ne'

lemma iterTrajExpect_sub_cont (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    {Ψ₁ Ψ₂ : (TrajLink4D Nc r → G) → ℝ} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ₁ ω - Ψ₂ ω) =
      iterTrajExpect G s aSeq β₀ Nc r V Ψ₁ - iterTrajExpect G s aSeq β₀ Nc r V Ψ₂ := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hB := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  unfold iterTrajExpect
  rw [← sub_div]
  congr 1
  have hrew : (fun ω ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V ω * (Ψ₁ ω - Ψ₂ ω)) =
      fun ω ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V ω * Ψ₁ ω -
        iterTrajBoltzmann G s aSeq β₀ Nc r V ω * Ψ₂ ω := by funext ω; ring
  rw [hrew]
  exact integral_sub
    ((hB.mul h₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hB.mul h₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma iterTrajExpect_const_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (c : ℝ) (Ψ : (TrajLink4D Nc r → G) → ℝ) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ c * Ψ ω) =
      c * iterTrajExpect G s aSeq β₀ Nc r V Ψ := by
  unfold iterTrajExpect
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

lemma abs_iterTrajExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    {B : ℝ} (hB_le : ∀ ω, |Ψ ω| ≤ B) :
    |iterTrajExpect G s aSeq β₀ Nc r V Ψ| ≤ B := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hZ := iterTrajExpect_pos_den G hs aSeq β₀ Nc r V
  have hB := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  unfold iterTrajExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∫ ω, iterTrajBoltzmann G s aSeq β₀ Nc r V ω * Ψ ω ∂(trajHaar4D G Nc r)|
      ≤ ∫ ω, ‖iterTrajBoltzmann G s aSeq β₀ Nc r V ω * Ψ ω‖ ∂(trajHaar4D G Nc r) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ ω, iterTrajBoltzmann G s aSeq β₀ Nc r V ω * B ∂(trajHaar4D G Nc r) := by
        refine integral_mono
          ((hB.mul hΨ).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hB.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun ω ↦ ?_
        have hw_pos := iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB_le ω) hw_pos.le
    _ = B * iterTrajPartition G s aSeq β₀ Nc r V := by
        rw [integral_mul_const, mul_comm]; rfl

/-- **UCFC2a (`pyrCondExpect_discharges_htail_hfib2_hfib4`):**
    Whenever four fine sites `σ : Fin 4 → Site4D (scaleBox4D r (cube4 M))` have coarse projections
    `z i := coarseProjSite r (σ i)` separated by `2 * R + 3 ≤ torusInfDist M (z i) (z j)` (`1 ≤ R`)
    and each `F i` is continuous and `1`-local around `σ i` (e.g. `Z * centred plaqCubeCellField`),
    a single-pyramid conditional expectation bound
      `|pyrCondExpect G s aSeq β₀ M r R (z i) (F i) V ω - ψ i V| ≤ ε_pyr`
    with `|ψ i V| ≤ B_loc` **unconditionally and simultaneously** discharges:
    1. `|iterCondExpect G s aSeq β₀ (cube4 M) r (F i) V - ψ i V| ≤ ε_pyr` (`htail`),
    2. `|iterCondCov2 G s aSeq β₀ (cube4 M) r (F i) (F j) V| ≤ 4 * ε_pyr ^ 2` for `i ≠ j` (`hfib2`),
    3. `|iterCondProdDefect4 G s aSeq β₀ (cube4 M) r F V| ≤ 8 * (B_loc + ε_pyr) ^ 3 * ε_pyr`,
    with **zero `a_m^{-4}` bare UV divergence** across all `r : ℕ`! -/
theorem pyrCondExpect_discharges_htail_hfib2_hfib4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (σ : Fin 4 → Site4D (scaleBox4D r (cube4 M)))
    (hsep : ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j)))
    (F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (hF_cont : ∀ i : Fin 4, Continuous (F i))
    (hF_loc1 : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        SiteNear4D (scaleBox4D r (cube4 M)) 1 (σ i) e.1 → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (ψ : Fin 4 → (Link4D (cube4 M) → G) → ℝ)
    {B_loc ε_pyr : ℝ} (hB_nn : 0 ≤ B_loc) (hε_nn : 0 ≤ ε_pyr)
    (V : Link4D (cube4 M) → G)
    (hψ_bdd : ∀ i : Fin 4, |ψ i V| ≤ B_loc)
    (hpyr : ∀ (i : Fin 4) (ω : TrajLink4D (cube4 M) r → G),
      |pyrCondExpect G s aSeq β₀ M r R (coarseProjSite r (σ i)) (F i) V ω - ψ i V| ≤ ε_pyr) :
    (∀ i : Fin 4, |iterCondExpect G s aSeq β₀ (cube4 M) r (F i) V - ψ i V| ≤ ε_pyr) ∧
    (∀ i j : Fin 4, i ≠ j →
      |iterCondCov2 G s aSeq β₀ (cube4 M) r (F i) (F j) V| ≤ 4 * ε_pyr ^ 2) ∧
    |iterCondProdDefect4 G s aSeq β₀ (cube4 M) r F V| ≤
      8 * (B_loc + ε_pyr) ^ 3 * ε_pyr := by
  let z : Fin 4 → Site4D (cube4 M) := fun i ↦ coarseProjSite r (σ i)
  let g : Fin 4 → (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun i ω ↦ pyrCondExpect G s aSeq β₀ M r R (z i) (F i) V ω
  let μ : Fin 4 → ℝ := fun i ↦ iterCondExpect G s aSeq β₀ (cube4 M) r (F i) V
  have hg_cont : ∀ i : Fin 4, Continuous (g i) := fun i ↦
    (continuous_pyrCondExpect G hs aSeq β₀ M r R (z i) (hF_cont i) V).2
  have hF_pyr_loc : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F i U₁ = F i U₂ := by
    intro i U₁ U₂ hU
    refine hF_loc1 i U₁ U₂ fun e he ↦ hU e ?_
    have hd1 : siteInfDist (σ i) e.1 ≤ 1 := siteNear4D_imp_siteInfDist_le he
    have hd2 : torusInfDist M (z i) (coarseProjSite r e.1) ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact (siteInfDist_coarseProjSite_le r (σ i) e.1).trans hd1
    omega
  -- 1. Single-site tower identity `μ i = E_V[g i]` and `htail`:
  have hμ_eq : ∀ i : Fin 4, μ i = iterTrajExpect G s aSeq β₀ (cube4 M) r V (g i) := by
    intro i
    have h1 := iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ (k := 1)
      (fun _ ↦ z i) (fun _ ↦ R) (fun a b hab ↦ absurd (Subsingleton.elim a b) hab)
      (fun _ ↦ F i) (fun _ ↦ hF_cont i) (fun _ ↦ hF_pyr_loc i) V
    simpa [Fin.prod_univ_one, μ, g] using h1
  have htail : ∀ i : Fin 4, |μ i - ψ i V| ≤ ε_pyr := by
    intro i
    rw [hμ_eq i, ← iterTrajExpect_const G hs aSeq β₀ (cube4 M) r V (ψ i V),
      ← iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) r V (hg_cont i) continuous_const]
    exact abs_iterTrajExpect_le G hs aSeq β₀ (cube4 M) r V
      ((hg_cont i).sub continuous_const) (hpyr i)
  have hg_sub_μ : ∀ (i : Fin 4) (ω : TrajLink4D (cube4 M) r → G),
      |g i ω - μ i| ≤ 2 * ε_pyr := fun i ω ↦ by
    calc |g i ω - μ i| = |(g i ω - ψ i V) + (ψ i V - μ i)| := congrArg abs (by ring)
      _ ≤ |g i ω - ψ i V| + |ψ i V - μ i| := abs_add_le _ _
      _ = |g i ω - ψ i V| + |μ i - ψ i V| := by rw [abs_sub_comm (ψ i V) (μ i)]
      _ ≤ ε_pyr + ε_pyr := add_le_add (hpyr i ω) (htail i)
      _ = 2 * ε_pyr := by ring
  have hg_bdd : ∀ (i : Fin 4) (ω : TrajLink4D (cube4 M) r → G),
      |g i ω| ≤ B_loc + ε_pyr := fun i ω ↦ by
    calc |g i ω| = |(g i ω - ψ i V) + ψ i V| := congrArg abs (by ring)
      _ ≤ |g i ω - ψ i V| + |ψ i V| := abs_add_le _ _
      _ ≤ B_loc + ε_pyr := by linarith [hpyr i ω, hψ_bdd i]
  have hμ_bdd : ∀ i : Fin 4, |μ i| ≤ B_loc + ε_pyr := fun i ↦ by
    calc |μ i| = |(μ i - ψ i V) + ψ i V| := congrArg abs (by ring)
      _ ≤ |μ i - ψ i V| + |ψ i V| := abs_add_le _ _
      _ ≤ B_loc + ε_pyr := by linarith [htail i, hψ_bdd i]
  -- 2. Pair covariance `hfib2`:
  have hfib2 : ∀ i j : Fin 4, i ≠ j →
      |iterCondCov2 G s aSeq β₀ (cube4 M) r (F i) (F j) V| ≤ 4 * ε_pyr ^ 2 := by
    intro i j hij
    let idx2 : Fin 2 → Fin 4 := ![i, j]
    have hsep2 : ∀ a b : Fin 2, a ≠ b →
        R + R + 3 ≤ torusInfDist M (z (idx2 a)) (z (idx2 b)) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · have h := hsep i j hij; dsimp [idx2, z] at *; omega
      · have h := hsep j i hij.symm; dsimp [idx2, z] at *; omega
      · exact absurd rfl hab
    have h2 := iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ (k := 2)
      (fun a ↦ z (idx2 a)) (fun _ ↦ R) hsep2
      (fun a ↦ F (idx2 a)) (fun a ↦ hF_cont (idx2 a)) (fun a ↦ hF_pyr_loc (idx2 a)) V
    simp only [Fin.prod_univ_two, idx2, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    have hcov_eq : iterCondCov2 G s aSeq β₀ (cube4 M) r (F i) (F j) V =
        iterTrajExpect G s aSeq β₀ (cube4 M) r V
          (fun ω ↦ (g i ω - μ i) * (g j ω - μ j)) := by
      have hexp : (fun ω ↦ (g i ω - μ i) * (g j ω - μ j)) =
          fun ω ↦ (g i ω * g j ω - μ i * g j ω) - (μ j * g i ω - μ i * μ j) := by
        funext ω; ring
      have hc1 : Continuous (fun ω ↦ g i ω * g j ω) := (hg_cont i).mul (hg_cont j)
      have hc2 : Continuous (fun ω ↦ μ i * g j ω) := continuous_const.mul (hg_cont j)
      have hc3 : Continuous (fun ω ↦ μ j * g i ω) := continuous_const.mul (hg_cont i)
      have hc4 : Continuous (fun _ : TrajLink4D (cube4 M) r → G ↦ μ i * μ j) := continuous_const
      have hc12 : Continuous (fun ω ↦ g i ω * g j ω - μ i * g j ω) := hc1.sub hc2
      have hc34 : Continuous (fun ω ↦ μ j * g i ω - μ i * μ j) := hc3.sub hc4
      rw [hexp,
        iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) r V hc12 hc34,
        iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) r V hc1 hc2,
        iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) r V hc3 hc4,
        iterTrajExpect_const_mul, iterTrajExpect_const_mul,
        iterTrajExpect_const G hs aSeq β₀ (cube4 M) r V,
        ← hμ_eq i, ← hμ_eq j]
      unfold iterCondCov2
      change iterCondExpect G s aSeq β₀ (cube4 M) r (fun U ↦ F i U * F j U) V - μ i * μ j = _
      rw [h2]
      dsimp only [g]
      ring
    rw [hcov_eq]
    refine abs_iterTrajExpect_le G hs aSeq β₀ (cube4 M) r V
      (Ψ := fun ω ↦ (g i ω - μ i) * (g j ω - μ j))
      (((hg_cont i).sub continuous_const).mul ((hg_cont j).sub continuous_const)) fun ω ↦ ?_
    rw [abs_mul]
    calc |g i ω - μ i| * |g j ω - μ j|
        ≤ (2 * ε_pyr) * (2 * ε_pyr) :=
          mul_le_mul (hg_sub_μ i ω) (hg_sub_μ j ω) (abs_nonneg _) (by positivity)
      _ = 4 * ε_pyr ^ 2 := by ring
  -- 3. Four-point factorization defect `hfib4`:
  have hfib4 : |iterCondProdDefect4 G s aSeq β₀ (cube4 M) r F V| ≤
      8 * (B_loc + ε_pyr) ^ 3 * ε_pyr := by
    have hsep4 : ∀ i j : Fin 4, i ≠ j → R + R + 3 ≤ torusInfDist M (z i) (z j) := by
      intro i j hij; have h := hsep i j hij; dsimp only [z]; omega
    have h4 := iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ (k := 4)
      z (fun _ ↦ R) hsep4 F hF_cont hF_pyr_loc V
    unfold iterCondProdDefect4
    change |iterCondExpect G s aSeq β₀ (cube4 M) r (fun U ↦ ∏ i : Fin 4, F i U) V -
        ∏ i : Fin 4, μ i| ≤ _
    have hp4_cont : Continuous (fun ω ↦ ∏ i : Fin 4, g i ω) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hg_cont i
    have hc4_cont : Continuous (fun _ : TrajLink4D (cube4 M) r → G ↦ ∏ i : Fin 4, μ i) :=
      continuous_const
    rw [h4, ← iterTrajExpect_const G hs aSeq β₀ (cube4 M) r V (∏ i : Fin 4, μ i),
      ← iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) r V hp4_cont hc4_cont]
    refine abs_iterTrajExpect_le G hs aSeq β₀ (cube4 M) r V
      (Ψ := fun ω ↦ (∏ i : Fin 4, g i ω) - (∏ i : Fin 4, μ i))
      (hp4_cont.sub hc4_cont) fun ω ↦ ?_
    have htel : (∏ i : Fin 4, g i ω) - (∏ i : Fin 4, μ i) =
        (g 0 ω - μ 0) * (g 1 ω * g 2 ω * g 3 ω) +
          μ 0 * (g 1 ω - μ 1) * (g 2 ω * g 3 ω) +
          (μ 0 * μ 1) * (g 2 ω - μ 2) * g 3 ω +
          (μ 0 * μ 1 * μ 2) * (g 3 ω - μ 3) := by
      simp only [Fin.prod_univ_four]; ring
    rw [htel]
    set S := B_loc + ε_pyr
    have hS_nn : 0 ≤ S := add_nonneg hB_nn hε_nn
    have p3 : ∀ x y w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ w →
        x ≤ S → y ≤ S → w ≤ S → x * y * w ≤ S ^ 3 := by
      intro x y w hx hy hw h1 h2 h3
      calc x * y * w ≤ S * S * S :=
            mul_le_mul (mul_le_mul h1 h2 hy hS_nn) h3 hw (mul_nonneg hS_nn hS_nn)
        _ = S ^ 3 := by ring
    have t1 := abs_add_le
      ((g 0 ω - μ 0) * (g 1 ω * g 2 ω * g 3 ω) +
        μ 0 * (g 1 ω - μ 1) * (g 2 ω * g 3 ω) +
        (μ 0 * μ 1) * (g 2 ω - μ 2) * g 3 ω)
      ((μ 0 * μ 1 * μ 2) * (g 3 ω - μ 3))
    have t2 := abs_add_le
      ((g 0 ω - μ 0) * (g 1 ω * g 2 ω * g 3 ω) +
        μ 0 * (g 1 ω - μ 1) * (g 2 ω * g 3 ω))
      ((μ 0 * μ 1) * (g 2 ω - μ 2) * g 3 ω)
    have t3 := abs_add_le
      ((g 0 ω - μ 0) * (g 1 ω * g 2 ω * g 3 ω))
      (μ 0 * (g 1 ω - μ 1) * (g 2 ω * g 3 ω))
    simp only [abs_mul] at t1 t2 t3
    have s1 : |g 0 ω - μ 0| * (|g 1 ω| * |g 2 ω| * |g 3 ω|) ≤ (2 * ε_pyr) * S ^ 3 :=
      mul_le_mul (hg_sub_μ 0 ω)
        (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
          (hg_bdd 1 ω) (hg_bdd 2 ω) (hg_bdd 3 ω))
        (by positivity) (by positivity)
    have s2 : |μ 0| * |g 1 ω - μ 1| * (|g 2 ω| * |g 3 ω|) ≤ (2 * ε_pyr) * S ^ 3 := by
      calc |μ 0| * |g 1 ω - μ 1| * (|g 2 ω| * |g 3 ω|)
          = |g 1 ω - μ 1| * (|μ 0| * |g 2 ω| * |g 3 ω|) := by ring
        _ ≤ (2 * ε_pyr) * S ^ 3 := mul_le_mul (hg_sub_μ 1 ω)
            (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
              (hμ_bdd 0) (hg_bdd 2 ω) (hg_bdd 3 ω))
            (by positivity) (by positivity)
    have s3 : (|μ 0| * |μ 1|) * |g 2 ω - μ 2| * |g 3 ω| ≤ (2 * ε_pyr) * S ^ 3 := by
      calc (|μ 0| * |μ 1|) * |g 2 ω - μ 2| * |g 3 ω|
          = |g 2 ω - μ 2| * (|μ 0| * |μ 1| * |g 3 ω|) := by ring
        _ ≤ (2 * ε_pyr) * S ^ 3 := mul_le_mul (hg_sub_μ 2 ω)
            (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
              (hμ_bdd 0) (hμ_bdd 1) (hg_bdd 3 ω))
            (by positivity) (by positivity)
    have s4 : (|μ 0| * |μ 1| * |μ 2|) * |g 3 ω - μ 3| ≤ (2 * ε_pyr) * S ^ 3 := by
      calc (|μ 0| * |μ 1| * |μ 2|) * |g 3 ω - μ 3|
          = |g 3 ω - μ 3| * (|μ 0| * |μ 1| * |μ 2|) := by ring
        _ ≤ (2 * ε_pyr) * S ^ 3 := mul_le_mul (hg_sub_μ 3 ω)
            (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
              (hμ_bdd 0) (hμ_bdd 1) (hμ_bdd 2))
            (by positivity) (by positivity)
    linarith
  exact ⟨htail, hfib2, hfib4⟩


/-! ## Part 6 (`UCFC2b`): Exact Dyadic Cell-Index Quotient & Coarse Separation of
`uvPlanarSquareQuadruple4D` -/

private lemma zmod_intCast_val_div_two_eq {M : ℕ} [NeZero M] (z : ℤ) :
    (((z : ZMod (2 * M)).val / 2 : ℕ) : ZMod M) = ((z / 2 : ℤ) : ZMod M) := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero (2 * M) := ⟨by omega⟩
  let m2 : ℤ := ((2 * M : ℕ) : ℤ)
  have hm2_pos : 0 < m2 := by dsimp only [m2]; exact_mod_cast (show 0 < 2 * M by omega)
  let rem : ℤ := z % m2
  let q : ℤ := z / m2
  have hr_nn : 0 ≤ rem := Int.emod_nonneg z hm2_pos.ne'
  have hr_lt : rem < m2 := Int.emod_lt_of_pos z hm2_pos
  let n : ℕ := rem.toNat
  have hn_eq : (n : ℤ) = rem := Int.toNat_of_nonneg hr_nn
  have hn_lt : n < 2 * M := by
    have h1 : (n : ℤ) < ((2 * M : ℕ) : ℤ) := by rw [hn_eq]; exact hr_lt
    exact Nat.cast_lt.mp h1
  have hz_eq : z = (n : ℤ) + ((2 * M : ℕ) : ℤ) * q := by
    have hdiv : m2 * q + rem = z := Int.mul_ediv_add_emod z m2
    rw [hn_eq]
    dsimp only [m2] at hdiv
    linarith
  have hz_zmod : (z : ZMod (2 * M)) = (n : ZMod (2 * M)) := by
    rw [hz_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
  have hval : (z : ZMod (2 * M)).val = n := by
    rw [hz_zmod, ZMod.val_natCast_of_lt hn_lt]
  have hz_two : z = (n : ℤ) + (2 : ℤ) * ((M : ℤ) * q) := by
    rw [hz_eq]; push_cast; ring
  have hdiv : z / 2 = ((n / 2 : ℕ) : ℤ) + (M : ℤ) * q := by
    rw [hz_two, Int.add_mul_ediv_left (n : ℤ) ((M : ℤ) * q) (by decide : (2 : ℤ) ≠ 0)]
    have hn_div : (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
    rw [hn_div]
  rw [hval, hdiv, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero]

private lemma floor_div_two_eq {u a : ℝ} (_ha : 0 < a) :
    ⌊u / a⌋ / 2 = ⌊u / (2 * a)⌋ := by
  symm
  rw [Int.floor_eq_iff]
  set m : ℤ := ⌊u / a⌋
  set q : ℤ := m / 2
  set rem : ℤ := m % 2
  have hm_eq : m = 2 * q + rem := (Int.mul_ediv_add_emod m 2).symm
  have hr_nn : 0 ≤ rem := Int.emod_nonneg m (by decide)
  have hr_lt : rem < 2 := Int.emod_lt_of_pos m (by decide)
  have hr_le1 : rem ≤ 1 := by omega
  have hm_r : (m : ℝ) = 2 * (q : ℝ) + (rem : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hm_eq
    push_cast at h
    exact h
  have hr_nn_r : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hr_nn
  have hr_le1_r : (rem : ℝ) ≤ 1 := by exact_mod_cast hr_le1
  have hfl_le : (m : ℝ) ≤ u / a := Int.floor_le (u / a)
  have hfl_lt : u / a < (m : ℝ) + 1 := Int.lt_floor_add_one (u / a)
  have hdiv2 : u / (2 * a) = (u / a) / 2 := by ring
  rw [hdiv2]
  constructor <;> linarith

lemma halfSite4D_idxSite_cellIdx_eq {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 < a) (k : ℕ) (x : SpacetimeN k) (i : Fin k) :
    halfSite4D (idxSite (fun μ ↦ 2 * Nc μ) (cellIdx a k x i)) =
      idxSite Nc (cellIdx (2 * a) k x i) := by
  funext μ
  unfold halfSite4D idxSite cellIdx
  rw [zmod_intCast_val_div_two_eq, floor_div_two_eq ha]

/-- **Exact `r`-Step Coarse Projection of `idxSite ∘ cellIdx` (`coarseProjSite_idxSite_cellIdx_eq`,
    zero `Prop` binders beyond `0 < a`):**
    Projecting a fine-lattice cell site `idxSite (scaleBox4D r Nc) (cellIdx a k x i)` down `r`
    dyadic steps via `coarseProjSite r` equals the coarse-lattice cell site
    `idxSite Nc (cellIdx (2^r * a) k x i)` identically! -/
theorem coarseProjSite_idxSite_cellIdx_eq :
    ∀ (r : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {a : ℝ} (_ha : 0 < a)
      (k : ℕ) (x : SpacetimeN k) (i : Fin k),
      coarseProjSite r (idxSite (scaleBox4D r Nc) (cellIdx a k x i)) =
        idxSite Nc (cellIdx ((2 : ℝ) ^ r * a) k x i)
  | 0, Nc, _, a, _, k, x, i => by simp [coarseProjSite]
  | r + 1, Nc, _, a, ha, k, x, i => by
    unfold coarseProjSite
    change coarseProjSite r (halfSite4D (idxSite (fun μ ↦ 2 * scaleBox4D r Nc μ)
      (cellIdx a k x i))) = _
    rw [halfSite4D_idxSite_cellIdx_eq ha k x i,
      coarseProjSite_idxSite_cellIdx_eq r Nc (mul_pos zero_lt_two ha) k x i]
    have hpow : (2 : ℝ) ^ r * (2 * a) = (2 : ℝ) ^ (r + 1) * a := by
      rw [pow_succ']; ring
    rw [hpow]

private lemma int_sep_nowrap_imp_torusCoordDist_ge
    {M L : ℕ} [NeZero M] (hL_pos : 1 ≤ L) {a b : ℤ}
    (hsep : (L : ℤ) ≤ |a - b|)
    (hnowrap : |a - b| + (L : ℤ) ≤ (M : ℤ)) :
    L ≤ torusCoordDist M (a : ZMod M) (b : ZMod M) := by
  let d : ℕ := (a - b).natAbs
  have hd_cast : (d : ℤ) = |a - b| := Int.natCast_natAbs (a - b)
  have hd_ge_L : L ≤ d := by omega
  have hd_pos : 1 ≤ d := le_trans hL_pos hd_ge_L
  have hd_lt_M : d < M := by omega
  have hMd_ge_L : L ≤ M - d := by omega
  have hMd_lt_M : M - d < M := by omega
  have hcase : ∀ u v : ℤ, u - v = (d : ℤ) →
      L ≤ torusCoordDist M (u : ZMod M) (v : ZMod M) := by
    intro u v huv
    have hsub1 : (u : ZMod M) - (v : ZMod M) = (d : ZMod M) := by
      rw [← Int.cast_sub, huv, Int.cast_natCast]
    have hsub2 : (v : ZMod M) - (u : ZMod M) = ((M - d : ℕ) : ZMod M) := by
      have hsum0 : ((M - d : ℕ) : ZMod M) + (d : ZMod M) = 0 := by
        rw [← Nat.cast_add, show M - d + d = M by omega, ZMod.natCast_self]
      calc (v : ZMod M) - (u : ZMod M)
          = -((u : ZMod M) - (v : ZMod M)) := by abel
        _ = -(d : ZMod M) + (((M - d : ℕ) : ZMod M) + (d : ZMod M)) := by
            rw [hsub1, hsum0, add_zero]
        _ = ((M - d : ℕ) : ZMod M) := by abel
    unfold torusCoordDist
    rw [hsub1, hsub2, ZMod.val_natCast_of_lt hd_lt_M, ZMod.val_natCast_of_lt hMd_lt_M]
    exact le_min hd_ge_L hMd_ge_L
  rcases Int.natAbs_eq (a - b) with hp | hn
  · exact hcase a b hp
  · rw [torusCoordDist_symm M]
    exact hcase b a (by omega)

/-- **UCFC2b (`uvPlanarSquare_coarseProjSite_sep` — Unconditional Coarse-Octave Separation):**
    Whenever `80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁` (e.g. `s₁ ≥ s₀ + 8` and
    `2 * R + 3 ≤ 2 ^ (s₁ - s₀ - 7) * M₁`), for every `m ≥ s₁`, every infrared doubling sequence
    `K : ℕ → ℕ`, and every `x` in the support of `uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀`, the
    `(m - s₁)`-step coarse projections of the four bare cell sites on `uvCoarseSide M₁ K s₁ m`
    coincide with the `s₁`-spacing cell sites and have pairwise periodic `ℓ^∞` separation
    `≥ 2 * R + 3` uniformly across all `m ≥ s₁`! -/
theorem uvPlanarSquare_coarseProjSite_sep
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (s₀ s₁ R : ℕ)
    (hscale : 80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁)
    {m : ℕ} (hsm : s₁ ≤ m)
    {x : SpacetimeN 4}
    (hx : ∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) :
    have : NeZero (uvCoarseSide M₁ K s₁ m) :=
      ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
    let M_c := uvCoarseSide M₁ K s₁ m
    let Nc := cube4 M_c
    let r := m - s₁
    let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
      fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
    (∀ i : Fin 4,
      coarseProjSite r (σ_x i) =
        idxSite Nc (cellIdx (twoLoopSpacing ℓ_conf M₁ s₁) 4 x i)) ∧
    ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M_c (coarseProjSite r (σ_x i)) (coarseProjSite r (σ_x j)) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hMc_pos : 0 < uvCoarseSide M₁ K s₁ m :=
    twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁
  have : NeZero (uvCoarseSide M₁ K s₁ m) := ⟨hMc_pos.ne'⟩
  set M_c := uvCoarseSide M₁ K s₁ m
  set Nc := cube4 M_c
  set r := m - s₁
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set a_c := twoLoopSpacing ℓ_conf M₁ s₁
  set σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
    fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx a_m 4 x i)
  have ha_m_pos : 0 < a_m := (twoLoopSpacing_properties hℓ hM₁_pos).1 m
  have ha_c_pos : 0 < a_c := (twoLoopSpacing_properties hℓ hM₁_pos).1 s₁
  have hsp : (2 : ℝ) ^ r * a_m = a_c :=
    (uvOctave_dyadic_box_and_scale_split su2IsCompactConnectedSimpleLieGroup
      hℓ K s₀ s₁ m hsm).2.2.1
  have hproj_eq : ∀ i : Fin 4,
      coarseProjSite r (σ_x i) = idxSite Nc (cellIdx a_c 4 x i) := fun i ↦ by
    dsimp only [σ_x]
    rw [coarseProjSite_idxSite_cellIdx_eq r Nc ha_m_pos 4 x i, hsp]
  refine ⟨hproj_eq, fun i j hij ↦ ?_⟩
  rw [hproj_eq i, hproj_eq j]
  set T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
  set r_uv := uvOctaveScale ℓ_conf s₀
  have hr_uv_pos : 0 < r_uv := by dsimp only [r_uv, uvOctaveScale]; positivity
  have hr₀_pos : 0 < r_uv / 20 := by positivity
  have hρ_pos : 0 < r_uv / 5120 := by positivity
  have hρ_le : r_uv / 5120 ≤ (r_uv / 20) / 8 := by linarith
  have hp := planarSquareBumpQuadruple4D_props hr₀_pos hρ_pos hρ_le
  have hδ_eq : T₀.δ = r_uv / 40 := by
    change (planarSquareBumpQuadruple4D (r_uv / 20) (r_uv / 5120) _ _ _).δ = r_uv / 40
    rw [hp.1]; ring
  have hR_eq : T₀.R = (3 / 20 : ℝ) * r_uv := by
    change (planarSquareBumpQuadruple4D (r_uv / 20) (r_uv / 5120) _ _ _).R = (3 / 20 : ℝ) * r_uv
    rw [hp.2.1]; ring
  have hx_sh : x ∈ offDiagShell4D 4 T₀.δ := fun a b hab ↦
    T₀.hf_sep a b hab (x a) (x b) (hx a) (hx b)
  have hx_bl : x ∈ ballN 4 T₀.R := fun a ↦ T₀.hf_bdd a (x a) (hx a)
  have hscale_r : (80 : ℝ) * (2 * (R : ℝ) + 3) * (2 : ℝ) ^ s₀ ≤
      (2 : ℝ) ^ s₁ * (M₁ : ℝ) := by exact_mod_cast hscale
  have hsep_ac : 2 * (2 * ((R + 1 : ℕ) : ℝ) + 1) * a_c ≤ T₀.δ := by
    rw [hδ_eq]
    dsimp only [a_c, twoLoopSpacing, dyadicConfBase, r_uv, uvOctaveScale]
    push_cast
    have h2s₀ : (0 : ℝ) < (2 : ℝ) ^ s₀ := by positivity
    have h2s₁M : (0 : ℝ) < (2 : ℝ) ^ s₁ * (M₁ : ℝ) := by positivity
    rw [inv_pow]
    have h1 : 2 * (2 * ((R : ℝ) + 1) + 1) * (ℓ_conf / ((2 : ℝ) ^ s₁ * (M₁ : ℝ))) =
        (2 * (2 * (R : ℝ) + 3) * ℓ_conf) / ((2 : ℝ) ^ s₁ * (M₁ : ℝ)) := by ring
    have h2 : ((2 : ℝ) ^ s₀)⁻¹ * ℓ_conf / 40 = ℓ_conf / (40 * (2 : ℝ) ^ s₀) := by
      field_simp [h2s₀.ne']
    rw [h1, h2, div_le_div_iff₀ h2s₁M (by positivity)]
    nlinarith [hℓ]
  have hMc_ac : 2 * ℓ_conf ≤ (M_c : ℝ) * a_c := by
    have hprod_eq : (M_c : ℝ) * a_c = 2 * (2 : ℝ) ^ (K m) * ℓ_conf := by
      dsimp only [M_c, uvCoarseSide, twoLoopTorusSide, a_c, twoLoopSpacing, dyadicConfBase]
      push_cast
      have h2s₁M : (2 : ℝ) ^ s₁ * (M₁ : ℝ) ≠ 0 := by positivity
      field_simp [h2s₁M]
    have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K m) := one_le_pow₀ (by norm_num)
    rw [hprod_eq]
    nlinarith
  have hr_uv_le : r_uv ≤ ℓ_conf := by
    dsimp only [r_uv, uvOctaveScale]
    have hinv_le1 : ((2 : ℝ)⁻¹) ^ s₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hbox_ac : 2 * T₀.R + T₀.δ ≤ (M_c : ℝ) * a_c := by
    rw [hR_eq, hδ_eq]
    linarith
  have hdisj := siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D
    (r_loc := R + 1) ha_c_pos T₀.hR.le hsep_ac hbox_ac ⟨hx_sh, hx_bl⟩
  obtain ⟨μ, hμ_sep⟩ := hdisj.2.1 i j hij
  have hnowrap_μ := hdisj.1 i j μ
  have hL_pos : 1 ≤ 2 * R + 3 := by omega
  have hsep_z : ((2 * R + 3 : ℕ) : ℤ) ≤ |cellIdx a_c 4 x i μ - cellIdx a_c 4 x j μ| := by
    push_cast; omega
  have hnow_z : |cellIdx a_c 4 x i μ - cellIdx a_c 4 x j μ| + ((2 * R + 3 : ℕ) : ℤ) ≤
      (M_c : ℤ) := by
    push_cast; omega
  have hcoord := int_sep_nowrap_imp_torusCoordDist_ge (M := M_c) hL_pos hsep_z hnow_z
  exact hcoord.trans
    (Finset.le_sup (f := fun ν : Fin 4 ↦
      torusCoordDist M_c (idxSite Nc (cellIdx a_c 4 x i) ν) (idxSite Nc (cellIdx a_c 4 x j) ν))
      (Finset.mem_univ μ))

/-! ## Part 7 (`UCFC3`): Intrinsic `(G_sc, L_sc, F_sc)` `faithfulTwoLoopBetaSchedule`
`hUrsell4_lb` Weld (Zero Auxiliary `(G, L)`) -/

/-- Explicit error polynomial in `(B_loc, ε_pyr)` produced by substituting `htail = ε_pyr`,
    `hfib2 = 4 * ε_pyr ^ 2`, and `hfib4 = 8 * (B_loc + ε_pyr) ^ 3 * ε_pyr` (`UCFC2a`) into
    `connSiteCumulant4_iterStapled_local_transfer_le`. -/
def pyrTransferErrPoly (B_loc ε_pyr : ℝ) : ℝ :=
  12 * (B_loc + ε_pyr) ^ 3 * ε_pyr +
    6 * (B_loc + ε_pyr) ^ 2 * (2 * B_loc * ε_pyr + ε_pyr ^ 2) +
    3 * (8 * (B_loc + ε_pyr) ^ 2 * ε_pyr ^ 2 + 16 * ε_pyr ^ 4)

/-- Linear vanishing envelope of `pyrTransferErrPoly`: `pyrTransferErrPoly B_loc 0 = 0`, and for
    `0 ≤ B_loc` and `0 ≤ ε_pyr ≤ 1`, `pyrTransferErrPoly B_loc ε_pyr ≤
    102 * (B_loc + 1) ^ 3 * ε_pyr`. -/
theorem pyrTransferErrPoly_zero_and_le_linear {B_loc ε_pyr : ℝ}
    (hB : 0 ≤ B_loc) (hε₀ : 0 ≤ ε_pyr) (hε₁ : ε_pyr ≤ 1) :
    pyrTransferErrPoly B_loc 0 = 0 ∧
    pyrTransferErrPoly B_loc ε_pyr ≤ 102 * (B_loc + 1) ^ 3 * ε_pyr := by
  refine ⟨by unfold pyrTransferErrPoly; ring, ?_⟩
  unfold pyrTransferErrPoly
  set S : ℝ := B_loc + 1
  have hS_ge1 : 1 ≤ S := by dsimp only [S]; linarith
  have hS_nn : 0 ≤ S := by linarith
  have hBe_le : B_loc + ε_pyr ≤ S := by dsimp only [S]; linarith
  have hB_le : B_loc ≤ S := by dsimp only [S]; linarith
  have hBe2 : (B_loc + ε_pyr) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hBe_le 2
  have hBe3 : (B_loc + ε_pyr) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by positivity) hBe_le 3
  have hε2 : ε_pyr ^ 2 ≤ ε_pyr := by nlinarith
  have hε4 : ε_pyr ^ 4 ≤ ε_pyr := by
    have h3 : ε_pyr ^ 3 ≤ ε_pyr := by
      calc ε_pyr ^ 3 = ε_pyr ^ 2 * ε_pyr := by ring
        _ ≤ 1 * ε_pyr := mul_le_mul_of_nonneg_right (hε2.trans hε₁) hε₀
        _ = ε_pyr := one_mul _
    calc ε_pyr ^ 4 = ε_pyr ^ 3 * ε_pyr := by ring
      _ ≤ 1 * ε_pyr := mul_le_mul_of_nonneg_right (h3.trans hε₁) hε₀
      _ = ε_pyr := one_mul _
  have hS2_le_S3 : S ^ 2 ≤ S ^ 3 := by
    calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
      _ ≤ S ^ 2 * S := mul_le_mul_of_nonneg_left hS_ge1 (sq_nonneg S)
      _ = S ^ 3 := by ring
  have h1_le_S3 : 1 ≤ S ^ 3 := one_le_pow₀ hS_ge1
  have t1 : 12 * (B_loc + ε_pyr) ^ 3 * ε_pyr ≤ 12 * S ^ 3 * ε_pyr := by
    nlinarith [mul_le_mul_of_nonneg_right hBe3 hε₀]
  have t2 : 6 * (B_loc + ε_pyr) ^ 2 * (2 * B_loc * ε_pyr + ε_pyr ^ 2) ≤ 18 * S ^ 3 * ε_pyr := by
    have hin : 2 * B_loc * ε_pyr + ε_pyr ^ 2 ≤ 3 * S * ε_pyr := by
      have hb : 2 * B_loc * ε_pyr ≤ 2 * S * ε_pyr := by nlinarith
      have he : ε_pyr ^ 2 ≤ S * ε_pyr := hε2.trans (by nlinarith)
      linarith
    have hm := mul_le_mul hBe2 hin (by positivity) (sq_nonneg S)
    nlinarith
  have t3 : 3 * (8 * (B_loc + ε_pyr) ^ 2 * ε_pyr ^ 2 + 16 * ε_pyr ^ 4) ≤ 72 * S ^ 3 * ε_pyr := by
    have p1 : (B_loc + ε_pyr) ^ 2 * ε_pyr ^ 2 ≤ S ^ 3 * ε_pyr := by
      calc (B_loc + ε_pyr) ^ 2 * ε_pyr ^ 2
          ≤ S ^ 2 * ε_pyr := mul_le_mul hBe2 hε2 (sq_nonneg _) (sq_nonneg S)
        _ ≤ S ^ 3 * ε_pyr := mul_le_mul_of_nonneg_right hS2_le_S3 hε₀
    have p2 : ε_pyr ^ 4 ≤ S ^ 3 * ε_pyr :=
      hε4.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_S3 hε₀)
    linarith
  linarith

private lemma connSiteCumulant4_box_eq_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β a : ℝ) {N₁ N₂ : Fin 4 → ℕ} [i₁ : ∀ μ, NeZero (N₁ μ)]
    [i₂ : ∀ μ, NeZero (N₂ μ)] (hN : N₁ = N₂) (x : SpacetimeN 4) :
    connSiteCumulant4 G s β N₁ (plaqCubeCellField s)
        (fun i ↦ idxSite N₁ (cellIdx a 4 x i)) =
      connSiteCumulant4 G s β N₂ (plaqCubeCellField s)
        (fun i ↦ idxSite N₂ (cellIdx a 4 x i)) := by
  subst hN
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

/-- **UCFC3a (`faithful_hUrsell4_lb_of_pyramid_and_coarse_octave`):**
    100% intrinsic `(G_sc, L_sc, F_sc)` `hUrsell4_lb` weld directly on
    `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁` and
    `canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)` with **zero auxiliary quotient group
    `(G, L)`**, **zero `hfib2` hypothesis**, and **zero `hfib4` hypothesis**:
    welds `uvPlanarSquare_coarseProjSite_sep` (`UCFC2b`),
    `pyrCondExpect_discharges_htail_hfib2_hfib4` (`UCFC2a`),
    `faithful_uv_jacobian_prod_enclosure` (`UPSW3a`), and
    `iterStapled_local_transfer_to_faithful_hUrsell4_lb` (`UPSW3c`) to produce the exact `(2B)`
    clause of `Layer2ScalarUVContract` from single-pyramid localization `hpyr` and coarse-octave
    `s₁` box evaluation `hcoarse_s1` alone! -/
theorem faithful_hUrsell4_lb_of_pyramid_and_coarse_octave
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
    (M_loc ε_pyr : ℕ → ℝ)
    (hdesc_pyr : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let B_loc := (65 / 64 : ℝ) * M_loc m
      0 ≤ M_loc m ∧ 0 ≤ ε_pyr m ∧
      g_floor ≤ |g_eff m| ∧
      pyrTransferErrPoly B_loc (ε_pyr m) ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc), |Φ m x i V| ≤ M_loc m) ∧
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc) (ω : TrajLink4D Nc r → G_sc),
          |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m M_c r R
              (coarseProjSite r (σ_x i))
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V ω -
            ζ * Φ m x i V| ≤ ε_pyr m) ∧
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
  let ε_fib2 : ℕ → ℝ := fun m ↦ 4 * (ε_pyr m) ^ 2
  let ε_fib4 : ℕ → ℝ := fun m ↦ 8 * ((65 / 64 : ℝ) * M_loc m + ε_pyr m) ^ 3 * ε_pyr m
  have hdesc_full : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
      let Nc := cube4 (uvCoarseSide M₁ K s₁ m)
      let r := m - s₁
      let β_sc := r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let B_loc := (65 / 64 : ℝ) * M_loc m
      0 ≤ M_loc m ∧ 0 ≤ ε_pyr m ∧ 0 ≤ ε_fib2 m ∧
      g_floor ≤ |g_eff m| ∧
      ε_fib4 m + 4 * (B_loc + ε_pyr m) ^ 3 * ε_pyr m +
          6 * (B_loc + ε_pyr m) ^ 2 * (2 * B_loc * ε_pyr m + (ε_pyr m) ^ 2) +
          3 * (2 * (B_loc + ε_pyr m) ^ 2 * ε_fib2 m + (ε_fib2 m) ^ 2) ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G_sc L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc), |Φ m x i V| ≤ M_loc m) ∧
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc),
          |iterCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V -
            ζ * Φ m x i V| ≤ ε_pyr m) ∧
        (∀ V : Link4D Nc → G_sc,
          |iterCondProdDefect4 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun i U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V| ≤ ε_fib4 m) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ V : Link4D Nc → G_sc,
          |iterCondCov2 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U)
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x j) U) V| ≤ ε_fib2 m) ∧
        |iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r (Φ m x) -
            ymFreeUrsell4 (lieDimOf G_sc L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G_sc L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
    filter_upwards [Filter.eventually_ge_atTop s₁, hdesc_pyr] with m hsm hm
    have : NeZero (uvCoarseSide M₁ K s₁ m) :=
      ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
    obtain ⟨hM_nn, hε_nn, hgm, hpoly_le, hxm⟩ := hm
    have hζ_enc := faithful_uv_jacobian_prod_enclosure L_sc F_sc hβ_sc₁ hδ_sc₁_lo hC_Z
      hs₁_pos hs₁_large (m - s₁) (ε_jac m) (hε_jac m)
    have hζ_nn : 0 ≤ ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j) :=
      le_trans (by norm_num) hζ_enc.1
    have hζ_hi : (∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)) ≤ 65 / 64 := hζ_enc.2.1
    have hpoly_eq : ε_fib4 m +
          4 * ((65 / 64 : ℝ) * M_loc m + ε_pyr m) ^ 3 * ε_pyr m +
          6 * ((65 / 64 : ℝ) * M_loc m + ε_pyr m) ^ 2 *
            (2 * ((65 / 64 : ℝ) * M_loc m) * ε_pyr m + (ε_pyr m) ^ 2) +
          3 * (2 * ((65 / 64 : ℝ) * M_loc m + ε_pyr m) ^ 2 * ε_fib2 m + (ε_fib2 m) ^ 2) =
        pyrTransferErrPoly ((65 / 64 : ℝ) * M_loc m) (ε_pyr m) := by
      dsimp only [ε_fib2, ε_fib4, pyrTransferErrPoly]; ring
    refine ⟨hM_nn, hε_nn, by dsimp [ε_fib2]; positivity, hgm, ?_, fun x hx ↦ ?_⟩
    · rw [hpoly_eq]; exact hpoly_le
    · obtain ⟨hloc_x, hpyr_x, hcoarse_x⟩ := hxm x hx
      have hsep_x := (uvPlanarSquare_coarseProjSite_sep (M₁ := M₁) hℓ K s₀ s₁ R hscale hsm hx).2
      set M_c := uvCoarseSide M₁ K s₁ m
      set Nc := cube4 M_c
      set r := m - s₁
      set β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      set ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      set σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
        fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
      set FZ : Fin 4 → (Link4D (scaleBox4D r Nc) → G_sc) → ℝ :=
        fun i U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
          (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U
      have hFZ_cont : ∀ i : Fin 4, Continuous (FZ i) := fun i ↦
        continuous_const.mul ((continuous_plaqCubeCellField hs_sc (σ_x i)).sub continuous_const)
      have hFZ_loc1 : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r Nc) → G_sc),
          (∀ e : Link4D (scaleBox4D r Nc),
            SiteNear4D (scaleBox4D r Nc) 1 (σ_x i) e.1 → U₁ e = U₂ e) →
          FZ i U₁ = FZ i U₂ := fun i U₁ U₂ hU ↦ by
        dsimp only [FZ]
        unfold centred
        rw [plaqCubeCellField_local F_sc.wilsonPlaq (σ_x i) U₁ U₂ hU]
      have hψ_bdd : ∀ (V : Link4D Nc → G_sc) (i : Fin 4),
          |ζ * Φ m x i V| ≤ (65 / 64 : ℝ) * M_loc m := fun V i ↦ by
        rw [abs_mul, abs_of_nonneg hζ_nn]
        exact mul_le_mul hζ_hi (hloc_x i V) (abs_nonneg _) (by norm_num)
      have hall_V : ∀ V : Link4D Nc → G_sc,
          (∀ i : Fin 4,
            |iterCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r (FZ i) V -
              ζ * Φ m x i V| ≤ ε_pyr m) ∧
          (∀ i j : Fin 4, i ≠ j →
            |iterCondCov2 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r (FZ i) (FZ j) V| ≤ ε_fib2 m) ∧
          |iterCondProdDefect4 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r FZ V| ≤ ε_fib4 m :=
        fun V ↦ pyrCondExpect_discharges_htail_hfib2_hfib4 G_sc hs_sc (aSeq m) β_m hR σ_x
          hsep_x FZ hFZ_cont hFZ_loc1 (fun i V' ↦ ζ * Φ m x i V')
          (mul_nonneg (by norm_num) hM_nn) hε_nn V (hψ_bdd V) (fun i ω ↦ hpyr_x i V ω)
      rw [hsched_eq m]
      exact ⟨hloc_x, fun i V ↦ (hall_V V).1 i, fun V ↦ (hall_V V).2.2,
        fun i j hij V ↦ (hall_V V).2.1 i j hij, hcoarse_x⟩
  -- Use `faithful_planar_square_uv_box_cumulant_asymptotic` directly to keep `T₀` concrete!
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
    filter_upwards [Filter.eventually_ge_atTop s₁, hdesc_full] with m hsm hm
    have : NeZero (uvCoarseSide M₁ K s₁ m) :=
      ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
    have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    obtain ⟨hM_nn, hεt_nn, hεf2_nn, hgm, herr_le, hxm⟩ := hm
    refine ⟨hgm, fun x hx ↦ ?_⟩
    obtain ⟨hloc_x, htail_x, hfib4_x, hfib2_x, hcoarse_x⟩ := hxm x hx
    set Nc := cube4 (uvCoarseSide M₁ K s₁ m)
    set r := m - s₁
    set β_sc := r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c m
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    set ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
    have hζ_enc := uv_jacobian_prod_enclosure L_sc hβc hδ_lo (div_nonneg hC_Z (sq_nonneg r_K))
      hs₁_pos hs₁_c r (ε_jac m) (hε_c m)
    have hζ_nn : 0 ≤ ζ := le_trans (by norm_num) hζ_enc.1
    have hζ_hi : ζ ≤ 65 / 64 := hζ_enc.2.1
    have hbox_eq : scaleBox4D r Nc = cube4 (twoLoopTorusSide M₁ K m) :=
      (uvOctave_dyadic_box_and_scale_split L_sc hℓ K s₀ s₁ m hsm).2.1
    have hconn_eq : connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
          (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField F_sc.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) =
        connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
          (scaleBox4D r Nc) (plaqCubeCellField F_sc.wilsonPlaq)
          (fun i ↦ idxSite (scaleBox4D r Nc)
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) :=
      connSiteCumulant4_box_eq_congr F_sc.wilsonPlaq β_sc (twoLoopSpacing ℓ_conf M₁ m)
        hbox_eq.symm x
    have hloc_ζ : ∀ (i : Fin 4) (V : Link4D Nc → G_sc),
        |ζ * Φ m x i V| ≤ (65 / 64 : ℝ) * M_loc m := fun i V ↦ by
      rw [abs_mul, abs_of_nonneg hζ_nn]
      exact mul_le_mul hζ_hi (hloc_x i V) (abs_nonneg _) (by norm_num)
    have htr := connSiteCumulant4_iterStapled_local_transfer_le G_sc hs_sc (aSeq m) β_sc Z_m
      Nc r (fun y ↦ continuous_plaqCubeCellField hs_sc y)
      (fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i))
      (Φ := fun i V ↦ ζ * Φ m x i V)
      (fun i ↦ continuous_const.mul (hΦ_cont m x i))
      (mul_nonneg (by norm_num) hM_nn) hεt_nn hεf2_nn
      hloc_ζ htail_x hfib4_x hfib2_x
    rw [iterCoarseCumulant4_smul] at htr
    refine ⟨?_, hcoarse_x⟩
    rw [hconn_eq]
    exact htr.trans herr_le
  have hasymp := faithful_planar_square_uv_box_cumulant_asymptotic (M₀ := M₁)
    F_sc L_sc hℓ hβc hδ_lo K s₀ hs₁_pos (div_nonneg hC_Z (sq_nonneg r_K)) hs₁_c
    ε_jac hε_c hg_floor g_eff U_coarse htrans
  have hsched_fun : (fun j ↦ r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c j) =
      faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ := funext hsched_eq
  rw [hsched_fun] at hasymp
  exact ⟨_, hasymp.1, hasymp.2.2⟩

/-- **UCFC3b (`faithful_layer2_full_bundle_of_uv_and_pyramid`):**
    Complete intrinsic Layer-2A + Layer-2B scalar UV bundle on
    `(L_sc : IsCompactConnectedSimpleLieGroup G_sc)` and `(F_sc : FaithfulGaugeCarrier G_sc d_sc)`
    along `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁`: welds `USAA4a`
    (`faithful_layer2A_bundle_of_three_uv_inputs`) with `UCFC3a`
    (`faithful_hUrsell4_lb_of_pyramid_and_coarse_octave`), delivering `hoffB_F`, `hrot_F`,
    `hv_floor_F` (`deepUVAfAlignedBump4D`), AND `hUrsell4_F` (`uvPlanarSquareQuadruple4D`) with
    zero `huv_prop`, zero `hfib2`, zero `hfib4`, and zero auxiliary quotient group `(G, L)`. -/
theorem faithful_layer2_full_bundle_of_uv_and_pyramid
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R_a : ℕ,
        1 ≤ R_a → (R_a : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
              (twoLoopTorusSide M₁ K m) R_a
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R_a : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R_a : ℝ))))
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
          β_m (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (s₀_u4 : ℕ) {s₁ R_pyr : ℕ} (hs₁_pos : 1 ≤ s₁) (hR_pyr : 1 ≤ R_pyr)
    (hscale : 80 * (2 * R_pyr + 3) * 2 ^ s₀_u4 ≤ 2 ^ s₁ * M₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ε_jac aSeq : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) → G_sc) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_loc ε_pyr : ℕ → ℝ)
    (hdesc_pyr : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀_u4 / 20
      let B_loc := (65 / 64 : ℝ) * M_loc m
      0 ≤ M_loc m ∧ 0 ≤ ε_pyr m ∧
      g_floor ≤ |g_eff m| ∧
      pyrTransferErrPoly B_loc (ε_pyr m) ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀_u4).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc), |Φ m x i V| ≤ M_loc m) ∧
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc) (ω : TrajLink4D Nc r → G_sc),
          |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m M_c r R_pyr
              (coarseProjSite r (σ_x i))
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V ω -
            ζ * Φ m x i V| ≤ ε_pyr m) ∧
        |iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r (Φ m x) -
            ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let C₀_F := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀_u4
    0 < c_AF_sc ∧
    1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    (∃ (s₀_af : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀_af
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (Z_F m) ^ 2 *
          siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (plaqCubeCellField F_sc.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    ∃ δ4_F : ℝ, 0 < δ4_F ∧
      ∀ᶠ m : ℕ in atTop,
        δ4_F ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            β_sc Z_F m) T₀‖ := by
  have h2A := faithful_layer2A_bundle_of_three_uv_inputs L_sc F_sc hℓ hC_ann huv_pos huv_le1
    hK_top (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hann_uv hsym_ge2 hLat_af
  have h2B := faithful_hUrsell4_lb_of_pyramid_and_coarse_octave L_sc F_sc hℓ hβ_sc₁ hδ_sc₁_lo
    K s₀_u4 hs₁_pos hR_pyr hscale hC_Z hs₁_large ε_jac aSeq hε_jac hg_floor g_eff Φ hΦ_cont
    M_loc ε_pyr hdesc_pyr
  exact ⟨h2A.1, h2A.2.1, h2A.2.2.1, h2A.2.2.2.1, h2A.2.2.2.2, h2B⟩

/-! ## Part 8 (`UCFC4`): Pyramid Collar Oscillation `pyrCollarOsc`, Good Small-Field
Trajectory Event Split, and Coinciding-Center (`torusInfDist = 0`) Tightness Foil -/

/-- Worst-case trajectory boundary-collar oscillation of `pyrCondExpect G s aSeq β₀ M r R z F V`
    at fixed coarse configuration `V : Link4D (cube4 M) → G`. -/
def pyrCollarOsc (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (V : Link4D (cube4 M) → G) : ℝ :=
  sSup (Set.range fun p : (TrajLink4D (cube4 M) r → G) × (TrajLink4D (cube4 M) r → G) ↦
    |pyrCondExpect G s aSeq β₀ M r R z F V p.1 -
      pyrCondExpect G s aSeq β₀ M r R z F V p.2|)

lemma abs_pyrCondExpect_le (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    {B : ℝ} (hB_le : ∀ U, |F U| ≤ B)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    |pyrCondExpect G s aSeq β₀ M r R z F V ω| ≤ B := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  have hZ := pyrCondPartition_pos G hs aSeq β₀ M r R z V ω
  unfold pyrCondExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hpatch : Continuous (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
      patchPyrTraj M r R z u_in ω) :=
    (continuous_patchPyrTraj_pair G M r R z).comp
      ((continuous_const : Continuous fun _ : Subtype (pyrLinkPred M r R z) → G ↦ ω).prodMk
        continuous_id)
  have hw_cont : Continuous (fun u_in ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V).comp hpatch
  have hf_cont : Continuous (fun u_in ↦
      F (trajTopConfig V (patchPyrTraj M r R z u_in ω))) :=
    (hF.comp (continuous_trajTopConfig G V)).comp hpatch
  calc |∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) *
          F (trajTopConfig V (patchPyrTraj M r R z u_in ω)) ∂(pyrLinkHaar G M r R z)|
      ≤ ∫ u_in, ‖iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) *
          F (trajTopConfig V (patchPyrTraj M r R z u_in ω))‖ ∂(pyrLinkHaar G M r R z) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ u_in, iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) * B
          ∂(pyrLinkHaar G M r R z) := by
        refine integral_mono
          ((hw_cont.mul hf_cont).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun u_in ↦ ?_
        have hw_pos :=
          iterTrajBoltzmann_pos G hs aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB_le _) hw_pos.le
    _ = B * pyrCondPartition G s aSeq β₀ M r R z V ω := by
        rw [integral_mul_const, mul_comm]; rfl

/-- **UCFC4a (`pyrCollarOsc_and_goodEvent_deviation_le`):**
    Establishes nonnegativity and global collar-oscillation bounds on
    `pyrCondExpect - iterCondExpect`, PLUS the small-field / large-field trajectory split:
    for any measurable good trajectory set `G_good` on which `pyrCondExpect` varies by at most
    `ε_osc` from `ω` and any raw bound `|F U| ≤ B_raw`,
    `|pyrCondExpect ... V ω - iterCondExpect ... V| ≤ ε_osc + 2 * B_raw * P_V(G_goodᶜ)`! -/
theorem pyrCollarOsc_and_goodEvent_deviation_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F U₁ = F U₂)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    0 ≤ pyrCollarOsc G s aSeq β₀ M r R z F V ∧
    (∀ ω₁ ω₂ : TrajLink4D (cube4 M) r → G,
      |pyrCondExpect G s aSeq β₀ M r R z F V ω₁ -
        pyrCondExpect G s aSeq β₀ M r R z F V ω₂| ≤
        pyrCollarOsc G s aSeq β₀ M r R z F V) ∧
    |pyrCondExpect G s aSeq β₀ M r R z F V ω -
        iterCondExpect G s aSeq β₀ (cube4 M) r F V| ≤
      pyrCollarOsc G s aSeq β₀ M r R z F V ∧
    ∀ (G_good : Set (TrajLink4D (cube4 M) r → G)), MeasurableSet G_good →
      ∀ {B_raw ε_osc : ℝ}, 0 ≤ B_raw → 0 ≤ ε_osc →
        (∀ U, |F U| ≤ B_raw) →
        (∀ ω' ∈ G_good,
          |pyrCondExpect G s aSeq β₀ M r R z F V ω -
            pyrCondExpect G s aSeq β₀ M r R z F V ω'| ≤ ε_osc) →
        |pyrCondExpect G s aSeq β₀ M r R z F V ω -
            iterCondExpect G s aSeq β₀ (cube4 M) r F V| ≤
          ε_osc + 2 * B_raw *
            iterTrajExpect G s aSeq β₀ (cube4 M) r V
              (Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ))) := by
  let g := pyrCondExpect G s aSeq β₀ M r R z F V
  have hg_cont : Continuous g := (continuous_pyrCondExpect G hs aSeq β₀ M r R z hF V).2
  have hdiff_le : ∀ ω₁ ω₂ : TrajLink4D (cube4 M) r → G,
      |g ω₁ - g ω₂| ≤ pyrCollarOsc G s aSeq β₀ M r R z F V := fun ω₁ ω₂ ↦ by
    have hcont_d : Continuous
        (fun p : (TrajLink4D (cube4 M) r → G) × (TrajLink4D (cube4 M) r → G) ↦
          |g p.1 - g p.2|) :=
      ((hg_cont.comp continuous_fst).sub (hg_cont.comp continuous_snd)).abs
    exact le_csSup (isCompact_range hcont_d).bddAbove (Set.mem_range_self (ω₁, ω₂))
  have hosc_nn : 0 ≤ pyrCollarOsc G s aSeq β₀ M r R z F V := by
    have h0 := hdiff_le ω ω
    rwa [sub_self, abs_zero] at h0
  have htower : iterCondExpect G s aSeq β₀ (cube4 M) r F V =
      iterTrajExpect G s aSeq β₀ (cube4 M) r V g := by
    have h1 := iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ (k := 1)
      (fun _ ↦ z) (fun _ ↦ R) (fun a b hab ↦ absurd (Subsingleton.elim a b) hab)
      (fun _ ↦ F) (fun _ ↦ hF) (fun _ ↦ hF_loc) V
    simpa [Fin.prod_univ_one, g] using h1
  have hsub_traj : g ω - iterCondExpect G s aSeq β₀ (cube4 M) r F V =
      iterTrajExpect G s aSeq β₀ (cube4 M) r V (fun ω' ↦ g ω - g ω') := by
    have hc_gω : Continuous (fun _ : TrajLink4D (cube4 M) r → G ↦ g ω) := continuous_const
    rw [htower, iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) r V hc_gω hg_cont,
      iterTrajExpect_const G hs aSeq β₀ (cube4 M) r V (g ω)]
  have hdev_osc : |g ω - iterCondExpect G s aSeq β₀ (cube4 M) r F V| ≤
      pyrCollarOsc G s aSeq β₀ M r R z F V := by
    rw [hsub_traj]
    have hc_sub : Continuous (fun ω' : TrajLink4D (cube4 M) r → G ↦ g ω - g ω') :=
      continuous_const.sub hg_cont
    exact abs_iterTrajExpect_le G hs aSeq β₀ (cube4 M) r V hc_sub (fun ω' ↦ hdiff_le ω ω')
  refine ⟨hosc_nn, hdiff_le, hdev_osc,
    fun G_good hG_meas {B_raw ε_osc} hB_nn hε_nn hF_bdd hgood ↦ ?_⟩
  rw [hsub_traj]
  have : IsProbabilityMeasure (trajHaar4D G (cube4 M) r) := by unfold trajHaar4D; infer_instance
  have hZ := iterTrajExpect_pos_den G hs aSeq β₀ (cube4 M) r V
  have hB_cont := continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V
  have hsub_cont : Continuous (fun ω' ↦ g ω - g ω') := continuous_const.sub hg_cont
  unfold iterTrajExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  set μ := trajHaar4D G (cube4 M) r
  set w := iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V
  have hint_abs : Integrable (fun ω' ↦ w ω' * |g ω - g ω'|) μ :=
    (hB_cont.mul hsub_cont.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_one : Integrable (fun ω' ↦ w ω' * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (fun ω' ↦ w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω') μ := by
    have heq : (fun ω' ↦ w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω') =
        Set.indicator G_goodᶜ (fun ω' ↦ w ω' * (1 : ℝ)) := by
      funext ω'
      by_cases hω' : ω' ∈ G_goodᶜ <;> simp [hω']
    rw [heq]
    exact hint_one.indicator hG_meas.compl
  have hg_le : ∀ ω', |g ω'| ≤ B_raw :=
    fun ω' ↦ abs_pyrCondExpect_le G hs aSeq β₀ M r R z hF hF_bdd V ω'
  have hpt_maj : ∀ ω', ‖w ω' * (g ω - g ω')‖ ≤
      w ω' * ε_osc + (2 * B_raw) * (w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω') := by
    intro ω'
    have hw_pos : 0 < w ω' := iterTrajBoltzmann_pos G hs aSeq β₀ (cube4 M) r V ω'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hmem : ω' ∈ G_good
    · have hc0 : ω' ∉ G_goodᶜ := not_not.mpr hmem
      simp only [Set.indicator_of_notMem hc0, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hgood ω' hmem) hw_pos.le
    · have hc1 : ω' ∈ G_goodᶜ := hmem
      simp only [Set.indicator_of_mem hc1, mul_one]
      have hd2 : |g ω - g ω'| ≤ 2 * B_raw :=
        (abs_sub _ _).trans (by linarith [hg_le ω, hg_le ω'])
      have hm2 : w ω' * |g ω - g ω'| ≤ (2 * B_raw) * w ω' := by
        calc w ω' * |g ω - g ω'| ≤ w ω' * (2 * B_raw) :=
              mul_le_mul_of_nonneg_left hd2 hw_pos.le
          _ = (2 * B_raw) * w ω' := mul_comm _ _
      have hwε_nn : 0 ≤ w ω' * ε_osc := mul_nonneg hw_pos.le hε_nn
      linarith
  have hint_maj : Integrable
      (fun ω' ↦ w ω' * ε_osc +
        (2 * B_raw) * (w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω')) μ :=
    ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).add (hint_ind.const_mul (2 * B_raw))
  calc |∫ ω', w ω' * (g ω - g ω') ∂μ|
      ≤ ∫ ω', ‖w ω' * (g ω - g ω')‖ ∂μ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ ω', (w ω' * ε_osc +
          (2 * B_raw) * (w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω')) ∂μ :=
        integral_mono
          ((hB_cont.mul hsub_cont).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hint_maj hpt_maj
    _ = (ε_osc + 2 * B_raw *
          ((∫ ω', w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω' ∂μ) /
            iterTrajPartition G s aSeq β₀ (cube4 M) r V)) *
          iterTrajPartition G s aSeq β₀ (cube4 M) r V := by
        have hc_wε : Integrable (fun ω' ↦ w ω' * ε_osc) μ := by
          have hc : Continuous (fun ω' ↦ w ω' * ε_osc) := hB_cont.mul continuous_const
          exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hc_ind :
            Integrable (fun ω' ↦ 2 * B_raw * (w ω' * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω')) μ :=
          hint_ind.const_mul (2 * B_raw)
        rw [integral_add hc_wε hc_ind, integral_mul_const, integral_const_mul]
        change iterTrajPartition G s aSeq β₀ (cube4 M) r V * ε_osc +
            2 * B_raw * ∫ ω', w ω' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) ω' ∂μ = _
        field_simp [hZ.ne']

/-- **UCFC4b (`iterCondCov2_coinciding_center_pos_foil` — Separation Tightness Control):**
    Demonstrates that the pairwise coarse separation hypothesis `2 * R + 3 ≤ torusInfDist` in
    `UCFC1` and `UCFC2a` cannot be omitted: when two insertions sit at the same site (`torusInfDist
    = 0`, `1 ≤ r`), any continuous top-level observable `F` taking at least two distinct values
    (`F U₁ ≠ F U₂`) has strictly positive conditional self-covariance
    `0 < iterCondCov2 G s aSeq β₀ (cube4 M) r F F V` at every coarse configuration `V`, refuting
    `iterCondCov2 = 0`! -/
theorem iterCondCov2_coinciding_center_pos_foil
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r : ℕ} [NeZero M] (hr : 1 ≤ r) (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    {U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G} (hne : F U₁ ≠ F U₂)
    (V : Link4D (cube4 M) → G) :
    torusInfDist M z z = 0 ∧
    0 < iterCondCov2 G s aSeq β₀ (cube4 M) r F F V := by
  refine ⟨torusInfDist_self M z, ?_⟩
  rcases r with _ | r'
  · omega
  let μ := iterCondExpect G s aSeq β₀ (cube4 M) (r' + 1) F V
  have hcov_var : iterCondCov2 G s aSeq β₀ (cube4 M) (r' + 1) F F V =
      iterTrajExpect G s aSeq β₀ (cube4 M) (r' + 1) V
        (fun ω ↦ (F (trajTopConfig V ω) - μ) ^ 2) := by
    have hFtop : Continuous (fun ω ↦ F (trajTopConfig V ω)) :=
      hF.comp (continuous_trajTopConfig G V)
    have hc1 : Continuous (fun ω ↦ F (trajTopConfig V ω) * F (trajTopConfig V ω)) :=
      hFtop.mul hFtop
    have hc2 : Continuous (fun ω ↦ 2 * μ * F (trajTopConfig V ω)) :=
      continuous_const.mul hFtop
    have hc3 : Continuous (fun _ : TrajLink4D (cube4 M) (r' + 1) → G ↦ μ ^ 2) :=
      continuous_const
    have hc12 : Continuous (fun ω ↦
        F (trajTopConfig V ω) * F (trajTopConfig V ω) - 2 * μ * F (trajTopConfig V ω)) :=
      hc1.sub hc2
    have hexp : (fun ω ↦ (F (trajTopConfig V ω) - μ) ^ 2) =
        fun ω ↦ (F (trajTopConfig V ω) * F (trajTopConfig V ω) -
          2 * μ * F (trajTopConfig V ω)) - (-(μ ^ 2)) := by
      funext ω; ring
    rw [hexp,
      iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) (r' + 1) V hc12 continuous_const,
      iterTrajExpect_sub_cont G hs aSeq β₀ (cube4 M) (r' + 1) V hc1 hc2,
      iterTrajExpect_const_mul,
      iterTrajExpect_const G hs aSeq β₀ (cube4 M) (r' + 1) V (-(μ ^ 2)),
      iterTrajExpect_top_eq_iterCondExpect G hs aSeq β₀ (cube4 M) (r' + 1)
        (F := fun U ↦ F U * F U) (hF.mul hF) V,
      iterTrajExpect_top_eq_iterCondExpect G hs aSeq β₀ (cube4 M) (r' + 1) hF V]
    unfold iterCondCov2
    dsimp only [μ]
    ring
  rw [hcov_var]
  -- Construct a trajectory `ω₀` whose top level is `U₁` or `U₂` so `F (trajTopConfig V ω₀) ≠ μ`:
  have hex_U : ∃ U₀ : Link4D (scaleBox4D (r' + 1) (cube4 M)) → G, F U₀ ≠ μ := by
    by_cases h1 : F U₁ = μ
    · exact ⟨U₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨U₁, h1⟩
  obtain ⟨U₀, hU₀_ne⟩ := hex_U
  let castLink : ∀ {j : ℕ}, j = r' → Link4D (scaleBox4D (j + 1) (cube4 M)) →
      Link4D (scaleBox4D (r' + 1) (cube4 M))
    | _, rfl, e => e
  let ω₀ : TrajLink4D (cube4 M) (r' + 1) → G := fun q ↦
    if h : q.1.1 = r' then U₀ (castLink h q.2) else 1
  have htop_ω₀ : trajTopConfig V ω₀ = U₀ := by
    funext e
    change ω₀ ⟨⟨r', Nat.lt_succ_self r'⟩, e⟩ = U₀ e
    simp [ω₀, castLink]
  let H : (TrajLink4D (cube4 M) (r' + 1) → G) → ℝ :=
    fun ω ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) (r' + 1) V ω *
      (F (trajTopConfig V ω) - μ) ^ 2
  have hH_cont : Continuous H :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) (r' + 1) V).mul
      (((hF.comp (continuous_trajTopConfig G V)).sub continuous_const).pow 2)
  have hH_nn : ∀ ω, 0 ≤ H ω := fun ω ↦
    mul_nonneg (iterTrajBoltzmann_pos G hs aSeq β₀ (cube4 M) (r' + 1) V ω).le (sq_nonneg _)
  have hH_pos0 : 0 < H ω₀ := by
    dsimp only [H]
    rw [htop_ω₀]
    exact mul_pos (iterTrajBoltzmann_pos G hs aSeq β₀ (cube4 M) (r' + 1) V ω₀)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hU₀_ne))
  -- Use a product cylinder inside `{ω | H ω₀ / 2 < H ω}` to bound the Haar integral from below!
  have hopen : IsOpen {ω | H ω₀ / 2 < H ω} := isOpen_lt continuous_const hH_cont
  have hmem0 : ω₀ ∈ {ω | H ω₀ / 2 < H ω} := by dsimp; linarith
  have hnhds : {ω | H ω₀ / 2 < H ω} ∈ 𝓝 ω₀ := hopen.mem_nhds hmem0
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I_fin, t, ht_nhds, ht_sub⟩ := hnhds
  choose W_open hW_sub hW_open hW_mem using fun q ↦ mem_nhds_iff.mp (ht_nhds q)
  let Cyl : Set (TrajLink4D (cube4 M) (r' + 1) → G) :=
    Set.univ.pi fun q ↦ if q ∈ I_fin then W_open q else Set.univ
  have hCyl_meas : MeasurableSet Cyl :=
    MeasurableSet.univ_pi fun q ↦ by
      by_cases hq : q ∈ I_fin
      · simp only [hq, ↓reduceIte]; exact (hW_open q).measurableSet
      · simp only [hq, ↓reduceIte]; exact MeasurableSet.univ
  have hCyl_sub : Cyl ⊆ {ω | H ω₀ / 2 < H ω} := by
    intro ω hω
    apply ht_sub
    intro q hq
    have hq_fin : q ∈ I_fin := Finset.mem_coe.mp hq
    have h1 : ω q ∈ if q ∈ I_fin then W_open q else Set.univ := hω q (Set.mem_univ q)
    simp only [hq_fin, ↓reduceIte] at h1
    exact hW_sub q h1
  have hCyl_pos : 0 < (trajHaar4D G (cube4 M) (r' + 1)).real Cyl := by
    have : IsProbabilityMeasure (trajHaar4D G (cube4 M) (r' + 1)) := by
      unfold trajHaar4D; infer_instance
    unfold trajHaar4D Measure.real
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun q _ ↦ ?_
    by_cases hq : q ∈ I_fin
    · simp only [hq, ↓reduceIte]
      exact ENNReal.toReal_pos
        ((hW_open q).measure_pos (probHaar G) ⟨ω₀ q, hW_mem q⟩).ne' (measure_ne_top _ _)
    · simp [hq]
  set μ_t := trajHaar4D G (cube4 M) (r' + 1)
  have : IsProbabilityMeasure μ_t := by
    dsimp only [μ_t]; unfold trajHaar4D; infer_instance
  have hZ := iterTrajExpect_pos_den G hs aSeq β₀ (cube4 M) (r' + 1) V
  unfold iterTrajExpect
  refine div_pos ?_ hZ
  have hpt_ind : ∀ ω, Cyl.indicator (fun _ ↦ H ω₀ / 2) ω ≤ H ω := fun ω ↦ by
    by_cases hω : ω ∈ Cyl
    · rw [Set.indicator_of_mem hω]; exact (hCyl_sub hω).le
    · rw [Set.indicator_of_notMem hω]; exact hH_nn ω
  have h1_int : Integrable (Cyl.indicator fun _ ↦ H ω₀ / 2) μ_t :=
    (integrable_const (μ := μ_t) (H ω₀ / 2)).indicator hCyl_meas
  have h2_int : Integrable H μ_t :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ ω, Cyl.indicator (fun _ ↦ H ω₀ / 2) ω ∂μ_t ≤ ∫ ω, H ω ∂μ_t :=
    integral_mono h1_int h2_int hpt_ind
  rw [integral_indicator_const _ hCyl_meas, smul_eq_mul] at hint_le
  change 0 < ∫ ω, H ω ∂μ_t
  exact lt_of_lt_of_le (mul_pos hCyl_pos (half_pos hH_pos0)) hint_le

end

end Aperanton.UVCurvedFibreAndCoarseCumulant4D
