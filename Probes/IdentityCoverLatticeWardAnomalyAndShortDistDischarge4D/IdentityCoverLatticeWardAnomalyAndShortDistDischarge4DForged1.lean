/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

/-!
# Forged Control 1 (`IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged1`)

Bends the lattice measure hypothesis `hclov` in `ward_symDiv_of_cloverDefect_origin_L2` (`ILWA1c`)
from `Tendsto ... atTop (𝓝 0)` to `Tendsto ... atTop (𝓝 1)` (unbent copy in `P6` of `Probe.lean`).
Must fail to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`) at `hclov_bent`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged1

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

theorem forged_ward_symDiv_with_nonvanishing_clover_L2
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (P_ctr : CurvatureRenormTower4D)
    (hclov_bent : ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
            (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
            (e_at m) (g_step m) (K_pre m) x U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ, (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ (latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
                  (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
                  (e_at m) (g_step m) (K_pre m) 0 U) ^ 2) * B_spec2 m)
              atTop (𝓝 1)) :
    ∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0) :=
  ward_symDiv_of_cloverDefect_origin_L2 L F_faith hℓ M₁ β_cross δβ K hK_top P_ctr hclov_bent

end Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged1
