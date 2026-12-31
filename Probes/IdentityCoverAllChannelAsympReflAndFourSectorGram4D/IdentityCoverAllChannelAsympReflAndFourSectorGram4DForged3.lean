/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

/-!
# Forged Control 3: Bending `2 ≤ n` to `1 ≤ n` in `IC-R3` (`4 × 4` `SU(n)` Gram Matrix)

Proves the real `SU(1)` (`SUNGroup 1`) countermodel where `sunCurvQuadQuadrupoleObs 1 M` vanishes
identically across all configurations, and verifies that passing `hn_bad : 1 ≤ n` in place of
`2 ≤ n` in `sun_allCoupling_fourSector_strict_gram_dominance` is rejected by the kernel.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

noncomputable section

/-- Real countermodel: on `SUNGroup 1` (`1 ≤ 1`), every link equals `1`, so
    `sunCurvQuadQuadrupoleObs 1 M U = 0` identically (zero variance, refuting `4 × 4` strict Gram
    diagonal dominance at `n = 1`). -/
theorem countermodel_su1_quadrupole_eq_zero (M : ℕ) (U : Link4D (cube4 M) → SUNGroup 1) :
    sunCurvQuadQuadrupoleObs 1 M U = 0 := by
  have hflat : U = fun _ ↦ 1 := funext fun e ↦ sun1_eq_one (U e)
  rw [hflat]
  unfold sunCurvQuadQuadrupoleObs latticeCurvQuadRaw orientedPlaqHolonomy4D
  simp

/-- Intentional bent invocation: passes `hn_bad : 1 ≤ n` where `2 ≤ n` is required. -/
theorem forged3_fourSector_gram_rank_one_refused (n : ℕ) (hn_bad : 1 ≤ n) :
    ∀ U : Link4D (cube4 2) → SUNGroup n,
      sunCurvQuadQuadrupoleObs n 2 (fun e ↦ sunChargeConj (U e)) =
        sunCurvQuadQuadrupoleObs n 2 U :=
  (sun_allCoupling_fourSector_strict_gram_dominance n hn_bad 2 (le_refl 2) 0).1

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged3
