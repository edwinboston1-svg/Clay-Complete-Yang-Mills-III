/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# Forged Control 1 for `Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D`

Tests that `reflPair_floor_of_smallField_plaq_twoPoint_floor` (`IVFS1b`) rejects weakening the
small-field curvature two-point lower bound `2 * c_fl j ≤ ...` to `c_fl j ≤ ...`, alongside a
compiled `SU3Group` `ymExpect4D` / cancellation countermodel showing `c_fl - c_fl = 0` destroys
strict variance-floor positivity (`mvars=0`).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

noncomputable section

local instance icnrForged1Side_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- Compiled countermodel (`Rule 15.6` `ymExpect4D` check): on `SU3Group` (`cube4 2`, `β = 0`),
    for any `0 < c_fl`, the constant observable `c_fl + (-c_fl)` has `ymExpect4D = 0`, failing
    `c_fl ≤ ymExpect4D` when the `2 * c_fl` small-field margin is weakened to `c_fl`. -/
theorem countermodel_margin_one_cancels_on_su3 {c_fl : ℝ} (hc : 0 < c_fl) :
    ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq 0 (cube4 2)
        (fun _ ↦ c_fl + (-c_fl)) = 0 ∧
    ¬ (c_fl ≤
      ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq 0 (cube4 2)
        (fun _ ↦ c_fl + (-c_fl))) := by
  have hz : (fun _ : Link4D (cube4 2) → SU3Group ↦ c_fl + (-c_fl)) = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ by ring
  have hexp : ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq 0
      (cube4 2) (fun _ ↦ c_fl + (-c_fl)) = 0 := by
    rw [hz]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const SU3Group
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).continuous_wilsonPlaq 0 (cube4 2) 0
  exact ⟨hexp, by rw [hexp]; linarith⟩

/-- Deliberately forged invocation: weakens `2 * c_fl j ≤ ...` to `1 * c_fl j ≤ ...` in
    `reflPair_floor_of_smallField_plaq_twoPoint_floor`.
    Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged1_smallField_floor_margin_refused
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (B : TimePositiveSchwartz4D)
    (ε_sf : ℕ → ℝ) (hε_pos : ∀ m : ℕ, 0 < ε_sf m)
    (c_fl : Fin 3 → ℝ) (hc_pos : ∀ j : Fin 3, 0 < c_fl j)
    (hsf_bent : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      1 * c_fl j ≤
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            ((globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
                (ε_sf m) (twoLoopTorusSide M₁ K m)).indicator
              (fun U ↦
                ivfsBareFloorObs su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  su3IsCompactConnectedSimpleLieGroup.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
                ivfsBareFloorObs su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  su3IsCompactConnectedSimpleLieGroup.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))))
    (hlf_tail : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
        (ivfsBareFloorBound j su3IsCompactConnectedSimpleLieGroup.repDim) ^ 2 *
        ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          ((globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
              (ε_sf m) (twoLoopTorusSide M₁ K m))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
        c_fl j) :
    ∀ j : Fin 3, 0 < c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2 :=
  (reflPair_floor_of_smallField_plaq_twoPoint_floor
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) rfl hℓ M₁ β_cross δβ β_sc K B ε_sf hε_pos
    c_fl hc_pos hsf_bent hlf_tail).2.1

end

end Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged1
