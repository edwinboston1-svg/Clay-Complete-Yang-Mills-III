/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

/-!
# Forged Control 4 (`IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged4`)

Relaxes `0 < γ_lf` to `0 ≤ γ_lf` in `coldVacuum_shift_of_collarDiff_mgf_and_tail`. Must fail to
compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by `k5d_forged4_countermodel`
in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged4

open Filter
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

theorem forged_coldVacuum_shift_with_zero_rate
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf c_col C_lf_1 : ℝ} (hℓ : 0 < ℓ_conf) (hγ_nn : 0 ≤ γ_lf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (d_poly p_uv : FullChannelIdx4D → ℕ) (L_w : ℕ) (base_renorm : CurvatureRenormTower4D)
    (α : FullChannelIdx4D)
    (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ m R, MeasurableSet (G_loc m R))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_mgf_tail : ∀ᶠ m : ℕ in atTop,
      (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
        ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
          ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
            (fun U ↦ Real.exp
              (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv α m) c_col (p_uv α) L_w U))) W ≤
          max 1 M_mgf) ∧
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        C_lf_1 * Real.exp
          (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    ∀ᶠ m : ℕ in atTop,
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            p_uv α m) 0 1| ≤
        (max 1 c_col * (Nat.factorial (max 1 L_w) : ℝ) * max 1 M_mgf + 1) *
          (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α) :=
  coldVacuum_shift_of_collarDiff_mgf_and_tail
    (G := G) (d_sc := d_sc) (d_F := d_F) F_sc L F_faith
    (ℓ_conf := ℓ_conf) (γ_lf := γ_lf) (M_mgf := M_mgf) (c_col := c_col) (C_lf_1 := C_lf_1)
    hℓ hγ_nn M₁ β_cross δβ β_sc K d_poly p_uv L_w base_renorm α G_loc hG_meas
    (δ := δ) hδ_pos hev_mgf_tail

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged4
