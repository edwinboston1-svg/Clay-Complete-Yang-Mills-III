/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# Forged Control 3 (`WC2b` collar-locality bend): `(2 * R + 2)`-ball instead of `(2 * R + 1)`-ball

Bends `hGY_loc` in `idc_joint_weibull_mgf_of_collarUniform_origin` from `2 * R + 1` to `2 * R + 2`.
Countermodel: two sites at `torusInfDist = 4 * R + 4` satisfy `4 * R + 3 < 4 * R + 4`, yet balls of
radius `2 * R + 2` collide on the midpoint (`(2 * R + 2) + (2 * R + 2) = 4 * R + 4`), breaking
disjoint-ball DLR Markov factorization `E[Φ₁ Φ₂] ≤ M_mgf ^ 2` for positively correlated indicators.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged3

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

noncomputable section

theorem forged_collar_two_mul_add_two
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hY_cont : ∀ α m R, Continuous (Y_loc α m R))
    (hGY_loc_wide : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 2) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R) ∧ Y_loc α m R U₁ = Y_loc α m R U₂)
    (horigin : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
        (∀ U ∈ G_loc α m R_m, 0 ≤ Y_loc α m R_m U) ∧
        (∀ U ∈ G_loc α m R_m,
          |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
              (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m) 0 U| ≤
            c_weib α * ((R_m : ℝ)⁻¹) ^ (p_uv α) *
              (Y_loc α m R_m U) ^ (L_weib α)) ∧
        (∀ W : Link4D (cube4 M_m) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
            ((G_loc α m R_m).indicator (fun U ↦ Real.exp (Y_loc α m R_m U))) W ≤ M_mgf) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
            (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 M_m)) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))) :=
  idc_joint_weibull_mgf_of_collarUniform_origin (G := G) (d_sc := d_sc) (d_F := d_F)
    (ℓ_conf := ℓ_conf) (γ_lf := γ_lf) (M_mgf := M_mgf) (r_UV := r_UV) (M₁ := M₁)
    L F_sc F_faith hℓ hM_mgf β_cross δβ β_sc K
    base L_weib p_uv c_weib C_lf_1 G_loc Y_loc hG_meas hY_cont hGY_loc_wide horigin

end

end Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged3
