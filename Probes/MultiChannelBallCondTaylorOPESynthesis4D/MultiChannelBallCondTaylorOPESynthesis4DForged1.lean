/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

/-! # Forged control 1 of `MultiChannelBallCondTaylorOPESynthesis4D`: the bound `hM_spec` of the
lattice expectation of the spectators is weakened by one (a hypothesis on the lattice measure);
the application must be refused there. -/

set_option autoImplicit false

namespace Aperanton.MultiChannelBallCondTaylorOPESynthesis4DForged1

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

theorem forged_spectator_bound_plus_one
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hrmax_zero : Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0))
    (c_amp B_raw : FullChannelIdx4D → ℝ)
    (hB_raw_nn : ∀ α : FullChannelIdx4D, 0 ≤ B_raw α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc), |ψ_sc α m 0 U| ≤ B_raw α)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    {γ_lf r_base : ℝ} (hγ_lf : 0 < γ_lf)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (C_ball : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → Spacetime4 → ℝ)
    (M_spec : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_spec : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D) {δ_spec : ℝ}, 0 < δ_spec →
      ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp α * a_m⁻¹ ^ (fullChanDim4D α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
        ∀ y ∈ offDiagShell4D n δ_spec,
          y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            (fun W ↦ |∏ j : Fin n, φ_m (γs j) (idxSite (cube4 M_m) (cellIdx a_m n y j)) W|) ≤
            max 0 (M_spec n γs δ_spec) + 1)
    (hball_ope : ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ z : Spacetime4) (ρ : ℝ),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 ((K_ord : ℝ) - 5)) + 9) →
      ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
        (C_lf_ball : ℝ) (ε_ball : ℕ → ℝ),
        0 ≤ C_lf_ball ∧ Tendsto ε_ball atTop (𝓝 0) ∧
        (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
        ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
          let σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (fullChanDim4D α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
              ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
            C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ))) ∧
          ∀ (u_L u_R : Spacetime4),
            euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            ∀ W ∈ G_ball m_idx,
              ‖mcboBallCondOPEDefect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                  (φ_m (embedTag4D a)) (idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋))
                  (φ_m (embedTag4D b)) (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋))
                  (cid_G a b z) K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                  (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx))
                  (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋)) W‖ ≤
                max 0 (C_ball a b K_ord x₀) * (euclidNorm4 z) ^ ((K_ord : ℝ) - 5) +
                  |ε_ball m_idx|) :
    let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
      fun a b K_ord n γs x₀ δ_spec ↦
        2 * max 0 (C_ball a b K_ord x₀) * max 0 (M_spec n γs δ_spec)
    ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
      0 < δ_spec → 0 < R_pkt →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 ((K_ord : ℝ) - 5)) + 9) →
      ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp α * a_m⁻¹ ^ (fullChanDim4D α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
        ∀ x : SpacetimeN (n + 2),
          x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
          x ∈ ballN (n + 2) R_pkt →
          x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
          euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
          (∀ i j : Fin n, i ≠ j →
            δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
          ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                  (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                x : ℝ) : ℂ) -
            (cid_G a b z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                  (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
              ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                  (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i))
                  (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                    (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
            max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ ((K_ord : ℝ) - 5) +
              |ε_ope m_idx|
    :=
  hsite_ope_sc_of_zeroSpectator_ballCondOPEDefect
    (E_ope := linearOPERemainderExponent4D) F_sc hℓ K hK_top β_sc r_max_sc hrmax_zero c_amp
    B_raw hB_raw_nn ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc hγ_lf opeBasis cid_G wilsonC C_ball M_spec
    hM_spec hball_ope

end Aperanton.MultiChannelBallCondTaylorOPESynthesis4DForged1
