/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

/-! # Probe of `MultiChannelBallCondTaylorOPESynthesis4D`: five of its theorems restated, each
proved by one application -/

set_option autoImplicit false

namespace Aperanton.MultiChannelBallCondTaylorOPESynthesis4DProbe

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

theorem probe_mcbo_pairBall_torus_separation
    {M r_loc n : ℕ} [NeZero M]
    {a δ_spec ρ : ℝ} {x₀ z : Spacetime4}
    (ha : 0 < a) (hδ_pos : 0 < δ_spec) (hz_pos : 0 < euclidNorm4 z)
    (hz_spec : euclidNorm4 z ≤ δ_spec / 2)
    (hρ_pos : 0 < ρ) (h4ρ : 4 * ρ ≤ euclidNorm4 z)
    (ha_small : (16 * (r_loc + 4 : ℕ) : ℝ) * a ≤ euclidNorm4 z)
    (hbox : 8 * euclidNorm4 z ≤ (M : ℝ) * a)
    {x : SpacetimeN (n + 2)}
    (hx_bl : x ∈ ballN (n + 2) ((M : ℝ) * a / 4))
    (hx0 : euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (hx_spec : ∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) :
    let r_pair := mcboPairBallRadius (euclidNorm4 z) a
    let σ₀ := idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a⌋)
    let σ_L := idxSite (cube4 M) (cellIdx a (n + 2) x 0)
    let σ_R := idxSite (cube4 M) (cellIdx a (n + 2) x 1)
    let σ_C := idxSite (cube4 M)
      (cellIdx a (n + 1) (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)) 0)
    let σ_S : Fin n → Site4D (cube4 M) :=
      fun j ↦ idxSite (cube4 M) (cellIdx a (n + 2) x j.succ.succ)
    (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ_L e.1 → ballLinkPred M r_pair σ₀ e) ∧
    (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ_R e.1 → ballLinkPred M r_pair σ₀ e) ∧
    (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ_C e.1 → ballLinkPred M r_pair σ₀ e) ∧
    (∀ (j : Fin n) (e : Link4D (cube4 M)),
      SiteNear4D (cube4 M) r_loc (σ_S j) e.1 → ¬ ballLinkPred M r_pair σ₀ e)
    :=
  mcbo_pairBall_torus_separation ha hδ_pos hz_pos hz_spec hρ_pos h4ρ ha_small hbox hx_bl hx0 hx1
    hx_spec

theorem probe_latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r_pair K n : ℕ} [NeZero M]
    (σ₀ σ_L σ_R σ_C : Site4D (cube4 M))
    (σ_spec : Fin n → Site4D (cube4 M))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_ope : Fin K → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_spec : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K → ℂ)
    (ha_cont : Continuous (φ_a σ_L)) (hb_cont : Continuous (φ_b σ_R))
    (hope_cont : ∀ k : Fin K, Continuous (φ_ope k σ_C))
    (hspec_cont : ∀ j : Fin n, Continuous (φ_spec j (σ_spec j)))
    (hspec_ext : ∀ (j : Fin n) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      φ_spec j (σ_spec j) U₁ = φ_spec j (σ_spec j) U₂) :
    let G_ext : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ∏ j : Fin n, φ_spec j (σ_spec j) U
    let D_op : (Link4D (cube4 M) → G) → ℂ :=
      mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K c_ope φ_ope σ_C
    ((ymExpect4D G s β (cube4 M)
          (fun U ↦ (φ_a σ_L U * φ_b σ_R U) * G_ext U) : ℝ) : ℂ) -
      (c_id * ((ymExpect4D G s β (cube4 M) G_ext : ℝ) : ℂ) +
        ∑ k : Fin K, c_ope k * ((ymExpect4D G s β (cube4 M)
          (fun U ↦ φ_ope k σ_C U * G_ext U) : ℝ) : ℂ)) =
      ((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).re) : ℝ) : ℂ) +
        Complex.I * ((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im) : ℝ) : ℂ)
    :=
  latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect hs β σ₀ σ_L σ_R σ_C σ_spec φ_a φ_b
    φ_ope φ_spec c_id c_ope ha_cont hb_cont hope_cont hspec_cont hspec_ext

theorem probe_abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r_pair K n : ℕ} [NeZero M]
    (σ₀ σ_L σ_R σ_C : Site4D (cube4 M))
    (σ_spec : Fin n → Site4D (cube4 M))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_ope : Fin K → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_spec : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K → ℂ)
    (ha_cont : Continuous (φ_a σ_L)) (hb_cont : Continuous (φ_b σ_R))
    (hope_cont : ∀ k : Fin K, Continuous (φ_ope k σ_C))
    (hspec_cont : ∀ j : Fin n, Continuous (φ_spec j (σ_spec j)))
    (hspec_ext : ∀ (j : Fin n) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      φ_spec j (σ_spec j) U₁ = φ_spec j (σ_spec j) U₂) :
    ‖((ymExpect4D G s β (cube4 M)
          (fun U ↦ (φ_a σ_L U * φ_b σ_R U) * ∏ j : Fin n, φ_spec j (σ_spec j) U) : ℝ) : ℂ) -
        (c_id * ((ymExpect4D G s β (cube4 M)
            (fun U ↦ ∏ j : Fin n, φ_spec j (σ_spec j) U) : ℝ) : ℂ) +
          ∑ k : Fin K, c_ope k * ((ymExpect4D G s β (cube4 M)
            (fun U ↦ φ_ope k σ_C U * ∏ j : Fin n, φ_spec j (σ_spec j) U) : ℝ) : ℂ))‖ ≤
      2 * ymExpect4D G s β (cube4 M)
        (fun W ↦ |∏ j : Fin n, φ_spec j (σ_spec j) W| *
          ‖mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K c_ope φ_ope σ_C W‖)
    :=
  abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect hs β σ₀ σ_L σ_R σ_C σ_spec φ_a φ_b φ_ope
    φ_spec c_id c_ope ha_cont hb_cont hope_cont hspec_cont hspec_ext

theorem probe_pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero
    {ℓ_conf γ_lf z_norm : ℝ} (hℓ : 0 < ℓ_conf) (hγ : 0 < γ_lf) (hz : 0 < z_norm)
    (M₁ : ℕ) [NeZero M₁] (D_pow : ℕ) :
    Tendsto
      (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ D_pow *
        Real.exp (-(γ_lf * (mcboPairBallRadius z_norm (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))
      atTop (𝓝 0)
    :=
  pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero hℓ hγ hz M₁ D_pow

theorem probe_hsite_ope_sc_of_zeroSpectator_ballCondOPEDefect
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
            max 0 (M_spec n γs δ_spec))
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

end Aperanton.MultiChannelBallCondTaylorOPESynthesis4DProbe
