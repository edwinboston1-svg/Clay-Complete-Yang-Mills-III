/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Multi-Channel Conditional Ball Markov OPE Factorization & Spectator Decoupling (`MCBO1`–`MCBO4`)

Reduces the arbitrary `(n + 2)`-point multi-channel short-distance Wilson OPE kernel `hsite_ope_sc`
(`MultiChannelCurvedUVAndOPEDischarge4D.lean` `MCUV4c` / `SubExpMGFFourLayerMasterWeld4D.lean`) on
any simply connected cover `(G_sc, F_sc)` to a **zero-spectator (`n = 0`) single-ball conditional
OPE defect** restricted strictly to a measurable UV small-field ball event `G_ball` (`0` `Set.univ`
assumptions, respecting `[W1-2]` / `#395`):

1. **`MCBO1` (`mcboPairBallRadius`, `mcboBallCondOPEDefect`, `mcbo_pairBall_torus_separation`,
   `latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect`):**
   - Proves with zero open hypotheses that for `4 * ρ ≤ |z| ≤ δ_spec / 2`, centering a single
     periodic `ℓ^∞` ball of radius `mcboPairBallRadius |z| a = ⌊(13 * |z| / 16) / a⌋` at the
     midpoint grid cell `σ₀` encloses `x 0`, `x 1`, and the Taylor center `x 0 - (1 / 2) • z`
     (`≤ (3 / 4) |z| / a + r_loc + 1 ≤ r_pair`) while separating strictly from all `n` spectators
     `x j.succ.succ` (`torusInfDist > |z| / a - 1 > r_pair + r_loc + 1`) independently of `x`.
   - Applies the single-ball Markov tower law (`ymExpect4D_mul_ballCondExpect_eq`) simultaneously
     to `φ_a(σ_L) * φ_b(σ_R)` and to every local OPE channel `φ_ope k (σ_C)`, expressing the full
     `(n + 2)`-point lattice OPE discrepancy as `E[G_ext * mcboBallCondOPEDefect]`, where
     `mcboBallCondOPEDefect` has **zero dependence on `n`, `γs`, or spectator sites**.
2. **`MCBO2` (`abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect`,
   `pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero`):**
   - Bounds the complex `(n + 2)`-point OPE norm by `2 * E[|G_ext| * ‖mcboBallCondOPEDefect‖]`.
   - Proves unconditionally via `(t / (D + 1))^(D + 1) ≤ exp t` that every polynomial-rescaled
     observable factor `(twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ D * exp(-γ_lf * r_pair(m))` tends to `0`.
3. **`MCBO3` (`hsite_ope_sc_of_zeroSpectator_ballCondOPEDefect`):**
   - Produces the exact `hsite_ope_sc` kernel signature of `MCUV4c` / `MGFW` from measurable
     `G_ball`-restricted `0`-spectator `mcboBallCondOPEDefect` accuracy, exponential `(G_ball)ᶜ`
     tail decay, and `L¹` spectator bounds `M_spec` on `offDiagShell4D n δ_spec`.
4. **`MCBO4` (`mcbo_haar_betaZero_exact_cluster_and_overlap_foil`):**
   - Zero-open-hypothesis controls: exact `SU2Group` Haar (`β = 0`) vanishing of the `K = 0`
     identity-channel conditional ball defect on `cube4 4`, paired with the `ρ = |z| / 2`
     coincident-point falsifier violating `offDiagShell4D 2 (|z| / 2)` when `4 * ρ ≤ |z|` is
     weakened to `2 * ρ ≤ |z|`.

## What this file does not prove (attribution and candor: `Law 51`, `R6` scratch isolation)
- Gibbs/DLR spatial Markov conditioning on `linkHaar4D`, triangle/indicator splitting, and
  elementary exponential growth bounds carry classical credit `W = 0`.
- `MCBO3` reduces `(n + 2)`-point spectator coupling to the `0`-spectator `G_ball`-conditioned
  OPE defect `hball_ope`, large-field tail `hlf_ball`, and `L¹` spectator shell bound `hM_spec`
  (kept in scratch per `R6`); it does not discharge `hball_ope` unconditionally from `linkHaar4D`.
- `(UNB)` is not proved. `52.8(2)` and `52.8(3)` are not proved. `CLAY_STATEMENT_4D` remains
  `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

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

noncomputable section

/-! ## Section 1 (`MCBO1`): Midpoint UV Pair-Ball Separation & Exact Markov OPE Identity -/

/-- Periodic `ℓ^∞` pair-ball radius `⌊(13 * z_norm / 16) / a⌋` separating `(x 0, x 1, x_ctr)`
    (`≤ 3 / 4 * |z|`) from all spectators at Euclidean distance `≥ δ_spec ≥ 2 * |z|`. -/
def mcboPairBallRadius (z_norm a : ℝ) : ℕ :=
  Nat.floor ((13 * z_norm / 16) / a)

/-- Zero-spectator (`n = 0`) single-ball conditional Wilson OPE defect around `σ₀`. -/
def mcboBallCondOPEDefect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r_pair : ℕ) [NeZero M]
    (σ₀ : Site4D (cube4 M))
    (φ_a : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (σ_L : Site4D (cube4 M))
    (φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (σ_R : Site4D (cube4 M))
    (c_id : ℂ) (K : ℕ) (c_ope : Fin K → ℂ)
    (φ_ope : Fin K → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (σ_C : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) : ℂ :=
  ((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_L U * φ_b σ_R U) W : ℝ) : ℂ) -
    c_id -
    ∑ k : Fin K, c_ope k *
      ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W : ℝ) : ℂ)

private lemma zmod_val_natCast_le_mcbo {M : ℕ} [NeZero M] (k : ℕ) :
    ((k : ZMod M).val) ≤ k := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [ZMod.val_natCast]
    exact Nat.mod_le k (m + 1)

private lemma torusCoordDist_intCast_le_natAbs_mcbo
    {M : ℕ} [NeZero M] (c₁ c₂ : ℤ) :
    torusCoordDist M (c₁ : ZMod M) (c₂ : ZMod M) ≤ (c₁ - c₂).natAbs := by
  set k : ℕ := (c₁ - c₂).natAbs
  rcases Int.natAbs_eq (c₁ - c₂) with hpos | hneg
  · have hz : (c₁ : ZMod M) - (c₂ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hpos, Int.cast_natCast]
    unfold torusCoordDist
    rw [hz]
    exact (min_le_left _ _).trans (zmod_val_natCast_le_mcbo k)
  · have hsub : c₂ - c₁ = (k : ℤ) := by omega
    have hz : (c₂ : ZMod M) - (c₁ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    unfold torusCoordDist
    rw [hz]
    exact (min_le_right _ _).trans (zmod_val_natCast_le_mcbo k)

private lemma torusCoordDist_natCast_zero_of_pos_lt_mcbo
    {M : ℕ} [NeZero M] {k : ℕ} (hk0 : 0 < k) (hkM : k < M) :
    torusCoordDist M (k : ZMod M) 0 = min k (M - k) := by
  unfold torusCoordDist
  rw [sub_zero, zero_sub]
  have hv1 : (k : ZMod M).val = k := ZMod.val_natCast_of_lt hkM
  have h0 : ((k + (M - k) : ℕ) : ZMod M) = 0 := by
    rw [Nat.add_sub_of_le hkM.le, ZMod.natCast_self]
  push_cast at h0
  have hneg_eq : (-(k : ZMod M)) = ((M - k : ℕ) : ZMod M) := by
    calc -(k : ZMod M) = -(k : ZMod M) + 0 := (add_zero _).symm
      _ = -(k : ZMod M) + ((k : ZMod M) + ((M - k : ℕ) : ZMod M)) := by rw [← h0]
      _ = ((M - k : ℕ) : ZMod M) := by ring
  have hv2 : (-(k : ZMod M)).val = M - k := by
    rw [hneg_eq]
    exact ZMod.val_natCast_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) hk0)
  rw [hv1, hv2]

private lemma torusCoordDist_intCast_eq_min_mcbo
    {M : ℕ} [NeZero M] {c₁ c₂ : ℤ}
    (hpos : 0 < |c₁ - c₂|) (hlt : |c₁ - c₂| < (M : ℤ)) :
    torusCoordDist M (c₁ : ZMod M) (c₂ : ZMod M) =
      min (c₁ - c₂).natAbs (M - (c₁ - c₂).natAbs) := by
  set k : ℕ := (c₁ - c₂).natAbs
  have hcast : (k : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hk0 : 0 < k := by exact_mod_cast (hpos.trans_eq hcast.symm)
  have hkM : k < M := by exact_mod_cast (hcast.trans_lt hlt)
  by_cases hge : 0 ≤ c₁ - c₂
  · have hsub : c₁ - c₂ = (k : ℤ) := (abs_of_nonneg hge).symm.trans hcast.symm
    have hz : (c₁ : ZMod M) - (c₂ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₂ : ZMod M) - (c₁ : ZMod M) = -(k : ZMod M) := by
      rw [← neg_sub, hz]
    unfold torusCoordDist
    rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt_mcbo (M := M) hk0 hkM
    unfold torusCoordDist at hbase
    rwa [sub_zero, zero_sub] at hbase
  · push Not at hge
    have hsub : c₂ - c₁ = (k : ℤ) := by
      rw [hcast, abs_of_neg hge, neg_sub]
    have hz : (c₂ : ZMod M) - (c₁ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₁ : ZMod M) - (c₂ : ZMod M) = -(k : ZMod M) := by
      rw [← neg_sub, hz]
    rw [torusCoordDist_symm]
    unfold torusCoordDist
    rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt_mcbo (M := M) hk0 hkM
    unfold torusCoordDist at hbase
    rwa [sub_zero, zero_sub] at hbase

private lemma coord_abs_le_of_euclidNormSq4_le_mcbo
    {v : Spacetime4} {B : ℝ} (hB : 0 ≤ B) (hv : euclidNormSq4 v ≤ B ^ 2) (μ : Fin 4) :
    |v μ| ≤ B := by
  have hsq : (v μ) ^ 2 ≤ B ^ 2 := by
    rw [euclidNormSq4_eq] at hv
    match μ with
    | 0 | 1 | 2 | 3 =>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hB] at habs

private lemma site_ball_in_of_coord_close_mcbo
    {M r_loc : ℕ} [NeZero M] {a z_norm : ℝ}
    (ha : 0 < a) (hz : 0 < z_norm)
    (ha_small : (16 * (r_loc + 4 : ℕ) : ℝ) * a ≤ z_norm)
    {x₀ u : Spacetime4}
    (hu : ∀ μ : Fin 4, |u μ - x₀ μ| ≤ (3 / 4 : ℝ) * z_norm)
    {e : Link4D (cube4 M)}
    (hnear : SiteNear4D (cube4 M) r_loc (idxSite (cube4 M) (fun μ ↦ ⌊u μ / a⌋)) e.1) :
    ballLinkPred M (mcboPairBallRadius z_norm a)
      (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a⌋)) e := by
  have _ := hz
  set σ₀ : Site4D (cube4 M) := idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a⌋)
  set σ_u : Site4D (cube4 M) := idxSite (cube4 M) (fun μ ↦ ⌊u μ / a⌋)
  have hdist_u : ∀ μ : Fin 4,
      torusCoordDist M (σ₀ μ) (σ_u μ) + r_loc ≤ mcboPairBallRadius z_norm a := by
    intro μ
    set ks : ℕ := (⌊x₀ μ / a⌋ - ⌊u μ / a⌋).natAbs
    have hcd : torusCoordDist M (σ₀ μ) (σ_u μ) ≤ ks :=
      torusCoordDist_intCast_le_natAbs_mcbo ⌊x₀ μ / a⌋ ⌊u μ / a⌋
    have hks_r : (ks : ℝ) = |(⌊x₀ μ / a⌋ : ℝ) - (⌊u μ / a⌋ : ℝ)| := by
      have h1 : (ks : ℤ) = |⌊x₀ μ / a⌋ - ⌊u μ / a⌋| := Int.natCast_natAbs _
      have h2 : ((|⌊x₀ μ / a⌋ - ⌊u μ / a⌋| : ℤ) : ℝ) =
          |(⌊x₀ μ / a⌋ : ℝ) - (⌊u μ / a⌋ : ℝ)| := by push_cast; rfl
      rw [← Int.cast_natCast ks, h1, h2]
    have hx1 : (⌊x₀ μ / a⌋ : ℝ) ≤ x₀ μ / a := Int.floor_le _
    have hx2 : x₀ μ / a < (⌊x₀ μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hu1 : (⌊u μ / a⌋ : ℝ) ≤ u μ / a := Int.floor_le _
    have hu2 : u μ / a < (⌊u μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff_abs : |x₀ μ / a - u μ / a| ≤ ((3 / 4 : ℝ) * z_norm) / a := by
      have habs_eq : |x₀ μ / a - u μ / a| = |u μ - x₀ μ| / a := by
        rw [← sub_div, abs_div, abs_of_pos ha, abs_sub_comm]
      rw [habs_eq]
      exact div_le_div_of_nonneg_right (hu μ) ha.le
    have hks_lt : (ks : ℝ) < ((3 / 4 : ℝ) * z_norm) / a + 1 := by
      have hd1 := (abs_le.mp hdiff_abs).1
      have hd2 := (abs_le.mp hdiff_abs).2
      rw [hks_r]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hrl_le : ((r_loc + 1 : ℕ) : ℝ) ≤ (z_norm / 16) / a := by
      rw [le_div_iff₀ ha]
      have hcast : ((r_loc + 1 : ℕ) : ℝ) ≤ ((r_loc + 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      nlinarith
    have hsum_le : ((ks + r_loc : ℕ) : ℝ) ≤ (13 * z_norm / 16) / a := by
      push_cast at hrl_le ⊢
      have hsplit : ((3 / 4 : ℝ) * z_norm) / a + (z_norm / 16) / a =
          (13 * z_norm / 16) / a := by ring
      linarith
    have hfl : ks + r_loc ≤ mcboPairBallRadius z_norm a :=
      Nat.le_floor hsum_le
    omega
  have hinf_u : torusInfDist M σ₀ σ_u + r_loc ≤ mcboPairBallRadius z_norm a := by
    have hsup : torusInfDist M σ₀ σ_u ≤ mcboPairBallRadius z_norm a - r_loc := by
      unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      have hm := hdist_u μ
      omega
    have h0 := hdist_u 0
    omega
  have htr := torusInfDist_triangle σ₀ σ_u e.1
  have he_le := siteNear4D_imp_torusInfDist_le hnear
  unfold ballLinkPred
  omega

/-- **`MCBO1a` (`mcbo_pairBall_torus_separation` — zero open hypotheses):**
    Under `4 * ρ ≤ |z| ≤ δ_spec / 2`, `(16 * (r_loc + 4)) * a ≤ |z|`, and `8 * |z| ≤ M * a`,
    the single ball `ballLinkPred M (mcboPairBallRadius |z| a) σ₀` around the midpoint cell `σ₀`
    contains every `r_loc`-local link of `x 0`, `x 1`, and `x 0 - (1 / 2) • z`, while excluding
    every `r_loc`-local link of all `n` spectators `x j.succ.succ`. -/
theorem mcbo_pairBall_torus_separation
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
      SiteNear4D (cube4 M) r_loc (σ_S j) e.1 → ¬ ballLinkPred M r_pair σ₀ e) := by
  have _ := hδ_pos
  intro r_pair σ₀ σ_L σ_R σ_C σ_S
  set zn : ℝ := euclidNorm4 z
  have hzn_sq : euclidNormSq4 z = zn ^ 2 := by
    dsimp only [zn]
    unfold euclidNorm4
    exact (Real.sq_sqrt (euclidNormSq4_nonneg z)).symm
  have hz_coord : ∀ μ : Fin 4, |z μ| ≤ zn := fun μ ↦
    coord_abs_le_of_euclidNormSq4_le_mcbo hz_pos.le hzn_sq.le μ
  have hx0_coord : ∀ μ : Fin 4, |x 0 μ - x₀ μ| ≤ (3 / 4 : ℝ) * zn := fun μ ↦ by
    have hd := coord_abs_le_of_euclidNormSq4_le_mcbo hρ_pos.le hx0 μ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd
    have hzc := hz_coord μ
    have hsplit : x 0 μ - x₀ μ = (x 0 μ - (x₀ μ + 1 / 2 * z μ)) + 1 / 2 * z μ := by ring
    rw [hsplit]
    calc |(x 0 μ - (x₀ μ + 1 / 2 * z μ)) + 1 / 2 * z μ|
        ≤ |x 0 μ - (x₀ μ + 1 / 2 * z μ)| + |1 / 2 * z μ| := abs_add_le _ _
      _ ≤ ρ + (1 / 2 : ℝ) * zn := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith
      _ ≤ (3 / 4 : ℝ) * zn := by linarith
  have hx1_coord : ∀ μ : Fin 4, |x 1 μ - x₀ μ| ≤ (3 / 4 : ℝ) * zn := fun μ ↦ by
    have hd := coord_abs_le_of_euclidNormSq4_le_mcbo hρ_pos.le hx1 μ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd
    have hzc := hz_coord μ
    have hsplit : x 1 μ - x₀ μ = (x 1 μ - (x₀ μ - 1 / 2 * z μ)) - 1 / 2 * z μ := by ring
    rw [hsplit]
    calc |(x 1 μ - (x₀ μ - 1 / 2 * z μ)) - 1 / 2 * z μ|
        ≤ |x 1 μ - (x₀ μ - 1 / 2 * z μ)| + |1 / 2 * z μ| := abs_sub _ _
      _ ≤ ρ + (1 / 2 : ℝ) * zn := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith
      _ ≤ (3 / 4 : ℝ) * zn := by linarith
  have hxc_coord : ∀ μ : Fin 4, |(x 0 - (1 / 2 : ℝ) • z) μ - x₀ μ| ≤ (3 / 4 : ℝ) * zn :=
    fun μ ↦ by
      have hd := coord_abs_le_of_euclidNormSq4_le_mcbo hρ_pos.le hx0 μ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
      have heq : x 0 μ - 1 / 2 * z μ - x₀ μ = x 0 μ - (x₀ μ + 1 / 2 * z μ) := by ring
      rw [heq]
      linarith
  refine ⟨fun e he ↦ site_ball_in_of_coord_close_mcbo ha hz_pos ha_small hx0_coord he,
    fun e he ↦ site_ball_in_of_coord_close_mcbo ha hz_pos ha_small hx1_coord he,
    fun e he ↦ site_ball_in_of_coord_close_mcbo ha hz_pos ha_small hxc_coord he, ?_⟩
  intro j e hnear hball
  have hspec_4z : (2 * zn) ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀) := by
    have h2z : 2 * zn ≤ δ_spec := by linarith
    exact (pow_le_pow_left₀ (by positivity) h2z 2).trans (hx_spec j)
  obtain ⟨μ, hμ_sq⟩ : ∃ μ : Fin 4, zn ^ 2 ≤ (x j.succ.succ μ - x₀ μ) ^ 2 := by
    by_contra hall
    push Not at hall
    rw [euclidNormSq4_eq] at hspec_4z
    simp only [Pi.sub_apply] at hspec_4z
    linarith [hall 0, hall 1, hall 2, hall 3]
  have hμ_abs : zn ≤ |x j.succ.succ μ - x₀ μ| := by
    have h1 := sq_le_sq.mp hμ_sq
    rwa [abs_of_pos hz_pos] at h1
  set c₁ : ℤ := ⌊x₀ μ / a⌋
  set c₂ : ℤ := ⌊x j.succ.succ μ / a⌋
  set ks : ℕ := (c₁ - c₂).natAbs
  have hks_z : (ks : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hks_r : (ks : ℝ) = |(⌊x₀ μ / a⌋ : ℝ) - (⌊x j.succ.succ μ / a⌋ : ℝ)| := by
    have hc : ((|c₁ - c₂| : ℤ) : ℝ) =
        |(⌊x₀ μ / a⌋ : ℝ) - (⌊x j.succ.succ μ / a⌋ : ℝ)| := by
      dsimp only [c₁, c₂]; push_cast; rfl
    rw [← Int.cast_natCast ks, hks_z, hc]
  have hu1 : (⌊x₀ μ / a⌋ : ℝ) ≤ x₀ μ / a := Int.floor_le _
  have hu2 : x₀ μ / a < (⌊x₀ μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (⌊x j.succ.succ μ / a⌋ : ℝ) ≤ x j.succ.succ μ / a := Int.floor_le _
  have hv2 : x j.succ.succ μ / a < (⌊x j.succ.succ μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_div : |x j.succ.succ μ - x₀ μ| / a < (ks : ℝ) + 1 := by
    rw [hks_r]
    have habs_div : |x j.succ.succ μ - x₀ μ| / a = |x j.succ.succ μ / a - x₀ μ / a| := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [habs_div]
    have hba : (⌊x j.succ.succ μ / a⌋ : ℝ) - (⌊x₀ μ / a⌋ : ℝ) ≤
        |(⌊x₀ μ / a⌋ : ℝ) - (⌊x j.succ.succ μ / a⌋ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hab : (⌊x₀ μ / a⌋ : ℝ) - (⌊x j.succ.succ μ / a⌋ : ℝ) ≤
        |(⌊x₀ μ / a⌋ : ℝ) - (⌊x j.succ.succ μ / a⌋ : ℝ)| := le_abs_self _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul_lb : zn < a * (ks : ℝ) + a := by
    have hm := (div_lt_iff₀ ha).mp hdiff_div
    linarith
  have ha_le16 : 16 * a ≤ zn := by
    have h1 : (1 : ℝ) ≤ ((r_loc + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hks_pos_r : (0 : ℝ) < (ks : ℝ) := by
    by_contra hle
    push Not at hle
    have hnp : a * (ks : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
    linarith
  have hks_pos : 0 < ks := Nat.cast_pos.mp hks_pos_r
  have hpos_abs : 0 < |c₁ - c₂| := by
    rw [← hks_z]; exact_mod_cast hks_pos
  have hR_nn : 0 ≤ (M : ℝ) * a / 4 := by
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    positivity
  have hx0_bl : |x 0 μ| ≤ (M : ℝ) * a / 4 :=
    coord_abs_le_of_euclidNormSq4_le_mcbo hR_nn (hx_bl 0) μ
  have hxj_bl : |x j.succ.succ μ| ≤ (M : ℝ) * a / 4 :=
    coord_abs_le_of_euclidNormSq4_le_mcbo hR_nn (hx_bl j.succ.succ) μ
  have hx0_orig : |x₀ μ| ≤ (M : ℝ) * a / 4 + (3 / 4 : ℝ) * zn := by
    have hs : x₀ μ = x 0 μ - (x 0 μ - x₀ μ) := by ring
    rw [hs]
    exact (abs_sub _ _).trans (add_le_add hx0_bl (hx0_coord μ))
  have hdiff_ub : |x j.succ.succ μ - x₀ μ| ≤ (M : ℝ) * a / 2 + (3 / 4 : ℝ) * zn := by
    calc |x j.succ.succ μ - x₀ μ| ≤ |x j.succ.succ μ| + |x₀ μ| := abs_sub _ _
      _ ≤ (M : ℝ) * a / 4 + ((M : ℝ) * a / 4 + (3 / 4 : ℝ) * zn) :=
          add_le_add hxj_bl hx0_orig
      _ = (M : ℝ) * a / 2 + (3 / 4 : ℝ) * zn := by ring
  have hks_ub_div : (ks : ℝ) < |x j.succ.succ μ - x₀ μ| / a + 1 := by
    have habs_div : |x₀ μ / a - x j.succ.succ μ / a| = |x j.succ.succ μ - x₀ μ| / a := by
      rw [← sub_div, abs_div, abs_of_pos ha, abs_sub_comm]
    have hd1 : -(|x j.succ.succ μ - x₀ μ| / a) ≤ x₀ μ / a - x j.succ.succ μ / a := by
      linarith [neg_abs_le (x₀ μ / a - x j.succ.succ μ / a), habs_div]
    have hd2 : x₀ μ / a - x j.succ.succ μ / a ≤ |x j.succ.succ μ - x₀ μ| / a := by
      linarith [le_abs_self (x₀ μ / a - x j.succ.succ μ / a), habs_div]
    rw [hks_r]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul_ub : a * (ks : ℝ) < (M : ℝ) * a - zn := by
    have h1 := mul_lt_mul_of_pos_right hks_ub_div ha
    have h2 : (|x j.succ.succ μ - x₀ μ| / a + 1) * a = |x j.succ.succ μ - x₀ μ| + a := by
      field_simp [ha.ne']
    linarith
  have hkM : ks < M := by
    have hma : (ks : ℝ) * a < (M : ℝ) * a := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hma ha.le)
  have hlt_abs : |c₁ - c₂| < (M : ℤ) := by
    rw [← hks_z]; exact_mod_cast hkM
  have hcd_eq : torusCoordDist M (σ₀ μ) (σ_S j μ) = min ks (M - ks) :=
    torusCoordDist_intCast_eq_min_mcbo hpos_abs hlt_abs
  have hmin_lb : zn - a < a * ((min ks (M - ks) : ℕ) : ℝ) := by
    rcases min_cases ks (M - ks) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
    · linarith
    · rw [Nat.cast_sub hkM.le]; linarith
  have hsup_ge : min ks (M - ks) ≤ torusInfDist M σ₀ (σ_S j) := by
    rw [← hcd_eq]
    exact Finset.le_sup
      (f := fun ν : Fin 4 ↦ torusCoordDist M (σ₀ ν) (σ_S j ν)) (Finset.mem_univ μ)
  have hinf_lb : zn - a < a * (torusInfDist M σ₀ (σ_S j) : ℝ) := by
    have hcast : ((min ks (M - ks) : ℕ) : ℝ) ≤ (torusInfDist M σ₀ (σ_S j) : ℝ) := by
      exact_mod_cast hsup_ge
    exact hmin_lb.trans_le (mul_le_mul_of_nonneg_left hcast ha.le)
  have hrp_ub : (r_pair : ℝ) * a ≤ 13 * zn / 16 := by
    dsimp only [r_pair, mcboPairBallRadius]
    have hfl := Nat.floor_le (by positivity : 0 ≤ (13 * zn / 16) / a)
    exact (mul_le_mul_of_nonneg_right hfl ha.le).trans_eq (div_mul_cancel₀ _ ha.ne')
  have hrl_ub : ((r_loc + 1 : ℕ) : ℝ) * a ≤ zn / 16 := by
    have hcast : ((r_loc + 1 : ℕ) : ℝ) ≤ ((r_loc + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hsum_lt_inf : r_pair + r_loc < torusInfDist M σ₀ (σ_S j) := by
    have hmul_lt : ((r_pair + r_loc : ℕ) : ℝ) * a < (torusInfDist M σ₀ (σ_S j) : ℝ) * a := by
      push_cast at hrl_ub ⊢
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hmul_lt ha.le)
  have htr := torusInfDist_triangle σ₀ e.1 (σ_S j)
  have he_near : torusInfDist M e.1 (σ_S j) ≤ r_loc := by
    rw [torusInfDist_symm]
    exact siteNear4D_imp_torusInfDist_le hnear
  unfold ballLinkPred at hball
  omega

private lemma ymExpect4D_finset_sum_mcbo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {ι : Type*} (S : Finset ι) (f : ι → (Link4D (cube4 M) → G) → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ ∑ i ∈ S, f i U) =
      ∑ i ∈ S, ymExpect4D G s β (cube4 M) (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ymExpect4D_const G hs β (cube4 M) 0
  | @insert a S' ha ih =>
    have hrew : (fun U : Link4D (cube4 M) → G ↦ ∑ i ∈ insert a S', f i U) =
        fun U ↦ f a U + ∑ i ∈ S', f i U := by
      funext U; exact Finset.sum_insert ha
    have hS'_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ ∑ i ∈ S', f i U) :=
      continuous_finsetSum S' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hrew, ymExpect4D_add G hs β (cube4 M)
      (F := f a) (F' := fun U ↦ ∑ i ∈ S', f i U)
      (hf a (Finset.mem_insert_self a S')) hS'_cont,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **`MCBO1b` (`latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect` — zero open
    hypotheses on the lattice measure):**
    Whenever all `n` spectator observables `φ_spec j (σ_spec j)` depend only on links outside
    `ballLinkPred M r_pair σ₀`, the `(n + 2)`-point lattice OPE discrepancy equals the complex
    expectation of `(∏ j, φ_spec j (σ_spec j)) * mcboBallCondOPEDefect`. -/
theorem latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect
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
        Complex.I * ((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im) : ℝ) : ℂ) := by
  intro G_ext D_op
  have hG_cont : Continuous G_ext := continuous_finsetProd Finset.univ fun j _ ↦ hspec_cont j
  have hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      G_ext U₁ = G_ext U₂ := fun U₁ U₂ hU ↦
    Finset.prod_congr rfl fun j _ ↦ hspec_ext j U₁ U₂ hU
  have hpair_eq : ymExpect4D G s β (cube4 M) (fun U ↦ (φ_a σ_L U * φ_b σ_R U) * G_ext U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ G_ext U * ballCondExpect G s β M r_pair σ₀
          (fun V ↦ φ_a σ_L V * φ_b σ_R V) U) := by
    have hcomm : (fun U ↦ (φ_a σ_L U * φ_b σ_R U) * G_ext U) =
        fun U ↦ G_ext U * (φ_a σ_L U * φ_b σ_R U) := funext fun _ ↦ mul_comm _ _
    rw [hcomm]
    exact ymExpect4D_mul_ballCondExpect_eq G hs β σ₀ hG_cont (ha_cont.mul hb_cont) hG_ext
  have hope_eq : ∀ k : Fin K,
      ymExpect4D G s β (cube4 M) (fun U ↦ φ_ope k σ_C U * G_ext U) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ G_ext U * ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) U) := fun k ↦ by
    have hcomm : (fun U ↦ φ_ope k σ_C U * G_ext U) = fun U ↦ G_ext U * φ_ope k σ_C U :=
      funext fun _ ↦ mul_comm _ _
    rw [hcomm]
    exact ymExpect4D_mul_ballCondExpect_eq G hs β σ₀ hG_cont (hope_cont k) hG_ext
  set C_ab := ballCondExpect G s β M r_pair σ₀ (fun V ↦ φ_a σ_L V * φ_b σ_R V)
  set C_k : Fin K → (Link4D (cube4 M) → G) → ℝ :=
    fun k ↦ ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C)
  have hCab_cont : Continuous C_ab :=
    (continuous_ballCondExpect G hs β M r_pair σ₀ (ha_cont.mul hb_cont)).2
  have hCk_cont : ∀ k : Fin K, Continuous (C_k k) := fun k ↦
    (continuous_ballCondExpect G hs β M r_pair σ₀ (hope_cont k)).2
  have hre_pt : (fun U ↦ G_ext U * (D_op U).re) =
      fun U ↦ G_ext U * C_ab U -
        (c_id.re * G_ext U + ∑ k : Fin K, (c_ope k).re * (G_ext U * C_k k U)) := by
    funext U
    dsimp only [D_op, mcboBallCondOPEDefect, C_ab, C_k]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hsm : G_ext U * ∑ k : Fin K, (c_ope k).re * C_k k U =
        ∑ k : Fin K, (c_ope k).re * (G_ext U * C_k k U) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have him_pt : (fun U ↦ G_ext U * (D_op U).im) =
      fun U ↦ -(c_id.im * G_ext U + ∑ k : Fin K, (c_ope k).im * (G_ext U * C_k k U)) := by
    funext U
    dsimp only [D_op, mcboBallCondOPEDefect, C_ab, C_k]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, mul_zero, zero_add]
    have hsm : G_ext U * ∑ k : Fin K, (c_ope k).im * C_k k U =
        ∑ k : Fin K, (c_ope k).im * (G_ext U * C_k k U) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hterm_re_cont : ∀ k : Fin K, Continuous (fun U ↦ (c_ope k).re * (G_ext U * C_k k U)) :=
    fun k ↦ continuous_const.mul (hG_cont.mul (hCk_cont k))
  have hterm_im_cont : ∀ k : Fin K, Continuous (fun U ↦ (c_ope k).im * (G_ext U * C_k k U)) :=
    fun k ↦ continuous_const.mul (hG_cont.mul (hCk_cont k))
  have hsum_re : ymExpect4D G s β (cube4 M)
      (fun U ↦ ∑ k : Fin K, (c_ope k).re * (G_ext U * C_k k U)) =
      ∑ k : Fin K, (c_ope k).re * ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_k k U) := by
    rw [ymExpect4D_finset_sum_mcbo hs β M Finset.univ
      (fun k U ↦ (c_ope k).re * (G_ext U * C_k k U)) (fun k _ ↦ hterm_re_cont k)]
    exact Finset.sum_congr rfl fun k _ ↦
      ymExpect4D_const_mul G s β (cube4 M) (c_ope k).re (fun U ↦ G_ext U * C_k k U)
  have hsum_im : ymExpect4D G s β (cube4 M)
      (fun U ↦ ∑ k : Fin K, (c_ope k).im * (G_ext U * C_k k U)) =
      ∑ k : Fin K, (c_ope k).im * ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_k k U) := by
    rw [ymExpect4D_finset_sum_mcbo hs β M Finset.univ
      (fun k U ↦ (c_ope k).im * (G_ext U * C_k k U)) (fun k _ ↦ hterm_im_cont k)]
    exact Finset.sum_congr rfl fun k _ ↦
      ymExpect4D_const_mul G s β (cube4 M) (c_ope k).im (fun U ↦ G_ext U * C_k k U)
  have hre_exp : ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).re) =
      ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_ab U) -
        (c_id.re * ymExpect4D G s β (cube4 M) G_ext +
          ∑ k : Fin K, (c_ope k).re *
            ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_k k U)) := by
    rw [hre_pt,
      ymExpect4D_sub G hs β (cube4 M)
        (F := fun U ↦ G_ext U * C_ab U)
        (F' := fun U ↦ c_id.re * G_ext U + ∑ k : Fin K, (c_ope k).re * (G_ext U * C_k k U))
        (hG_cont.mul hCab_cont)
        ((continuous_const.mul hG_cont).add
          (continuous_finsetSum Finset.univ fun k _ ↦ hterm_re_cont k)),
      ymExpect4D_add G hs β (cube4 M)
        (F := fun U ↦ c_id.re * G_ext U)
        (F' := fun U ↦ ∑ k : Fin K, (c_ope k).re * (G_ext U * C_k k U))
        (continuous_const.mul hG_cont)
        (continuous_finsetSum Finset.univ fun k _ ↦ hterm_re_cont k),
      ymExpect4D_const_mul G s β (cube4 M) c_id.re G_ext,
      hsum_re]
  have him_exp : ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im) =
      -(c_id.im * ymExpect4D G s β (cube4 M) G_ext +
          ∑ k : Fin K, (c_ope k).im *
            ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_k k U)) := by
    rw [him_pt,
      ymExpect4D_neg G s β (cube4 M)
        (fun U ↦ c_id.im * G_ext U + ∑ k : Fin K, (c_ope k).im * (G_ext U * C_k k U)),
      ymExpect4D_add G hs β (cube4 M)
        (F := fun U ↦ c_id.im * G_ext U)
        (F' := fun U ↦ ∑ k : Fin K, (c_ope k).im * (G_ext U * C_k k U))
        (continuous_const.mul hG_cont)
        (continuous_finsetSum Finset.univ fun k _ ↦ hterm_im_cont k),
      ymExpect4D_const_mul G s β (cube4 M) c_id.im G_ext,
      hsum_im]
  rw [hpair_eq, Finset.sum_congr rfl fun k _ ↦ by rw [hope_eq k]]
  rw [hre_exp, him_exp]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_sum,
      mul_zero, zero_mul, sub_zero]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.im_sum,
      mul_zero, one_mul, zero_add]
    ring

/-! ## Section 2 (`MCBO2`): Norm Reduction & Large-Field Exponential Decay Killer -/

/-- **`MCBO2a` (`abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect`):**
    Bounds the complex `(n + 2)`-point lattice OPE discrepancy by
    `2 * E[|∏_j φ_spec j| * ‖mcboBallCondOPEDefect‖]`. -/
theorem abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect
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
          ‖mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K c_ope φ_ope σ_C W‖) := by
  rw [latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect hs β σ₀ σ_L σ_R σ_C σ_spec
    φ_a φ_b φ_ope φ_spec c_id c_ope ha_cont hb_cont hope_cont hspec_cont hspec_ext]
  set G_ext : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ∏ j : Fin n, φ_spec j (σ_spec j) U
  set D_op : (Link4D (cube4 M) → G) → ℂ :=
    mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K c_ope φ_ope σ_C
  have hG_cont : Continuous G_ext := continuous_finsetProd Finset.univ fun j _ ↦ hspec_cont j
  have hD_cont : Continuous D_op := by
    unfold D_op mcboBallCondOPEDefect
    refine ((Complex.continuous_ofReal.comp
      (continuous_ballCondExpect G hs β M r_pair σ₀ (ha_cont.mul hb_cont)).2).sub
      continuous_const).sub (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_ballCondExpect G hs β M r_pair σ₀ (hope_cont k)).2)
  have hmaj_cont : Continuous (fun W ↦ |G_ext W| * ‖D_op W‖) := hG_cont.abs.mul hD_cont.norm
  have hre_cont : Continuous (fun W ↦ G_ext W * (D_op W).re) :=
    hG_cont.mul (Complex.continuous_re.comp hD_cont)
  have him_cont : Continuous (fun W ↦ G_ext W * (D_op W).im) :=
    hG_cont.mul (Complex.continuous_im.comp hD_cont)
  have habs_exp_le : ∀ {F : (Link4D (cube4 M) → G) → ℝ}, Continuous F →
      (∀ W, |F W| ≤ |G_ext W| * ‖D_op W‖) →
      |ymExpect4D G s β (cube4 M) F| ≤
        ymExpect4D G s β (cube4 M) (fun W ↦ |G_ext W| * ‖D_op W‖) := by
    intro F hF hpt
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hm := ymExpect4D_mono G hs β (cube4 M)
        (F := fun W ↦ -(|G_ext W| * ‖D_op W‖)) (F' := F)
        hmaj_cont.neg hF fun W ↦ (abs_le.mp (hpt W)).1
      rwa [ymExpect4D_neg G s β (cube4 M) (fun W ↦ |G_ext W| * ‖D_op W‖)] at hm
    · exact ymExpect4D_mono G hs β (cube4 M)
        hF hmaj_cont fun W ↦ (abs_le.mp (hpt W)).2
  have hre_le : |ymExpect4D G s β (cube4 M) (fun W ↦ G_ext W * (D_op W).re)| ≤
      ymExpect4D G s β (cube4 M) (fun W ↦ |G_ext W| * ‖D_op W‖) :=
    habs_exp_le hre_cont fun W ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (D_op W)) (abs_nonneg _)
  have him_le : |ymExpect4D G s β (cube4 M) (fun W ↦ G_ext W * (D_op W).im)| ≤
      ymExpect4D G s β (cube4 M) (fun W ↦ |G_ext W| * ‖D_op W‖) :=
    habs_exp_le him_cont fun W ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (D_op W)) (abs_nonneg _)
  calc ‖((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).re) : ℝ) : ℂ) +
          Complex.I * ((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im) : ℝ) : ℂ)‖
      ≤ ‖((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).re) : ℝ) : ℂ)‖ +
          ‖Complex.I *
            ((ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).re)| +
          |ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im)| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * ymExpect4D G s β (cube4 M) (fun W ↦ |G_ext W| * ‖D_op W‖) := by linarith

private lemma pow_mul_exp_neg_le_inv_mcbo {t : ℝ} (ht : 0 < t) (D : ℕ) :
    t ^ D * Real.exp (-t) ≤ ((D + 1 : ℝ) ^ (D + 1)) * t⁻¹ := by
  set S : ℝ := (D + 1 : ℝ)
  have hS_pos : 0 < S := by positivity
  have h1 : t / S ≤ Real.exp (t / S) := by
    linarith [Real.add_one_le_exp (t / S)]
  have h2 : (t / S) ^ (D + 1) ≤ (Real.exp (t / S)) ^ (D + 1) :=
    pow_le_pow_left₀ (div_nonneg ht.le hS_pos.le) h1 (D + 1)
  have hexp_pow : (Real.exp (t / S)) ^ (D + 1) = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [S]
    push_cast
    field_simp [hS_pos.ne']
  rw [hexp_pow, div_pow] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos (Real.exp_pos (-t)) (inv_pos.mpr ht)).le
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_pos hS_pos (D + 1)).le
  have hlhs : S ^ (D + 1) * (t ^ (D + 1) / S ^ (D + 1) * (Real.exp (-t) * t⁻¹)) =
      t ^ D * Real.exp (-t) := by
    rw [pow_succ]
    field_simp [hS_pos.ne', ht.ne']
    ring
  have hrhs : S ^ (D + 1) * (Real.exp t * (Real.exp (-t) * t⁻¹)) = S ^ (D + 1) * t⁻¹ := by
    have he1 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc S ^ (D + 1) * (Real.exp t * (Real.exp (-t) * t⁻¹))
        = S ^ (D + 1) * ((Real.exp t * Real.exp (-t)) * t⁻¹) := by ring
      _ = S ^ (D + 1) * t⁻¹ := by rw [he1, one_mul]
  linarith

/-- **`MCBO2b` (`pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero`):**
    For every `0 < ℓ_conf`, `0 < γ_lf`, `0 < z_norm`, `[NeZero M₁]`, and polynomial exponent
    `D_pow : ℕ`, `(twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ D_pow * exp(-γ_lf * r_pair(m)) → 0`. -/
theorem pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero
    {ℓ_conf γ_lf z_norm : ℝ} (hℓ : 0 < ℓ_conf) (hγ : 0 < γ_lf) (hz : 0 < z_norm)
    (M₁ : ℕ) [NeZero M₁] (D_pow : ℕ) :
    Tendsto
      (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ D_pow *
        Real.exp (-(γ_lf * (mcboPairBallRadius z_norm (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))
      atTop (𝓝 0) := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hsp := twoLoopSpacing_properties hℓ hM₁
  set κ : ℝ := γ_lf * (13 * z_norm / 16)
  have hκ_pos : 0 < κ := by positivity
  set C_pref : ℝ := κ⁻¹ ^ D_pow * Real.exp γ_lf * ((D_pow + 1 : ℝ) ^ (D_pow + 1))
  have hmaj_zero : Tendsto
      (fun m : ℕ ↦ (C_pref * κ⁻¹) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
    have h0 := hsp.2.2.2.const_mul (C_pref * κ⁻¹)
    rwa [mul_zero] at h0
  refine squeeze_zero
    (fun m ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) D_pow) (Real.exp_pos _).le)
    (fun m ↦ ?_) hmaj_zero
  set a_m : ℝ := twoLoopSpacing ℓ_conf M₁ m
  have ha_pos : 0 < a_m := hsp.1 m
  set t_m : ℝ := κ * a_m⁻¹
  have ht_pos : 0 < t_m := mul_pos hκ_pos (inv_pos.mpr ha_pos)
  have hfl_gt : (13 * z_norm / 16) / a_m - 1 ≤ (mcboPairBallRadius z_norm a_m : ℝ) := by
    unfold mcboPairBallRadius
    linarith [Nat.lt_floor_add_one ((13 * z_norm / 16) / a_m)]
  have hexp_le : Real.exp (-(γ_lf * (mcboPairBallRadius z_norm a_m : ℝ))) ≤
      Real.exp γ_lf * Real.exp (-t_m) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htm_eq : t_m = γ_lf * ((13 * z_norm / 16) / a_m) := by
      dsimp only [t_m, κ, div_eq_mul_inv]; ring
    nlinarith
  have hainv_eq : a_m⁻¹ ^ D_pow = κ⁻¹ ^ D_pow * t_m ^ D_pow := by
    dsimp only [t_m]
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hκ_pos.ne', one_pow, one_mul]
  calc a_m⁻¹ ^ D_pow * Real.exp (-(γ_lf * (mcboPairBallRadius z_norm a_m : ℝ)))
      ≤ (κ⁻¹ ^ D_pow * t_m ^ D_pow) * (Real.exp γ_lf * Real.exp (-t_m)) := by
        rw [hainv_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (κ⁻¹ ^ D_pow * Real.exp γ_lf) * (t_m ^ D_pow * Real.exp (-t_m)) := by ring
    _ ≤ (κ⁻¹ ^ D_pow * Real.exp γ_lf) * (((D_pow + 1 : ℝ) ^ (D_pow + 1)) * t_m⁻¹) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_inv_mcbo ht_pos D_pow) (by positivity)
    _ = (C_pref * κ⁻¹) * a_m := by
        have hinv : t_m⁻¹ = κ⁻¹ * a_m := by
          dsimp only [t_m]; rw [mul_inv, inv_inv]
        rw [hinv]
        dsimp only [C_pref]
        ring

/-! ## Section 3 (`MCBO3`): Complete `hsite_ope_sc` Synthesis from Zero-Spectator `G_ball` OPE -/

private lemma abs_centredShiftScale_le_mcbo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (Z β : ℝ) (M : ℕ) [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ U, |ψ 0 U| ≤ B)
    (σ : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    |centredShiftScale s Z β (cube4 M) ψ σ U| ≤ 2 * |Z| * B := by
  have _ := hB_nn
  have hψ_all : ∀ (y : Site4D (cube4 M)) (V : Link4D (cube4 M) → G), |ψ y V| ≤ B := by
    intro y V
    have hsh := hψ_shift y (-y) V
    rw [add_neg_cancel] at hsh
    rw [← hsh]
    exact hB (shiftConfig (-y) V)
  have hmean_le : |fieldMean s β (cube4 M) ψ| ≤ B :=
    abs_ymExpect4D_le G hs β (cube4 M) (hψ_cont 0) hB
  unfold centredShiftScale aff
  rw [abs_mul]
  have hdiff : |ψ σ U - fieldMean s β (cube4 M) ψ| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hψ_all σ U, hB_nn])
  calc |Z| * |ψ σ U - fieldMean s β (cube4 M) ψ|
      ≤ |Z| * (2 * B) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg Z)
    _ = 2 * |Z| * B := by ring

/-- **`MCBO3` (`hsite_ope_sc_of_zeroSpectator_ballCondOPEDefect`):**
    Produces the exact `hsite_ope_sc` short-distance OPE kernel signature of
    `MultiChannelCurvedUVAndOPEDischarge4D.lean` (`MCUV4c`) and `SubExpMGFFourLayerMasterWeld4D`
    from:
    1. Zero-spectator (`n = 0`) single-ball conditional OPE accuracy `hball_ope` restricted
       strictly to a measurable small-field ball event `G_ball m_idx x₀ z` (never `Set.univ`);
    2. Exponential large-field complement decay `hlf_ball` at rate `γ_lf > 0`;
    3. Uniform `L¹` spectator moment bounds `M_spec` on `offDiagShell4D n δ_spec`. -/
theorem hsite_ope_sc_of_zeroSpectator_ballCondOPEDefect
    {E_ope : OPERemainderExponent4D}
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
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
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
                max 0 (C_ball a b K_ord x₀) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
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
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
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
            max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
              |ε_ope m_idx| := by
  intro C_ope a b K_ord n γs x₀ z δ_spec ρ _R_pkt hδ_pos _hRpkt hz_pos hz_min hρ_pos h4ρ hρ_pow
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hir := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  obtain ⟨G_ball, C_lf_ball, ε_ball, hClf_nn, hε_ball_zero, hG_meas, hev_ball⟩ :=
    hball_ope a b K_ord x₀ z ρ hz_pos (hz_min.trans (min_le_left _ _)) hρ_pos h4ρ hρ_pow
  have hev_spec := hM_spec n γs hδ_pos
  have hev_small : ∀ᶠ m : ℕ in atTop,
      (16 * (r_max_sc m + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ euclidNorm4 z := by
    have hlim : Tendsto (fun m : ℕ ↦
        16 * ((r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) +
          64 * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
      have h1 := (hrmax_zero.const_mul 16).add (hsp.2.2.2.const_mul 64)
      rwa [mul_zero, mul_zero, add_zero] at h1
    filter_upwards [hlim.eventually (eventually_le_nhds hz_pos)] with m hm
    push_cast
    linarith
  have hev_box : ∀ᶠ m : ℕ in atTop,
      8 * euclidNorm4 z ≤ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
    hir.eventually_ge_atTop (8 * euclidNorm4 z)
  have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ 1 :=
    hsp.2.2.2.eventually (eventually_le_nhds zero_lt_one)
  set D_ab : ℕ := fullChanDim4D (embedTag4D a) + fullChanDim4D (embedTag4D b)
  set D_ope : ℕ := Finset.univ.sup (fun k_idx : Fin K_ord ↦ fullChanDim4D (opeBasis a b K_ord
      k_idx))
  set D_spec : ℕ := ∑ j : Fin n, fullChanDim4D (γs j)
  set D_tot : ℕ := max D_ab D_ope + D_spec
  set B_chan : FullChannelIdx4D → ℝ := fun α ↦ 2 * |c_amp α| * B_raw α
  set B_spec_const : ℝ := ∏ j : Fin n, B_chan (γs j)
  set B_def_const : ℝ :=
    B_chan (embedTag4D a) * B_chan (embedTag4D b) + ‖cid_G a b z‖ +
      ∑ k_idx : Fin K_ord, ‖wilsonC a b K_ord k_idx z‖ * B_chan (opeBasis a b K_ord k_idx)
  set M_sp : ℝ := max 0 (M_spec n γs δ_spec)
  let tailSeq : ℕ → ℝ := fun m ↦
    (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ D_tot *
      Real.exp (-(γ_lf * (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))
  let ε_ope : ℕ → ℝ := fun m ↦
    2 * |ε_ball m| * M_sp + 2 * (B_spec_const * B_def_const) * C_lf_ball * tailSeq m
  have htail_zero : Tendsto tailSeq atTop (𝓝 0) :=
    pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero hℓ hγ_lf hz_pos M₁ D_tot
  have hε_ope_zero : Tendsto ε_ope atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 2 * |ε_ball m| * M_sp) atTop (𝓝 0) := by
      have ha0 := ((hε_ball_zero.abs).const_mul 2).mul_const M_sp
      rwa [abs_zero, mul_zero, zero_mul] at ha0
    have h2 : Tendsto
        (fun m : ℕ ↦ 2 * (B_spec_const * B_def_const) * C_lf_ball * tailSeq m) atTop (𝓝 0) := by
      have hb0 := htail_zero.const_mul (2 * (B_spec_const * B_def_const) * C_lf_ball)
      rwa [mul_zero] at hb0
    have hsum := h1.add h2
    rwa [add_zero] at hsum
  refine ⟨ε_ope, hε_ope_zero, ?_⟩
  filter_upwards [hev_ball, hev_spec, hev_small, hev_box, hev_a1] with
    m_idx hm_ball hm_spec hm_small hm_box hm_a1
  intro M_m a_m φ_m x _hx_sh _hx_pkt hx_bl hx0 hx1 hx_sp_ctr hx_sp_pair
  have ha_pos : 0 < a_m := hsp.1 m_idx
  have hainv_ge1 : (1 : ℝ) ≤ a_m⁻¹ := (one_le_inv₀ ha_pos).mpr hm_a1
  set r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
  set σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
  set σ_L := idxSite (cube4 M_m) (cellIdx a_m (n + 2) x 0)
  set σ_R := idxSite (cube4 M_m) (cellIdx a_m (n + 2) x 1)
  set y_ctr : SpacetimeN (n + 1) := Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)
  set y_spec : SpacetimeN n := fun j ↦ x j.succ.succ
  set σ_C := idxSite (cube4 M_m) (cellIdx a_m (n + 1) y_ctr 0)
  set σ_S : Fin n → Site4D (cube4 M_m) := fun j ↦ idxSite (cube4 M_m) (cellIdx a_m n y_spec j)
  have hsep := mcbo_pairBall_torus_separation ha_pos hδ_pos hz_pos
    (hz_min.trans (min_le_right _ _)) hρ_pos h4ρ hm_small hm_box hx_bl hx0 hx1 hx_sp_ctr
  have hφ_cont : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M_m)), Continuous (φ_m α σ) :=
    fun α σ ↦ continuous_const.mul ((hψ_cont α m_idx σ).sub continuous_const)
  have hφ_bdd : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M_m))
      (W : Link4D (cube4 M_m) → G_sc),
      |φ_m α σ W| ≤ B_chan α * a_m⁻¹ ^ fullChanDim4D α := by
    intro α σ W
    have hb := abs_centredShiftScale_le_mcbo F_sc.continuous_wilsonPlaq
      (c_amp α * a_m⁻¹ ^ fullChanDim4D α) (β_sc m_idx) M_m (hψ_cont α m_idx) (hψ_shift α m_idx)
      (hB_raw_nn α) (hψ_bdd α m_idx) σ W
    have hpow_pos : (0 : ℝ) ≤ a_m⁻¹ ^ fullChanDim4D α := by positivity
    rw [abs_mul, abs_of_nonneg hpow_pos] at hb
    calc |φ_m α σ W| ≤ 2 * (|c_amp α| * a_m⁻¹ ^ fullChanDim4D α) * B_raw α := hb
      _ = B_chan α * a_m⁻¹ ^ fullChanDim4D α := by dsimp only [B_chan]; ring
  have hspec_ext : ∀ (j : Fin n) (U₁ U₂ : Link4D (cube4 M_m) → G_sc),
      (∀ e : Link4D (cube4 M_m), ¬ ballLinkPred M_m r_pair σ₀ e → U₁ e = U₂ e) →
      φ_m (γs j) (σ_S j) U₁ = φ_m (γs j) (σ_S j) U₂ := by
    intro j U₁ U₂ hU
    dsimp only [φ_m, centredShiftScale, aff]
    congr 1; congr 1
    exact hψ_loc (γs j) m_idx (σ_S j) U₁ U₂ fun e hnear ↦ hU e (hsep.2.2.2 j e hnear)
  have hlhs_eq :
      ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
          (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
            (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i)) x : ℝ) : ℂ) -
        (cid_G a b z *
            ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
              (fun j ↦ φ_m (γs j)) y_spec : ℝ) : ℂ) +
          ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
            ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
              (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                Fin (n + 1) → FullChannelIdx4D) i)) y_ctr : ℝ) : ℂ)) =
      ((ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
          (fun U ↦ (φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) *
            ∏ j : Fin n, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ) -
        (cid_G a b z * ((ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            (fun U ↦ ∏ j : Fin n, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ) +
          ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
            ((ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
              (fun U ↦ φ_m (opeBasis a b K_ord k_idx) σ_C U *
                ∏ j : Fin n, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ)) := by
    have hA : latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
        (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
          (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i)) x =
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
          (fun U ↦ (φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) *
            ∏ j : Fin n, φ_m (γs j) (σ_S j) U) := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      refine congrArg _ (funext fun U ↦ ?_)
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (mul_assoc _ _ _).symm
    have hB : latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
        (fun j ↦ φ_m (γs j)) y_spec =
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
          (fun U ↦ ∏ j : Fin n, φ_m (γs j) (σ_S j) U) := rfl
    have hC : ∀ k_idx : Fin K_ord,
        latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
          (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
            Fin (n + 1) → FullChannelIdx4D) i)) y_ctr =
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
          (fun U ↦ φ_m (opeBasis a b K_ord k_idx) σ_C U *
            ∏ j : Fin n, φ_m (γs j) (σ_S j) U) := by
      intro k_idx
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      refine congrArg _ (funext fun U ↦ ?_)
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [hA, hB]
    simp only [hC]
  rw [hlhs_eq]
  have hstep1 := abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect
    F_sc.continuous_wilsonPlaq (β_sc m_idx) σ₀ σ_L σ_R σ_C σ_S
    (φ_m (embedTag4D a)) (φ_m (embedTag4D b))
    (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx)) (fun j ↦ φ_m (γs j))
    (cid_G a b z) (fun k_idx ↦ wilsonC a b K_ord k_idx z)
    (hφ_cont (embedTag4D a) σ_L) (hφ_cont (embedTag4D b) σ_R)
    (fun k_idx ↦ hφ_cont (opeBasis a b K_ord k_idx) σ_C)
    (fun j ↦ hφ_cont (γs j) (σ_S j)) hspec_ext
  set G_ext : (Link4D (cube4 M_m) → G_sc) → ℝ := fun W ↦ ∏ j : Fin n, φ_m (γs j) (σ_S j) W
  set D_op : (Link4D (cube4 M_m) → G_sc) → ℂ :=
    mcboBallCondOPEDefect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
      (φ_m (embedTag4D a)) σ_L (φ_m (embedTag4D b)) σ_R
      (cid_G a b z) K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
      (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx)) σ_C
  set B_good : ℝ := max 0 (C_ball a b K_ord x₀) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
    |ε_ball m_idx|
  set B_bad : ℝ := (B_spec_const * B_def_const) * a_m⁻¹ ^ D_tot
  have hB_chan_nn : ∀ α, 0 ≤ B_chan α := fun α ↦ by
    dsimp only [B_chan]; exact mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (hB_raw_nn α)
  have hG_bdd : ∀ W, |G_ext W| ≤ B_spec_const * a_m⁻¹ ^ D_spec := by
    intro W
    dsimp only [G_ext, B_spec_const, D_spec]
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hφ_bdd (γs j) (σ_S j) W
  have hD_bdd : ∀ W, ‖D_op W‖ ≤ B_def_const * a_m⁻¹ ^ max D_ab D_ope := by
    intro W
    dsimp only [D_op, mcboBallCondOPEDefect]
    have hp_le : |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
        (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W| ≤
        (B_chan (embedTag4D a) * B_chan (embedTag4D b)) * a_m⁻¹ ^ max D_ab D_ope := by
      have h1 := abs_ballCondExpect_le G_sc F_sc.continuous_wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
        ((hφ_cont (embedTag4D a) σ_L).mul (hφ_cont (embedTag4D b) σ_R))
        (B := (B_chan (embedTag4D a) * B_chan (embedTag4D b)) * a_m⁻¹ ^ D_ab)
        (fun U ↦ by
          rw [Pi.mul_apply, abs_mul]
          calc |φ_m (embedTag4D a) σ_L U| * |φ_m (embedTag4D b) σ_R U|
              ≤ (B_chan (embedTag4D a) * a_m⁻¹ ^ fullChanDim4D (embedTag4D a)) *
                  (B_chan (embedTag4D b) * a_m⁻¹ ^ fullChanDim4D (embedTag4D b)) :=
                mul_le_mul (hφ_bdd _ _ U) (hφ_bdd _ _ U) (abs_nonneg _)
                  (mul_nonneg (hB_chan_nn _) (by positivity))
            _ = (B_chan (embedTag4D a) * B_chan (embedTag4D b)) * a_m⁻¹ ^ D_ab := by
                dsimp only [D_ab]; rw [pow_add]; ring) W
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hainv_ge1 (le_max_left D_ab D_ope))
        (mul_nonneg (hB_chan_nn _) (hB_chan_nn _)))
    have hcid_le : ‖cid_G a b z‖ ≤ ‖cid_G a b z‖ * a_m⁻¹ ^ max D_ab D_ope := by
      have hp1 : (1 : ℝ) ≤ a_m⁻¹ ^ max D_ab D_ope := one_le_pow₀ hainv_ge1
      nlinarith [norm_nonneg (cid_G a b z)]
    have hsum_le : ‖∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
        ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
          (φ_m (opeBasis a b K_ord k_idx) σ_C) W : ℝ) : ℂ)‖ ≤
        (∑ k_idx : Fin K_ord, ‖wilsonC a b K_ord k_idx z‖ *
          B_chan (opeBasis a b K_ord k_idx)) * a_m⁻¹ ^ max D_ab D_ope := by
      calc ‖∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
              ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (φ_m (opeBasis a b K_ord k_idx) σ_C) W : ℝ) : ℂ)‖
          ≤ ∑ k_idx : Fin K_ord, ‖wilsonC a b K_ord k_idx z *
              ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (φ_m (opeBasis a b K_ord k_idx) σ_C) W : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k_idx : Fin K_ord, (‖wilsonC a b K_ord k_idx z‖ *
              B_chan (opeBasis a b K_ord k_idx)) * a_m⁻¹ ^ max D_ab D_ope := by
            refine Finset.sum_le_sum fun k_idx _ ↦ ?_
            rw [norm_mul, Complex.norm_real, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hk_le := abs_ballCondExpect_le G_sc F_sc.continuous_wilsonPlaq (β_sc m_idx)
              M_m r_pair σ₀ (hφ_cont (opeBasis a b K_ord k_idx) σ_C)
              (hφ_bdd (opeBasis a b K_ord k_idx) σ_C) W
            have hsup : fullChanDim4D (opeBasis a b K_ord k_idx) ≤ max D_ab D_ope :=
              (Finset.le_sup (f := fun j : Fin K_ord ↦ fullChanDim4D (opeBasis a b K_ord j))
                (Finset.mem_univ k_idx)).trans (le_max_right D_ab D_ope)
            exact hk_le.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hainv_ge1 hsup) (hB_chan_nn _))
        _ = (∑ k_idx : Fin K_ord, ‖wilsonC a b K_ord k_idx z‖ *
              B_chan (opeBasis a b K_ord k_idx)) * a_m⁻¹ ^ max D_ab D_ope := by
            rw [Finset.sum_mul]
    calc ‖((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
              (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W : ℝ) : ℂ) -
            cid_G a b z -
            ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
              ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (φ_m (opeBasis a b K_ord k_idx) σ_C) W : ℝ) : ℂ)‖
        ≤ |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
              (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W| +
            ‖cid_G a b z‖ +
            ‖∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
              ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (φ_m (opeBasis a b K_ord k_idx) σ_C) W : ℝ) : ℂ)‖ := by
          have h1 := norm_sub_le
            (((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W : ℝ) : ℂ) -
              cid_G a b z)
            (∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
              ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (φ_m (opeBasis a b K_ord k_idx) σ_C) W : ℝ) : ℂ))
          have h2 := norm_sub_le
            ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W : ℝ) : ℂ)
            (cid_G a b z)
          rw [Complex.norm_real, Real.norm_eq_abs] at h2
          linarith
      _ ≤ B_def_const * a_m⁻¹ ^ max D_ab D_ope := by
          dsimp only [B_def_const]; linarith
  have hpt_split : ∀ W : Link4D (cube4 M_m) → G_sc,
      |G_ext W| * ‖D_op W‖ ≤
        B_good * |G_ext W| + B_bad * (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W := by
    intro W
    by_cases hW : W ∈ G_ball m_idx
    · have hgood_W := hm_ball.2 (x 0) (x 1) hx0 hx1 W hW
      have hind0 : (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 0 :=
        Set.indicator_of_notMem (fun hc ↦ ((Set.mem_compl_iff _ _).mp hc) hW) _
      rw [hind0, mul_zero, add_zero]
      have hcomm : B_good * |G_ext W| = |G_ext W| * B_good := mul_comm _ _
      rw [hcomm]
      exact mul_le_mul_of_nonneg_left hgood_W (abs_nonneg _)
    · have hind1 : (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 1 :=
        Set.indicator_of_mem hW _
      rw [hind1, mul_one]
      have hnonneg_good : 0 ≤ B_good * |G_ext W| := by
        dsimp only [B_good]; positivity
      have hprod_bad : |G_ext W| * ‖D_op W‖ ≤ B_bad := by
        have hBspec_nn : 0 ≤ B_spec_const := Finset.prod_nonneg fun j _ ↦ hB_chan_nn (γs j)
        calc |G_ext W| * ‖D_op W‖
            ≤ (B_spec_const * a_m⁻¹ ^ D_spec) * (B_def_const * a_m⁻¹ ^ max D_ab D_ope) :=
              mul_le_mul (hG_bdd W) (hD_bdd W) (norm_nonneg _) (by positivity)
          _ = B_bad := by
              dsimp only [B_bad, D_tot]; rw [pow_add]; ring
      linarith
  have hexp_split :
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) (fun W ↦ |G_ext W| * ‖D_op W‖) ≤
        B_good * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) (fun W ↦ |G_ext W|) +
          B_bad * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
    have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M_m)) := by
      unfold linkHaar4D; infer_instance
    have hZ_pos := wilsonPartition4D_pos G_sc F_sc.continuous_wilsonPlaq (β_sc m_idx) (cube4 M_m)
    unfold ymExpect4D
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m)
      F_sc.continuous_wilsonPlaq (β_sc m_idx)
    have hG_cont : Continuous G_ext :=
      continuous_finsetProd Finset.univ fun j _ ↦ hφ_cont (γs j) (σ_S j)
    have hD_cont : Continuous D_op := by
      unfold D_op mcboBallCondOPEDefect
      refine ((Complex.continuous_ofReal.comp
        (continuous_ballCondExpect G_sc F_sc.continuous_wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
          ((hφ_cont (embedTag4D a) σ_L).mul (hφ_cont (embedTag4D b) σ_R))).2).sub
        continuous_const).sub (continuous_finsetSum Finset.univ fun k_idx _ ↦ ?_)
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_ballCondExpect G_sc F_sc.continuous_wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
          (hφ_cont (opeBasis a b K_ord k_idx) σ_C)).2)
    have hint_L : Integrable
        (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * (|G_ext W| * ‖D_op W‖))
        (linkHaar4D G_sc (cube4 M_m)) :=
      (hB_cont.mul (hG_cont.abs.mul hD_cont.norm)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_R1 : Integrable
        (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * (B_good * |G_ext W|))
        (linkHaar4D G_sc (cube4 M_m)) :=
      (hB_cont.mul (continuous_const.mul hG_cont.abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_ind : Integrable
        (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W *
          (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W)
        (linkHaar4D G_sc (cube4 M_m)) := by
      refine (hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
        (hB_cont.aestronglyMeasurable.mul
          (aestronglyMeasurable_const.indicator (hG_meas m_idx).compl))
        (Eventually.of_forall fun W ↦ ?_)
      have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W := Real.exp_pos _
      by_cases hW : W ∈ (G_ball m_idx)ᶜ
      · rw [Set.indicator_of_mem hW, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
      · rw [Set.indicator_of_notMem hW, mul_zero, norm_zero]
        exact hw_pos.le
    have hint_R2 : Integrable
        (fun W ↦ B_bad * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W *
          (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W))
        (linkHaar4D G_sc (cube4 M_m)) := hint_ind.const_mul B_bad
    have hint_R12 : Integrable
        (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * (B_good * |G_ext W|) +
          B_bad * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W *
            (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W))
        (linkHaar4D G_sc (cube4 M_m)) := hint_R1.add hint_R2
    have hmono := integral_mono hint_L hint_R12 fun W ↦ by
      have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W := (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left (hpt_split W) hw_nn
      dsimp only
      linarith
    rw [integral_add hint_R1 hint_R2, integral_const_mul] at hmono
    have hpull1 : (∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * (B_good * |G_ext W|)
          ∂linkHaar4D G_sc (cube4 M_m)) =
        B_good * ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * |G_ext W|
          ∂linkHaar4D G_sc (cube4 M_m) := by
      have hrew : (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W *
            (B_good * |G_ext W|)) =
          fun W ↦ B_good * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * |G_ext W|) :=
        funext fun _ ↦ by ring
      rw [hrew, integral_const_mul]
    linarith
  have hy_spec_sh : y_spec ∈ offDiagShell4D n δ_spec := fun i j hij ↦ hx_sp_pair i j hij
  have hy_spec_bl : y_spec ∈ ballN n ((M_m : ℝ) * a_m / 4) := fun j ↦ hx_bl j.succ.succ
  have hM_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) (fun W ↦ |G_ext W|) ≤
      M_sp := hm_spec y_spec hy_spec_sh hy_spec_bl
  have hBgood_nn : 0 ≤ B_good := by dsimp only [B_good]; positivity
  have hBbad_nn : 0 ≤ B_bad := by
    dsimp only [B_bad]
    have hBsp_nn : 0 ≤ B_spec_const := Finset.prod_nonneg fun j _ ↦ hB_chan_nn (γs j)
    have hBdf_nn : 0 ≤ B_def_const := by
      dsimp only [B_def_const]
      refine add_nonneg (add_nonneg (mul_nonneg (hB_chan_nn _) (hB_chan_nn _)) (norm_nonneg _)) ?_
      exact Finset.sum_nonneg fun k_idx _ ↦ mul_nonneg (norm_nonneg _) (hB_chan_nn _)
    positivity
  have hCope_nn : 0 ≤ C_ope a b K_ord n γs x₀ δ_spec := by
    dsimp only [C_ope]; positivity
  have hε_nn : 0 ≤ ε_ope m_idx := by
    dsimp only [ε_ope, tailSeq]
    have hBsp_nn : 0 ≤ B_spec_const := Finset.prod_nonneg fun j _ ↦ hB_chan_nn (γs j)
    have hBdf_nn : 0 ≤ B_def_const := by
      dsimp only [B_def_const]
      refine add_nonneg (add_nonneg (mul_nonneg (hB_chan_nn _) (hB_chan_nn _)) (norm_nonneg _)) ?_
      exact Finset.sum_nonneg fun k_idx _ ↦ mul_nonneg (norm_nonneg _) (hB_chan_nn _)
    positivity
  rw [max_eq_right hCope_nn, abs_of_nonneg hε_nn]
  have htail_eq : B_bad * (C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ)))) =
      (B_spec_const * B_def_const) * C_lf_ball * tailSeq m_idx := by
    dsimp only [B_bad, tailSeq, a_m, r_pair]; ring
  have h1 := mul_le_mul_of_nonneg_left hM_le hBgood_nn
  have h2 := mul_le_mul_of_nonneg_left hm_ball.1 hBbad_nn
  dsimp only [B_good, C_ope, ε_ope] at h1 ⊢
  linarith

/-! ## Section 4 (`MCBO4`): Zero-Open-Hypothesis Controls & Overlap Shell Foil -/

/-- **`MCBO4` (`mcbo_haar_betaZero_exact_cluster_and_overlap_foil` — zero open hypotheses):**
    1. On `linkHaar4D SU2Group (cube4 4)` (`β = 0`), the `K = 0` identity-channel conditional ball
       OPE defect of unit observables equals `0` identically (`ymExpect4D = 0`).
    2. For `x₀ = 0, z = ![2, 0, 0, 0]` (`|z| = 2`), weakening `4 * ρ ≤ |z|` to `ρ = 1 = |z| / 2`
       admits the coincident configuration `x = ![0, 0]` inside both `ρ`-balls around `x₀ ± z / 2`
       while violating `offDiagShell4D 2 (|z| / 2)`. -/
theorem mcbo_haar_betaZero_exact_cluster_and_overlap_foil :
    ymExpect4D SU2Group (fun _ ↦ (0 : ℝ)) 0 (cube4 4)
      (fun U ↦ (mcboBallCondOPEDefect SU2Group (fun _ ↦ (0 : ℝ)) 0 4 0 0
        (fun _ _ ↦ (1 : ℝ)) 0 (fun _ _ ↦ (1 : ℝ)) 0 (1 : ℂ)
        0 Fin.elim0 Fin.elim0 0 U).re) = 0 ∧
    (euclidNormSq4 ((0 : Spacetime4) -
        ((0 : Spacetime4) + (1 / 2 : ℝ) • ![2, 0, 0, 0])) ≤ 1 ^ 2 ∧
     euclidNormSq4 ((0 : Spacetime4) -
        ((0 : Spacetime4) - (1 / 2 : ℝ) • ![2, 0, 0, 0])) ≤ 1 ^ 2) ∧
    ![(0 : Spacetime4), (0 : Spacetime4)] ∉ offDiagShell4D 2 1 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hcond1 : ∀ U : Link4D (cube4 4) → SU2Group,
        ballCondExpect SU2Group (fun _ ↦ (0 : ℝ)) 0 4 0 0 (fun _ ↦ (1 : ℝ)) U = 1 := by
      intro U
      unfold ballCondExpect
      have hZ := (ballCondPartition_pos SU2Group
        (s := fun _ : SU2Group ↦ (0 : ℝ)) continuous_const 0 4 0 0 U).ne'
      simp only [mul_one]
      exact div_self hZ
    have hpt0 : (fun U : Link4D (cube4 4) → SU2Group ↦
          (mcboBallCondOPEDefect SU2Group (fun _ ↦ (0 : ℝ)) 0 4 0 0
            (fun _ _ ↦ (1 : ℝ)) 0 (fun _ _ ↦ (1 : ℝ)) 0 (1 : ℂ) 0 Fin.elim0 Fin.elim0 0 U).re) =
        fun _ ↦ 0 := by
      funext U
      unfold mcboBallCondOPEDefect
      simp [hcond1 U]
    change ymExpect4D SU2Group (fun _ ↦ (0 : ℝ)) 0 (cube4 4)
      (fun U ↦ (mcboBallCondOPEDefect SU2Group (fun _ ↦ (0 : ℝ)) 0 4 0 0
        (fun _ _ ↦ (1 : ℝ)) 0 (fun _ _ ↦ (1 : ℝ)) 0 (1 : ℂ) 0 Fin.elim0 Fin.elim0 0 U).re) = 0
    rw [hpt0]
    exact ymExpect4D_const SU2Group (s := fun _ : SU2Group ↦ (0 : ℝ)) continuous_const 0 (cube4 4) 0
  · rw [euclidNormSq4_eq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [euclidNormSq4_eq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro hsh
    have h01 := hsh 0 1 (by decide)
    rw [euclidNormSq4_eq] at h01
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith

end

end Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
