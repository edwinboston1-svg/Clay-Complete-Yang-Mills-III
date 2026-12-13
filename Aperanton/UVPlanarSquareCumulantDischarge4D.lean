/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RescaledUrsell4LowerBound4D
import Aperanton.ShortDistanceVarianceFloor4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.Su2SharpEquipartition4D
import Aperanton.UVOctaveScales4D

/-!
# Ultraviolet Planar-Square Connected Fourth Cumulant Discharge in Four Dimensions

This module establishes the multiscale ultraviolet reduction, narrow-corner planar-square
operator-product window stability, `r`-step `iterStapledBoltzmann4D` connected four-point
cumulant pushforward, faithful-carrier coupling covariance, and Six-Foil non-Gaussianity
controls for `Aperanton.UVPlanarSquareCumulantDischarge4D` (`Wall 4`, `hUrsell4_lb`).

## Classical attribution (`W = 0`)

The underlying mathematical-physics mechanisms are classical (`W = 0`; the machine-checked
4D Haar–Wilson formalization in Lean 4 is what is earned here):
* K. G. Wilson (1969, *Phys. Rev.* 179; 1974, *Phys. Rev. D* 10): short-distance operator
  product expansion and 4D compact lattice gauge action;
* D. J. Gross & F. Wilczek (1973), H. D. Politzer (1973), W. E. Caswell (1974), and
  D. R. T. Jones (1974): one- and two-loop non-abelian asymptotic freedom (`11 / 3`, `51 / 121`);
* J. C. Collins, A. Duncan & S. D. Joglekar (1977, *Phys. Rev. D* 16): trace-anomaly scale
  invariance of `g^2 F^2` canceling logarithmic anomalous dimensions;
* K. Osterwalder & R. Schrader (1973, 1975, *Commun. Math. Phys.* 31 & 42): Euclidean
  Schwinger reconstruction and non-Gaussian connected fourth Ursell cumulant criterion;
* T. Bałaban (1984–1989, *Commun. Math. Phys.* 95–122) and R. Kotecký & D. Preiss (1986,
  *Commun. Math. Phys.* 103): multiscale covariant block-averaging and polymer localization.

## What this file does not prove

* `hUrsell4_lb_of_uv_pointwise_box` takes the hypothesis `hbox`: at every point of the support of
  the planar-square test quadruple, the rescaled connected four-point function of the lattice is
  within a quarter of the free value `ymFreeUrsell4 … * g_eff ^ 4`, with `g_floor ≤ |g_eff m|`.
  That pointwise short-distance statement is the content of `hUrsell4_lb`. It is not proved here.
* `planar_square_uv_box_cumulant_asymptotic` takes `htrans` (the same statement, split through a
  coarse function `U_coarse` that is handed to it) and the bound `hε_jac`.
* The four `rescaled_hUrsell4_lb` statements take `huv_box` (`huv_box_sc`), the hypothesis above on
  the two-loop schedule. The statement `hUrsell4_lb` of the lattice record is not discharged. The
  two `..._of_simplyConnected` forms take `hsc` and return it as a conjunct; simple connectedness is
  not used in them.
* `connSiteCumulant4_iterStapled_local_transfer_le` bounds the distance between the rescaled
  cumulant and the coarse cumulant GIVEN the tail bound `htail` and the fibre bounds `hfib2`,
  `hfib4`. None of the three is proved here.
* `abelian_b0_zero_cumulant_collapse_foil` is about a sequence `U_ab` that is handed to it with the
  bound `hub`. No measure of an abelian group occurs in it.
* `ymFreeUrsell4_uvPlanarSquare_rel_variation`, `tetraConfig4D_vanishing_vs_squareConfig4D_pos` and
  `nonAbelian_lieDim_ge_three_and_c_AF_ym_sharp` are about the closed-form function `ymFreeUrsell4`
  and the constant `c_AF_ym`. The lattice measure does not occur in them.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVPlanarSquareCumulantDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)

noncomputable section

/-!
## Section 1: Killing Coupling Ratio, Faithful Schedule Covariance, and Deep-UV Dyadic Geometry
-/

export Aperanton.UVOctaveScales4D (killingCouplingRatio uvOctaveScale uvCoarseSide)

/-- Strict positivity of `killingCouplingRatio F_sc L`, exact rescaling of `canonicalCubeScale`,
    and exact compatibility of `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ`
    with representation-normalized one- and two-loop Caswell–Jones coefficients. -/
theorem killingCouplingRatio_pos_and_schedule_eq
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (a_lat : ℕ → ℝ) (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) :
    let r := killingCouplingRatio F_sc L
    let c₁_F := (11 / (24 * Real.pi ^ 2)) * F_sc.c_R
    0 < r ∧
    c₁_F = r * oneLoopBetaSlope4D G L ∧
    canonicalCubeScale F_sc.c_R a_lat m =
      r⁻¹ * canonicalCubeScale (killingRatio L) a_lat m ∧
    r * twoLoopBetaSchedule G L β_cross δβ m =
      r * β_cross + (m : ℝ) * (c₁_F * Real.log 2) +
        c₁_F * (51 / 121 : ℝ) *
          Real.log ((r * β_cross) / c₁_F + (m : ℝ) * Real.log 2) +
        r * δβ m := by
  intro r c₁_F
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hr_pos : 0 < r := div_pos hcR hkL
  have hc₁_eq : oneLoopBetaSlope4D G L = (11 / (24 * Real.pi ^ 2)) * killingRatio L :=
    (oneLoopSlope_and_dyadicStep_pos G L).2.2.1
  have hsl_eq : c₁_F = r * oneLoopBetaSlope4D G L := by
    dsimp only [c₁_F, r, killingCouplingRatio]
    rw [hc₁_eq]
    field_simp [hkL.ne']
  have hscale : canonicalCubeScale F_sc.c_R a_lat m =
      r⁻¹ * canonicalCubeScale (killingRatio L) a_lat m := by
    unfold canonicalCubeScale
    dsimp only [r, killingCouplingRatio]
    field_simp [hcR.ne', hkL.ne']
  have hdiv_eq : (r * β_cross) / c₁_F = β_cross / oneLoopBetaSlope4D G L := by
    rw [hsl_eq]
    exact mul_div_mul_left β_cross (oneLoopBetaSlope4D G L) hr_pos.ne'
  refine ⟨hr_pos, hsl_eq, hscale, ?_⟩
  rw [hdiv_eq, hsl_eq]
  unfold twoLoopBetaSchedule
  dsimp only
  ring

/-- Exact dyadic `scaleBox4D` factorization, coarse spacing invariance, and `16^{m - s₁}`
    `canonicalCubeScale` splitting between bare rung `m` and coarse ultraviolet rung `s₁ ≤ m`. -/
theorem uvOctave_dyadic_box_and_scale_split
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) (s₀ s₁ m : ℕ) (hs₁ : s₁ ≤ m) :
    0 < uvOctaveScale ℓ_conf s₀ ∧
    scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₀ K s₁ m)) =
      cube4 (twoLoopTorusSide M₀ K m) ∧
    (2 : ℝ) ^ (m - s₁) * twoLoopSpacing ℓ_conf M₀ m =
      twoLoopSpacing ℓ_conf M₀ s₁ ∧
    canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m =
      (16 : ℝ) ^ (m - s₁) *
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) s₁ := by
  have huv : 0 < uvOctaveScale ℓ_conf s₀ := by
    unfold uvOctaveScale; positivity
  have hpow_nat : 2 ^ (m - s₁) * 2 ^ s₁ = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hs₁]
  have hpow_real : (2 : ℝ) ^ (m - s₁) * (2 : ℝ) ^ s₁ = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hs₁]
  have hbox : scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₀ K s₁ m)) =
      cube4 (twoLoopTorusSide M₀ K m) := by
    funext μ
    rw [scaleBox4D_apply]
    change 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₀))) =
      2 * (2 ^ K m * (2 ^ m * M₀))
    calc 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₀)))
        = 2 * (2 ^ K m * ((2 ^ (m - s₁) * 2 ^ s₁) * M₀)) := by ring
      _ = 2 * (2 ^ K m * (2 ^ m * M₀)) := by rw [hpow_nat]
  have hM₀ : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hsp : (2 : ℝ) ^ (m - s₁) * twoLoopSpacing ℓ_conf M₀ m =
      twoLoopSpacing ℓ_conf M₀ s₁ := by
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    have h2s : (2 : ℝ) ^ s₁ ≠ 0 := by positivity
    have h2ms : (2 : ℝ) ^ (m - s₁) ≠ 0 := by positivity
    rw [← hpow_real]
    field_simp [hM₀.ne', h2s, h2ms]
  have hZ : canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m =
      (16 : ℝ) ^ (m - s₁) *
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) s₁ := by
    unfold canonicalCubeScale
    have h2ms : (2 : ℝ) ^ (m - s₁) ≠ 0 := by positivity
    have hsp' : twoLoopSpacing ℓ_conf M₀ s₁ / (2 : ℝ) ^ (m - s₁) =
        twoLoopSpacing ℓ_conf M₀ m := by
      rw [← hsp, mul_div_cancel_left₀ _ h2ms]
    rw [← hsp']
    have h16 : ((16 : ℝ) ^ (m - s₁)) = ((2 : ℝ) ^ (m - s₁)) ^ 4 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h16]
    have ha_s : twoLoopSpacing ℓ_conf M₀ s₁ ≠ 0 :=
      ((twoLoopSpacing_properties hℓ (NeZero.pos M₀)).1 s₁).ne'
    field_simp [ha_s, h2ms]
  exact ⟨huv, hbox, hsp, hZ⟩

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

private lemma prod_one_add_enclosure :
    ∀ (r : ℕ) (ε : ℕ → ℝ),
      (∑ j ∈ Finset.range r, |ε j|) ≤ 1 / 2 →
      0 ≤ ∏ j ∈ Finset.range r, (1 + ε j) ∧
      1 - (∑ j ∈ Finset.range r, |ε j|) ≤ ∏ j ∈ Finset.range r, (1 + ε j) ∧
      (∏ j ∈ Finset.range r, (1 + ε j)) ≤ 1 + 2 * ∑ j ∈ Finset.range r, |ε j|
  | 0, _, _ => by simp
  | r + 1, ε, hsum => by
    rw [Finset.sum_range_succ] at hsum
    have ha_nn : 0 ≤ |ε r| := abs_nonneg _
    have hT_nn : 0 ≤ ∑ j ∈ Finset.range r, |ε j| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg (ε j)
    have hT_half : (∑ j ∈ Finset.range r, |ε j|) ≤ 1 / 2 := by linarith
    obtain ⟨hP_nn, hP_lo, hP_hi⟩ := prod_one_add_enclosure r ε hT_half
    have h1_lo : 1 - |ε r| ≤ 1 + ε r := by linarith [neg_abs_le (ε r)]
    have h1_hi : 1 + ε r ≤ 1 + |ε r| := by linarith [le_abs_self (ε r)]
    have h1_nn : 0 ≤ 1 + ε r := by linarith
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    refine ⟨mul_nonneg hP_nn h1_nn, ?_, ?_⟩
    · have hm : (1 - ∑ j ∈ Finset.range r, |ε j|) * (1 - |ε r|) ≤
          (∏ j ∈ Finset.range r, (1 + ε j)) * (1 + ε r) :=
        mul_le_mul hP_lo h1_lo (by linarith) hP_nn
      nlinarith [mul_nonneg hT_nn ha_nn]
    · have hm : (∏ j ∈ Finset.range r, (1 + ε j)) * (1 + ε r) ≤
          (1 + 2 * ∑ j ∈ Finset.range r, |ε j|) * (1 + |ε r|) :=
        mul_le_mul hP_hi h1_hi h1_nn (by linarith)
      nlinarith

private lemma one_add_mul_one_sub_step {P T a e : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hea : e ≤ a) (hTa : T + a ≤ 1) (hih : P * (1 - T) ≤ 1) :
    P * (1 + e) * (1 - (T + a)) ≤ 1 := by
  have h1 : P * (1 + e) ≤ P * (1 + a) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h2 : P * (1 + e) * (1 - (T + a)) ≤ P * (1 + a) * (1 - (T + a)) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : 0 ≤ P * (a * T + a ^ 2) :=
    mul_nonneg hP (add_nonneg (mul_nonneg ha hT) (sq_nonneg a))
  have h4 : P * (1 + a) * (1 - (T + a)) = P * (1 - T) - P * (a * T + a ^ 2) := by ring
  linarith

private lemma prod_one_add_mul_one_sub_le :
    ∀ (r : ℕ) (ε : ℕ → ℝ),
      (∑ j ∈ Finset.range r, |ε j|) ≤ 1 / 2 →
      (∏ j ∈ Finset.range r, (1 + ε j)) * (1 - ∑ j ∈ Finset.range r, |ε j|) ≤ 1
  | 0, _, _ => by simp
  | r + 1, ε, hsum => by
    rw [Finset.sum_range_succ] at hsum
    have hT_nn : 0 ≤ ∑ j ∈ Finset.range r, |ε j| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg (ε j)
    have hT_half : (∑ j ∈ Finset.range r, |ε j|) ≤ 1 / 2 := by
      linarith [abs_nonneg (ε r)]
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact one_add_mul_one_sub_step (prod_one_add_enclosure r ε hT_half).1 hT_nn
      (abs_nonneg (ε r)) (le_abs_self (ε r)) (by linarith)
      (prod_one_add_mul_one_sub_le r ε hT_half)

private lemma sum_inv_sq_shift_le {s₁ : ℕ} (hs₁ : 1 ≤ s₁) :
    ∀ r : ℕ, (∑ j ∈ Finset.range r, (1 / ((s₁ + j : ℕ) : ℝ) ^ 2)) ≤ 2 / (s₁ : ℝ) := by
  have htel : ∀ r : ℕ,
      (∑ j ∈ Finset.range r, (1 / ((s₁ + j : ℕ) : ℝ) ^ 2)) ≤
        2 * (1 / (s₁ : ℝ) - 1 / ((s₁ + r : ℕ) : ℝ)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      set k : ℕ := s₁ + r
      have hk1 : 1 ≤ k := by omega
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hstep : 1 / (k : ℝ) ^ 2 ≤ 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        have hdiff : 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
            2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rw [hdiff, div_le_div_iff₀ (pow_pos hk_pos 2) (mul_pos hk_pos hk1_pos)]
        nlinarith
      have hcast : ((s₁ + (r + 1) : ℕ) : ℝ) = (k : ℝ) + 1 := by
        dsimp only [k]; push_cast; ring
      rw [hcast]
      change (∑ j ∈ Finset.range r, 1 / ((s₁ + j : ℕ) : ℝ) ^ 2) + 1 / (k : ℝ) ^ 2 ≤ _
      linarith
  intro r
  have hpos : 0 ≤ 1 / ((s₁ + r : ℕ) : ℝ) := by positivity
  have hlin : 2 * (1 / (s₁ : ℝ) - 1 / ((s₁ + r : ℕ) : ℝ)) ≤ 2 / (s₁ : ℝ) := by
    have hrew : 2 * (1 / (s₁ : ℝ) - 1 / ((s₁ + r : ℕ) : ℝ)) =
        2 / (s₁ : ℝ) - 2 * (1 / ((s₁ + r : ℕ) : ℝ)) := by ring
    linarith
  exact (htel r).trans hlin

/-- **Callan–Symanzik Two-Loop Vertex Jacobian Product Enclosure (`uv_jacobian_prod_enclosure`):**
    Because `c₁ = oneLoopBetaSlope4D G L > 0` for every non-abelian simple Lie group `(G, L)`,
    any `r = m - s₁`-step vertex renormalization product `∏_{j < r} (1 + ε j)` with two-loop
    drift `|ε j| ≤ C_Z / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2` stays uniformly
    enclosed inside `[63 / 64, 65 / 64]` — and its fourth power stays within `1 / 16` of `1` —
    across all `m ≥ s₁` whenever `1 ≤ s₁` and `1024 * C_Z ≤ c₁ ^ 2 * s₁`. -/
theorem uv_jacobian_prod_enclosure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    (hs₁_large : 1024 * C_Z ≤ (oneLoopBetaSlope4D G L) ^ 2 * (s₁ : ℝ))
    (r : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ j < r, |ε j| ≤ C_Z / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2) :
    let ζ := ∏ j ∈ Finset.range r, (1 + ε j)
    (63 / 64 : ℝ) ≤ ζ ∧ ζ ≤ (65 / 64 : ℝ) ∧ |ζ ^ 4 - 1| ≤ 1 / 16 := by
  intro ζ
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have harg := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hβ_lb : ∀ k : ℕ, (c₁ / 2) * (k : ℝ) ≤ twoLoopBetaSchedule G L β_cross δβ k := fun k ↦ by
    change (c₁ / 2) * (k : ℝ) ≤ β_cross + (k : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (k : ℝ) * Real.log 2) + δβ k
    have hlg : 0 < Real.log (β_cross / c₁ + (k : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (harg k))
    have h2l : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (k : ℝ) * Real.log 2) :=
      (mul_pos (mul_pos hc₁ (by norm_num)) hlg).le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hprod : 0 ≤ ((k : ℝ) * c₁) * (Real.log 2 - 1 / 2) :=
      mul_nonneg (mul_nonneg hk_nn hc₁.le) (by linarith)
    linarith [hδ_lo k]
  have hterm : ∀ j ∈ Finset.range r,
      |ε j| ≤ (4 * C_Z / c₁ ^ 2) * (1 / ((s₁ + j : ℕ) : ℝ) ^ 2) := by
    intro j hj
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hk_pos : (0 : ℝ) < ((s₁ + j : ℕ) : ℝ) := by positivity
    have hlb := hβ_lb (s₁ + j)
    have hlb_pos : 0 < (c₁ / 2) * ((s₁ + j : ℕ) : ℝ) := by positivity
    have hsq : ((c₁ / 2) * ((s₁ + j : ℕ) : ℝ)) ^ 2 ≤
        (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2 :=
      pow_le_pow_left₀ hlb_pos.le hlb 2
    calc |ε j|
        ≤ C_Z / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2 := hε j hj_lt
      _ ≤ C_Z / ((c₁ / 2) * ((s₁ + j : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hC_Z (pow_pos hlb_pos 2) hsq
      _ = (4 * C_Z / c₁ ^ 2) * (1 / ((s₁ + j : ℕ) : ℝ) ^ 2) := by
          field_simp [hc₁.ne', hk_pos.ne']; ring
  have hsum_le : (∑ j ∈ Finset.range r, |ε j|) ≤ 1 / 128 := by
    calc (∑ j ∈ Finset.range r, |ε j|)
        ≤ ∑ j ∈ Finset.range r, (4 * C_Z / c₁ ^ 2) * (1 / ((s₁ + j : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (4 * C_Z / c₁ ^ 2) * ∑ j ∈ Finset.range r, (1 / ((s₁ + j : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 * C_Z / c₁ ^ 2) * (2 / (s₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le hs₁_pos r) (by positivity)
      _ = (8 * C_Z) / (c₁ ^ 2 * (s₁ : ℝ)) := by ring
      _ ≤ 1 / 128 := by
          have hden : 0 < c₁ ^ 2 * (s₁ : ℝ) := by positivity
          rw [div_le_iff₀ hden]
          linarith
  have henc := prod_one_add_enclosure r ε (by linarith)
  have hlo : (63 / 64 : ℝ) ≤ ζ := by dsimp only [ζ]; linarith [henc.2.1]
  have hhi : ζ ≤ (65 / 64 : ℝ) := by dsimp only [ζ]; linarith [henc.2.2]
  have hsharp : ζ * (1 - ∑ j ∈ Finset.range r, |ε j|) ≤ 1 :=
    prod_one_add_mul_one_sub_le r ε (by linarith)
  have hhi_sharp : ζ ≤ (128 / 127 : ℝ) := by
    have hmono : ζ * (127 / 128 : ℝ) ≤ ζ * (1 - ∑ j ∈ Finset.range r, |ε j|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hlo4 : (15 / 16 : ℝ) ≤ ζ ^ 4 := by
    calc (15 / 16 : ℝ) ≤ (63 / 64 : ℝ) ^ 4 := by norm_num
      _ ≤ ζ ^ 4 := pow_le_pow_left₀ (by norm_num) hlo 4
  have hhi4 : ζ ^ 4 ≤ (17 / 16 : ℝ) := by
    calc ζ ^ 4 ≤ (128 / 127 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hhi_sharp 4
      _ ≤ 17 / 16 := by norm_num
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-!
## Section 2: Narrow-Corner Deep-UV Planar-Square Quadruple & `≤ 1 / 4` Variation of `ymFreeUrsell4`
-/

/-- Narrow-corner smooth planar-square test quadruple at deep-UV octave `s₀ : ℕ`:
    four `cubeBump4D` packets of radius `ρ = r₀ / 256 = r_uv / 5120 ≤ r₀ / 8` centered at the
    corners of `squareConfig4D (r_uv / 20)` (`r_uv = uvOctaveScale ℓ_conf s₀`). -/
def uvPlanarSquareQuadruple4D (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (s₀ : ℕ) :
    SeparatedTestQuadruple4D :=
  planarSquareBumpQuadruple4D
    (uvOctaveScale ℓ_conf s₀ / 20)
    (uvOctaveScale ℓ_conf s₀ / 5120)
    (by unfold uvOctaveScale; positivity)
    (by unfold uvOctaveScale; positivity)
    (by
      have hpos : 0 < uvOctaveScale ℓ_conf s₀ := by unfold uvOctaveScale; positivity
      linarith)

private def matFrobSq4 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (M i j) ^ 2

private lemma matFrobSq4_transpose (M : Matrix (Fin 4) (Fin 4) ℝ) :
    matFrobSq4 M.transpose = matFrobSq4 M := by
  unfold matFrobSq4
  rw [Finset.sum_comm]
  rfl

private lemma orth4_col_gram {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQ : Q.transpose * Q = 1)
    (a b : Fin 4) :
    (∑ i : Fin 4, Q i a * Q i b) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun hQ a) b
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

private lemma matFrobSq4_mul_left_orth {Q M : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.transpose * Q = 1) :
    matFrobSq4 (Q * M) = matFrobSq4 M := by
  unfold matFrobSq4
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ i : Fin 4, ((Q * M) i j) ^ 2 =
      ∑ k : Fin 4, ∑ l : Fin 4, (M k j * M l j) * (Q i k * Q i l) := fun i ↦ by
    rw [Matrix.mul_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin 4,
      (∑ i : Fin 4, (M k j * M l j) * (Q i k * Q i l)) =
        (M k j * M l j) * if k = l then 1 else 0 := fun l ↦ by
    rw [← Finset.mul_sum, orth4_col_gram hQ k l]
  simp_rw [hinner, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]

private lemma matFrobSq4_mul_right_orth {M Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q * Q.transpose = 1) :
    matFrobSq4 (M * Q) = matFrobSq4 M := by
  rw [← matFrobSq4_transpose (M * Q), Matrix.transpose_mul,
    matFrobSq4_mul_left_orth (by simpa using hQ), matFrobSq4_transpose]

private lemma inversion_symm4 (z : Spacetime4) :
    (TraceAmplitude.inversion z).transpose = TraceAmplitude.inversion z := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, TraceAmplitude.inversion, hij, hji, ↓reduceIte]
    ring

private lemma matFrobSq4_four_sum_le (M₁ M₂ M₃ M₄ : Matrix (Fin 4) (Fin 4) ℝ) :
    matFrobSq4 (M₁ + M₂ + M₃ + M₄) ≤
      4 * (matFrobSq4 M₁ + matFrobSq4 M₂ + matFrobSq4 M₃ + matFrobSq4 M₄) := by
  unfold matFrobSq4
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  change (M₁ i j + M₂ i j + M₃ i j + M₄ i j) ^ 2 ≤ _
  nlinarith [sq_nonneg (M₁ i j - M₂ i j), sq_nonneg (M₁ i j - M₃ i j),
    sq_nonneg (M₁ i j - M₄ i j), sq_nonneg (M₂ i j - M₃ i j),
    sq_nonneg (M₂ i j - M₄ i j), sq_nonneg (M₃ i j - M₄ i j)]

private lemma matFrobSq4_prod4_sub_one_le
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Matrix (Fin 4) (Fin 4) ℝ}
    (hA₂ : A₂ * A₂.transpose = 1) (hA₃ : A₃ * A₃.transpose = 1) (hA₄ : A₄ * A₄.transpose = 1)
    (hB₁ : B₁.transpose * B₁ = 1) (hB₂ : B₂.transpose * B₂ = 1) (hB₃ : B₃.transpose * B₃ = 1)
    (hprod : B₁ * B₂ * B₃ * B₄ = 1) :
    matFrobSq4 (A₁ * A₂ * A₃ * A₄ - 1) ≤
      4 * (matFrobSq4 (A₁ - B₁) + matFrobSq4 (A₂ - B₂) +
        matFrobSq4 (A₃ - B₃) + matFrobSq4 (A₄ - B₄)) := by
  have htel : A₁ * A₂ * A₃ * A₄ - 1 =
      (((A₁ - B₁) * A₂) * A₃) * A₄ + B₁ * (((A₂ - B₂) * A₃) * A₄) +
        B₁ * (B₂ * ((A₃ - B₃) * A₄)) + B₁ * (B₂ * (B₃ * (A₄ - B₄))) := by
    rw [← hprod]
    noncomm_ring
  rw [htel]
  refine (matFrobSq4_four_sum_le _ _ _ _).trans ?_
  rw [matFrobSq4_mul_right_orth hA₄, matFrobSq4_mul_right_orth hA₃, matFrobSq4_mul_right_orth hA₂,
    matFrobSq4_mul_left_orth hB₁, matFrobSq4_mul_right_orth hA₄, matFrobSq4_mul_right_orth hA₃,
    matFrobSq4_mul_left_orth hB₁, matFrobSq4_mul_left_orth hB₂, matFrobSq4_mul_right_orth hA₄,
    matFrobSq4_mul_left_orth hB₁, matFrobSq4_mul_left_orth hB₂, matFrobSq4_mul_left_orth hB₃]

private lemma matFrobSq4_inversion_sub_le {z z₀ : Spacetime4}
    (hz : 0 < TraceAmplitude.normSq z) (hz₀ : 0 < TraceAmplitude.normSq z₀) :
    matFrobSq4 (TraceAmplitude.inversion z - TraceAmplitude.inversion z₀) ≤
      8 * TraceAmplitude.normSq (z - z₀) / TraceAmplitude.normSq z := by
  set ns := TraceAmplitude.normSq z
  set ns₀ := TraceAmplitude.normSq z₀
  set ip : ℝ := ∑ i : Fin 4, z i * z₀ i
  have hentry : ∀ i j : Fin 4,
      (TraceAmplitude.inversion z - TraceAmplitude.inversion z₀) i j =
        -(2 / (ns * ns₀)) * (z i * z j * ns₀ - z₀ i * z₀ j * ns) := fun i j ↦ by
    simp only [Matrix.sub_apply, TraceAmplitude.inversion]
    change ((if i = j then (1 : ℝ) else 0) - 2 / ns * (z i * z j)) -
        ((if i = j then 1 else 0) - 2 / ns₀ * (z₀ i * z₀ j)) = _
    field_simp [hz.ne', hz₀.ne']
    ring
  have hsum_sq : (∑ i : Fin 4, ∑ j : Fin 4, (z i * z j * ns₀ - z₀ i * z₀ j * ns) ^ 2) =
      2 * ns * ns₀ * (ns * ns₀ - ip ^ 2) := by
    dsimp only [ns, ns₀, ip, TraceAmplitude.normSq]
    simp only [Fin.sum_univ_four]
    ring
  have hlagrange : ns * ns₀ - ip ^ 2 ≤ TraceAmplitude.normSq (z - z₀) * ns₀ := by
    have hid : TraceAmplitude.normSq (z - z₀) * ns₀ - (ns * ns₀ - ip ^ 2) =
        (ip - ns₀) ^ 2 := by
      dsimp only [ns, ns₀, ip, TraceAmplitude.normSq]
      simp only [Fin.sum_univ_four, Pi.sub_apply]
      ring
    linarith [sq_nonneg (ip - ns₀)]
  unfold matFrobSq4
  simp_rw [hentry]
  have hpull : (∑ i : Fin 4, ∑ j : Fin 4,
      (-(2 / (ns * ns₀)) * (z i * z j * ns₀ - z₀ i * z₀ j * ns)) ^ 2) =
      (4 / (ns * ns₀) ^ 2) *
        ∑ i : Fin 4, ∑ j : Fin 4, (z i * z j * ns₀ - z₀ i * z₀ j * ns) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    congr 1; ring
  rw [hpull, hsum_sq]
  calc (4 / (ns * ns₀) ^ 2) * (2 * ns * ns₀ * (ns * ns₀ - ip ^ 2))
      ≤ (4 / (ns * ns₀) ^ 2) * (2 * ns * ns₀ * (TraceAmplitude.normSq (z - z₀) * ns₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlagrange (by positivity)) (by positivity)
    _ = 8 * TraceAmplitude.normSq (z - z₀) / ns := by
        field_simp [hz.ne', hz₀.ne']; ring

private lemma extSqMat_trace_bounds_of_orth {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.transpose * A = 1) :
    6 - 2 * matFrobSq4 (A - 1) ≤ (extSqMat A).trace ∧ (extSqMat A).trace ≤ 6 := by
  have hub : (extSqMat A).trace ≤ 6 := by
    let B := extSqMat A
    have htr6 : (B * B.transpose).trace = 6 := extSqMat_trace_mul_transpose_of_orth A hA
    have hsum6 : (∑ p : Fin 6, ∑ q : Fin 6, (B p q) ^ 2) = 6 := by
      rw [← htr6]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    have hp_le : ∀ p : Fin 6, 2 * B p p ≤ 1 + ∑ q : Fin 6, (B p q) ^ 2 := fun p ↦ by
      have hsq : (B p p) ^ 2 ≤ ∑ q : Fin 6, (B p q) ^ 2 :=
        Finset.single_le_sum (fun q _ ↦ sq_nonneg (B p q)) (Finset.mem_univ p)
      nlinarith [sq_nonneg (B p p - 1)]
    have hsum_le : 2 * B.trace ≤ 12 := by
      calc 2 * B.trace = ∑ p : Fin 6, 2 * B p p := by
            rw [Matrix.trace, Finset.mul_sum]; rfl
        _ ≤ ∑ p : Fin 6, (1 + ∑ q : Fin 6, (B p q) ^ 2) := Finset.sum_le_sum fun p _ ↦ hp_le p
        _ = 6 + ∑ p : Fin 6, ∑ q : Fin 6, (B p q) ^ 2 := by
            rw [Finset.sum_add_distrib]; norm_num
        _ = 12 := by rw [hsum6]; norm_num
    linarith
  refine ⟨?_, hub⟩
  have c0 := orth4_col_gram hA 0 0; simp only [↓reduceIte, Fin.sum_univ_four] at c0
  have c1 := orth4_col_gram hA 1 1; simp only [↓reduceIte, Fin.sum_univ_four] at c1
  have c2 := orth4_col_gram hA 2 2; simp only [↓reduceIte, Fin.sum_univ_four] at c2
  have c3 := orth4_col_gram hA 3 3; simp only [↓reduceIte, Fin.sum_univ_four] at c3
  set e0 : ℝ := 1 - A 0 0
  set e1 : ℝ := 1 - A 1 1
  set e2 : ℝ := 1 - A 2 2
  set e3 : ℝ := 1 - A 3 3
  have he0 : 0 ≤ e0 := by
    have : 2 * e0 = (A 0 0 - 1) ^ 2 + A 1 0 ^ 2 + A 2 0 ^ 2 + A 3 0 ^ 2 := by
      dsimp only [e0]; linarith
    linarith [sq_nonneg (A 0 0 - 1), sq_nonneg (A 1 0), sq_nonneg (A 2 0), sq_nonneg (A 3 0)]
  have he1 : 0 ≤ e1 := by
    have : 2 * e1 = A 0 1 ^ 2 + (A 1 1 - 1) ^ 2 + A 2 1 ^ 2 + A 3 1 ^ 2 := by
      dsimp only [e1]; linarith
    linarith [sq_nonneg (A 0 1), sq_nonneg (A 1 1 - 1), sq_nonneg (A 2 1), sq_nonneg (A 3 1)]
  have he2 : 0 ≤ e2 := by
    have : 2 * e2 = A 0 2 ^ 2 + A 1 2 ^ 2 + (A 2 2 - 1) ^ 2 + A 3 2 ^ 2 := by
      dsimp only [e2]; linarith
    linarith [sq_nonneg (A 0 2), sq_nonneg (A 1 2), sq_nonneg (A 2 2 - 1), sq_nonneg (A 3 2)]
  have he3 : 0 ≤ e3 := by
    have : 2 * e3 = A 0 3 ^ 2 + A 1 3 ^ 2 + A 2 3 ^ 2 + (A 3 3 - 1) ^ 2 := by
      dsimp only [e3]; linarith
    linarith [sq_nonneg (A 0 3), sq_nonneg (A 1 3), sq_nonneg (A 2 3), sq_nonneg (A 3 3 - 1)]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have hfrob_eq : matFrobSq4 (A - 1) = 2 * (e0 + e1 + e2 + e3) := by
    unfold matFrobSq4
    simp only [Fin.sum_univ_four, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
      h12.symm, h13.symm, h23.symm, sub_zero]
    dsimp only [e0, e1, e2, e3]
    linarith
  have hid : (extSqMat A).trace - (6 - 2 * matFrobSq4 (A - 1)) -
      (3 / 2 : ℝ) * (matFrobSq4 (A - 1) - 2 * (e0 + e1 + e2 + e3)) =
      (1 / 2 : ℝ) * ((A 0 0 - 1) ^ 2 + (A 1 1 - 1) ^ 2 + (A 2 2 - 1) ^ 2 + (A 3 3 - 1) ^ 2 +
        (A 0 1 - A 1 0) ^ 2 + (A 0 2 - A 2 0) ^ 2 + (A 0 3 - A 3 0) ^ 2 +
        (A 1 2 - A 2 1) ^ 2 + (A 1 3 - A 3 1) ^ 2 + (A 2 3 - A 3 2) ^ 2) +
      (e0 * e1 + e0 * e2 + e0 * e3 + e1 * e2 + e1 * e3 + e2 * e3) := by
    unfold extSqMat matFrobSq4 TraceAmplitude.wickTensor
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, Fin.sum_univ_four,
      planePair4D, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
      h12.symm, h13.symm, h23.symm]
    dsimp only [e0, e1, e2, e3]
    ring
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) *
      ((A 0 0 - 1) ^ 2 + (A 1 1 - 1) ^ 2 + (A 2 2 - 1) ^ 2 + (A 3 3 - 1) ^ 2 +
        (A 0 1 - A 1 0) ^ 2 + (A 0 2 - A 2 0) ^ 2 + (A 0 3 - A 3 0) ^ 2 +
        (A 1 2 - A 2 1) ^ 2 + (A 1 3 - A 3 1) ^ 2 + (A 2 3 - A 3 2) ^ 2) +
      (e0 * e1 + e0 * e2 + e0 * e3 + e1 * e2 + e1 * e3 + e2 * e3) := by positivity
  linarith

private lemma unitSquare_diff_abs_eq_sq (i j : Fin 4) (μ : Fin 4) :
    |squareConfig4D 1 i μ - squareConfig4D 1 j μ| =
      (squareConfig4D 1 i μ - squareConfig4D 1 j μ) ^ 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases μ <;> norm_num [squareConfig4D]

private lemma unitSquare_diff_normSq_ge_one {i j : Fin 4} (hij : i ≠ j) :
    1 ≤ TraceAmplitude.normSq (squareConfig4D 1 i - squareConfig4D 1 j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · exact (hij rfl).elim
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · exact (hij rfl).elim
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · norm_num [TraceAmplitude.normSq, Fin.sum_univ_four, squareConfig4D]
  · exact (hij rfl).elim

private lemma unitSquare_edge_perturbation_bounds
    {y : Fin 4 → Spacetime4}
    (hy : ∀ (i : Fin 4) (μ : Fin 4), |y i μ - squareConfig4D 1 i μ| ≤ 1 / 256)
    {i j : Fin 4} (hij : i ≠ j) :
    let z := y i - y j
    let z₀ := squareConfig4D 1 i - squareConfig4D 1 j
    (125 / 128 : ℝ) * TraceAmplitude.normSq z₀ ≤ TraceAmplitude.normSq z ∧
    TraceAmplitude.normSq z ≤ (131 / 128 : ℝ) * TraceAmplitude.normSq z₀ ∧
    matFrobSq4 (TraceAmplitude.inversion z - TraceAmplitude.inversion z₀) ≤ 1 / 400 := by
  intro z z₀
  set d : Spacetime4 := z - z₀
  have hd_coord : ∀ μ : Fin 4, |d μ| ≤ 1 / 128 := fun μ ↦ by
    have hrew : d μ = (y i μ - squareConfig4D 1 i μ) - (y j μ - squareConfig4D 1 j μ) := by
      dsimp only [d, z, z₀]; simp only [Pi.sub_apply]; ring
    rw [hrew]
    linarith [abs_sub (y i μ - squareConfig4D 1 i μ) (y j μ - squareConfig4D 1 j μ),
      hy i μ, hy j μ]
  have hd_sq : ∀ μ : Fin 4, (d μ) ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := fun μ ↦
    sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)]; exact hd_coord μ)
  have hns_d : TraceAmplitude.normSq d ≤ 1 / 4096 := by
    unfold TraceAmplitude.normSq
    rw [Fin.sum_univ_four]
    linarith [hd_sq 0, hd_sq 1, hd_sq 2, hd_sq 3]
  have hns_d_nn : 0 ≤ TraceAmplitude.normSq d :=
    Finset.sum_nonneg fun μ _ ↦ mul_self_nonneg (d μ)
  have hns₀_ge1 : 1 ≤ TraceAmplitude.normSq z₀ := unitSquare_diff_normSq_ge_one hij
  have hip_abs : |∑ μ : Fin 4, d μ * z₀ μ| ≤ (1 / 128 : ℝ) * TraceAmplitude.normSq z₀ := by
    calc |∑ μ : Fin 4, d μ * z₀ μ|
        ≤ ∑ μ : Fin 4, |d μ * z₀ μ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ μ : Fin 4, |d μ| * (z₀ μ) ^ 2 := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [abs_mul, show z₀ μ = squareConfig4D 1 i μ - squareConfig4D 1 j μ from rfl,
            unitSquare_diff_abs_eq_sq i j μ]
      _ ≤ ∑ μ : Fin 4, (1 / 128 : ℝ) * (z₀ μ) ^ 2 :=
          Finset.sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right (hd_coord μ) (sq_nonneg _)
      _ = (1 / 128 : ℝ) * TraceAmplitude.normSq z₀ := by
          rw [← Finset.mul_sum]; simp only [TraceAmplitude.normSq, sq]
  have hexp_ns : TraceAmplitude.normSq z =
      TraceAmplitude.normSq z₀ + 2 * (∑ μ : Fin 4, d μ * z₀ μ) + TraceAmplitude.normSq d := by
    have hz_eq : z = z₀ + d := by dsimp only [d]; abel
    rw [hz_eq]
    unfold TraceAmplitude.normSq
    simp only [Fin.sum_univ_four, Pi.add_apply]
    ring
  obtain ⟨hip_lo, hip_hi⟩ := abs_le.mp hip_abs
  have hlo : (125 / 128 : ℝ) * TraceAmplitude.normSq z₀ ≤ TraceAmplitude.normSq z := by
    nlinarith
  have hhi : TraceAmplitude.normSq z ≤ (131 / 128 : ℝ) * TraceAmplitude.normSq z₀ := by
    nlinarith
  have hns_ge : (125 / 128 : ℝ) ≤ TraceAmplitude.normSq z := by nlinarith
  have hz_pos : 0 < TraceAmplitude.normSq z := by linarith
  have hz₀_pos : 0 < TraceAmplitude.normSq z₀ := by linarith
  have hfrob := matFrobSq4_inversion_sub_le hz_pos hz₀_pos
  have hfrob_le : matFrobSq4 (TraceAmplitude.inversion z - TraceAmplitude.inversion z₀) ≤
      1 / 400 := by
    calc matFrobSq4 (TraceAmplitude.inversion z - TraceAmplitude.inversion z₀)
        ≤ 8 * TraceAmplitude.normSq d / TraceAmplitude.normSq z := hfrob
      _ ≤ (8 * (1 / 4096 : ℝ)) / (125 / 128 : ℝ) :=
          div_le_div₀ (by norm_num) (by linarith) (by norm_num) hns_ge
      _ ≤ 1 / 400 := by norm_num
  exact ⟨hlo, hhi, hfrob_le⟩

private lemma orth4_mul {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.transpose * A = 1) (hB : B.transpose * B = 1) :
    (A * B).transpose * (A * B) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA, one_mul, hB]

private lemma cycle_term_perturbation_bounds
    {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Spacetime4}
    (hw₁ : 1 ≤ TraceAmplitude.normSq w₁) (hw₂ : 1 ≤ TraceAmplitude.normSq w₂)
    (hw₃ : 1 ≤ TraceAmplitude.normSq w₃) (hw₄ : 1 ≤ TraceAmplitude.normSq w₄)
    (hb₁ : (125 / 128 : ℝ) * TraceAmplitude.normSq w₁ ≤ TraceAmplitude.normSq z₁ ∧
      TraceAmplitude.normSq z₁ ≤ (131 / 128 : ℝ) * TraceAmplitude.normSq w₁ ∧
      matFrobSq4 (TraceAmplitude.inversion z₁ - TraceAmplitude.inversion w₁) ≤ 1 / 400)
    (hb₂ : (125 / 128 : ℝ) * TraceAmplitude.normSq w₂ ≤ TraceAmplitude.normSq z₂ ∧
      TraceAmplitude.normSq z₂ ≤ (131 / 128 : ℝ) * TraceAmplitude.normSq w₂ ∧
      matFrobSq4 (TraceAmplitude.inversion z₂ - TraceAmplitude.inversion w₂) ≤ 1 / 400)
    (hb₃ : (125 / 128 : ℝ) * TraceAmplitude.normSq w₃ ≤ TraceAmplitude.normSq z₃ ∧
      TraceAmplitude.normSq z₃ ≤ (131 / 128 : ℝ) * TraceAmplitude.normSq w₃ ∧
      matFrobSq4 (TraceAmplitude.inversion z₃ - TraceAmplitude.inversion w₃) ≤ 1 / 400)
    (hb₄ : (125 / 128 : ℝ) * TraceAmplitude.normSq w₄ ≤ TraceAmplitude.normSq z₄ ∧
      TraceAmplitude.normSq z₄ ≤ (131 / 128 : ℝ) * TraceAmplitude.normSq w₄ ∧
      matFrobSq4 (TraceAmplitude.inversion z₄ - TraceAmplitude.inversion w₄) ≤ 1 / 400)
    (hhol : TraceAmplitude.inversion w₁ * TraceAmplitude.inversion w₂ *
      TraceAmplitude.inversion w₃ * TraceAmplitude.inversion w₄ = 1) :
    let D_w := (TraceAmplitude.normSq w₁) ^ 2 * (TraceAmplitude.normSq w₂) ^ 2 *
      (TraceAmplitude.normSq w₃) ^ 2 * (TraceAmplitude.normSq w₄) ^ 2
    let D_z := (TraceAmplitude.normSq z₁) ^ 2 * (TraceAmplitude.normSq z₂) ^ 2 *
      (TraceAmplitude.normSq z₃) ^ 2 * (TraceAmplitude.normSq z₄) ^ 2
    (3 / 4 : ℝ) * (6 / D_w) ≤ ymCycleTrace z₁ z₂ z₃ z₄ / D_z ∧
    ymCycleTrace z₁ z₂ z₃ z₄ / D_z ≤ (5 / 4 : ℝ) * (6 / D_w) := by
  intro D_w D_z
  have hz₁_pos : 0 < TraceAmplitude.normSq z₁ := by linarith [hb₁.1]
  have hz₂_pos : 0 < TraceAmplitude.normSq z₂ := by linarith [hb₂.1]
  have hz₃_pos : 0 < TraceAmplitude.normSq z₃ := by linarith [hb₃.1]
  have hz₄_pos : 0 < TraceAmplitude.normSq z₄ := by linarith [hb₄.1]
  have horth_r : ∀ u : Spacetime4, 0 < TraceAmplitude.normSq u →
      TraceAmplitude.inversion u * (TraceAmplitude.inversion u).transpose = 1 := fun u hu ↦ by
    have ho := TraceAmplitude.inversion_orthogonal u hu.ne'
    rw [inversion_symm4 u] at ho ⊢
    exact ho
  set P := TraceAmplitude.inversion z₁ * TraceAmplitude.inversion z₂ *
    TraceAmplitude.inversion z₃ * TraceAmplitude.inversion z₄
  have hP_orth : P.transpose * P = 1 :=
    orth4_mul (orth4_mul (orth4_mul
      (TraceAmplitude.inversion_orthogonal z₁ hz₁_pos.ne')
      (TraceAmplitude.inversion_orthogonal z₂ hz₂_pos.ne'))
      (TraceAmplitude.inversion_orthogonal z₃ hz₃_pos.ne'))
      (TraceAmplitude.inversion_orthogonal z₄ hz₄_pos.ne')
  have hfrob_P : matFrobSq4 (P - 1) ≤ 1 / 25 := by
    have h4 : matFrobSq4 (P - 1) ≤
        4 * (matFrobSq4 (TraceAmplitude.inversion z₁ - TraceAmplitude.inversion w₁) +
          matFrobSq4 (TraceAmplitude.inversion z₂ - TraceAmplitude.inversion w₂) +
          matFrobSq4 (TraceAmplitude.inversion z₃ - TraceAmplitude.inversion w₃) +
          matFrobSq4 (TraceAmplitude.inversion z₄ - TraceAmplitude.inversion w₄)) :=
      matFrobSq4_prod4_sub_one_le (A₁ := TraceAmplitude.inversion z₁)
        (horth_r z₂ hz₂_pos) (horth_r z₃ hz₃_pos) (horth_r z₄ hz₄_pos)
        (TraceAmplitude.inversion_orthogonal w₁ (by linarith))
        (TraceAmplitude.inversion_orthogonal w₂ (by linarith))
        (TraceAmplitude.inversion_orthogonal w₃ (by linarith)) hhol
    linarith [hb₁.2.2, hb₂.2.2, hb₃.2.2, hb₄.2.2]
  obtain ⟨htr_lo, htr_hi⟩ := extSqMat_trace_bounds_of_orth hP_orth
  have hcyc_eq : ymCycleTrace z₁ z₂ z₃ z₄ = (extSqMat P).trace := ymCycleTrace_eq_product _ _ _ _
  have hcyc_lo : (148 / 25 : ℝ) ≤ ymCycleTrace z₁ z₂ z₃ z₄ := by rw [hcyc_eq]; linarith
  have hcyc_hi : ymCycleTrace z₁ z₂ z₃ z₄ ≤ 6 := by rw [hcyc_eq]; exact htr_hi
  have hDz_lo : (125 / 128 : ℝ) ^ 8 * D_w ≤ D_z := by
    have s1 : ((125 / 128 : ℝ) * TraceAmplitude.normSq w₁) ^ 2 ≤ (TraceAmplitude.normSq z₁) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb₁.1 2
    have s2 : ((125 / 128 : ℝ) * TraceAmplitude.normSq w₂) ^ 2 ≤ (TraceAmplitude.normSq z₂) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb₂.1 2
    have s3 : ((125 / 128 : ℝ) * TraceAmplitude.normSq w₃) ^ 2 ≤ (TraceAmplitude.normSq z₃) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb₃.1 2
    have s4 : ((125 / 128 : ℝ) * TraceAmplitude.normSq w₄) ^ 2 ≤ (TraceAmplitude.normSq z₄) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb₄.1 2
    have hm12 := mul_le_mul s1 s2 (by positivity) (by positivity)
    have hm34 := mul_le_mul s3 s4 (by positivity) (by positivity)
    have hm := mul_le_mul hm12 hm34 (by positivity) (by positivity)
    dsimp only [D_w, D_z] at hm ⊢
    linarith [show ((125 / 128 : ℝ) * TraceAmplitude.normSq w₁) ^ 2 *
        ((125 / 128 : ℝ) * TraceAmplitude.normSq w₂) ^ 2 *
        (((125 / 128 : ℝ) * TraceAmplitude.normSq w₃) ^ 2 *
          ((125 / 128 : ℝ) * TraceAmplitude.normSq w₄) ^ 2) =
      (125 / 128 : ℝ) ^ 8 * D_w by dsimp only [D_w]; ring]
  have hDz_hi : D_z ≤ (131 / 128 : ℝ) ^ 8 * D_w := by
    have s1 : (TraceAmplitude.normSq z₁) ^ 2 ≤ ((131 / 128 : ℝ) * TraceAmplitude.normSq w₁) ^ 2 :=
      pow_le_pow_left₀ hz₁_pos.le hb₁.2.1 2
    have s2 : (TraceAmplitude.normSq z₂) ^ 2 ≤ ((131 / 128 : ℝ) * TraceAmplitude.normSq w₂) ^ 2 :=
      pow_le_pow_left₀ hz₂_pos.le hb₂.2.1 2
    have s3 : (TraceAmplitude.normSq z₃) ^ 2 ≤ ((131 / 128 : ℝ) * TraceAmplitude.normSq w₃) ^ 2 :=
      pow_le_pow_left₀ hz₃_pos.le hb₃.2.1 2
    have s4 : (TraceAmplitude.normSq z₄) ^ 2 ≤ ((131 / 128 : ℝ) * TraceAmplitude.normSq w₄) ^ 2 :=
      pow_le_pow_left₀ hz₄_pos.le hb₄.2.1 2
    have hm12 := mul_le_mul s1 s2 (by positivity) (by positivity)
    have hm34 := mul_le_mul s3 s4 (by positivity) (by positivity)
    have hm := mul_le_mul hm12 hm34 (by positivity) (by positivity)
    dsimp only [D_w, D_z] at hm ⊢
    linarith [show ((131 / 128 : ℝ) * TraceAmplitude.normSq w₁) ^ 2 *
        ((131 / 128 : ℝ) * TraceAmplitude.normSq w₂) ^ 2 *
        (((131 / 128 : ℝ) * TraceAmplitude.normSq w₃) ^ 2 *
          ((131 / 128 : ℝ) * TraceAmplitude.normSq w₄) ^ 2) =
      (131 / 128 : ℝ) ^ 8 * D_w by dsimp only [D_w]; ring]
  have hDw_pos : 0 < D_w := by dsimp only [D_w]; positivity
  have hDz_pos : 0 < D_z := by dsimp only [D_z]; positivity
  have hnum_lo : (3 / 4 : ℝ) * 6 * (131 / 128 : ℝ) ^ 8 ≤ 148 / 25 := by norm_num
  have hnum_hi : (6 : ℝ) ≤ (5 / 4 : ℝ) * 6 * (125 / 128 : ℝ) ^ 8 := by norm_num
  refine ⟨?_, ?_⟩
  · calc (3 / 4 : ℝ) * (6 / D_w)
        ≤ ((148 / 25 : ℝ) / (131 / 128 : ℝ) ^ 8) / D_w := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hDw_pos, le_div_iff₀ (by positivity)]
          linarith
      _ = (148 / 25 : ℝ) / ((131 / 128 : ℝ) ^ 8 * D_w) := div_div _ _ _
      _ ≤ ymCycleTrace z₁ z₂ z₃ z₄ / D_z :=
          div_le_div₀ (by positivity) hcyc_lo hDz_pos hDz_hi
  · calc ymCycleTrace z₁ z₂ z₃ z₄ / D_z
        ≤ 6 / ((125 / 128 : ℝ) ^ 8 * D_w) :=
          div_le_div₀ (by norm_num) hcyc_hi (by positivity) hDz_lo
      _ = (6 / (125 / 128 : ℝ) ^ 8) / D_w := (div_div _ _ _).symm
      _ ≤ (5 / 4 : ℝ) * (6 / D_w) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hDw_pos, div_le_iff₀ (by positivity)]
          linarith

private lemma ymFreeUrsell4_smul_pos (d_L : ℕ) {r : ℝ} (hr : 0 < r) (y : Fin 4 → Spacetime4) :
    ymFreeUrsell4 d_L (fun i ↦ r • y i) = r⁻¹ ^ 16 * ymFreeUrsell4 d_L y := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hsub : ∀ i j : Fin 4, r • y i - r • y j = r • (y i - y j) :=
    fun i j ↦ (smul_sub r (y i) (y j)).symm
  have hns : ∀ z : Spacetime4, TraceAmplitude.normSq (r • z) = r ^ 2 * TraceAmplitude.normSq z := by
    intro z
    unfold TraceAmplitude.normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hinv : ∀ z : Spacetime4, TraceAmplitude.inversion (r • z) = TraceAmplitude.inversion z := by
    intro z
    ext a b
    simp only [TraceAmplitude.inversion, hns z, Pi.smul_apply, smul_eq_mul]
    by_cases hz : TraceAmplitude.normSq z = 0
    · simp [hz]
    · field_simp [hr_ne, hz]
  have hcyc : ∀ z₁ z₂ z₃ z₄ : Spacetime4,
      ymCycleTrace (r • z₁) (r • z₂) (r • z₃) (r • z₄) = ymCycleTrace z₁ z₂ z₃ z₄ := by
    intro z₁ z₂ z₃ z₄
    unfold ymCycleTrace
    rw [hinv, hinv, hinv, hinv]
  unfold ymFreeUrsell4
  simp only [hsub, hcyc, hns]
  have hr16 : ∀ a b c d : ℝ,
      (r ^ 2 * a) ^ 2 * (r ^ 2 * b) ^ 2 * (r ^ 2 * c) ^ 2 * (r ^ 2 * d) ^ 2 =
        r ^ 16 * (a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2) := fun a b c d ↦ by ring
  simp only [hr16]
  field_simp [hr_ne, Real.pi_pos.ne']

private lemma ymFreeUrsell4_squareConfig4D_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {r : ℝ} (hr : 0 < r) :
    0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r) := by
  have hd_pos : 0 < lieDimOf G L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hpu1 := planar_square_48_wick_budget_reconciles_ymFreeUrsell4 hd_pos hr
  rw [← hpu1.2.2.2.2.2.1]
  have hdR : (0 : ℝ) < (lieDimOf G L : ℝ) := Nat.cast_pos.mpr hd_pos
  have hbud : (0 : ℝ) < (wickSquare48TotalBudget : ℝ) := by
    rw [hpu1.2.2.2.1]; norm_num
  positivity

/-- **Narrow-Corner Planar-Square Variation Bound (`ymFreeUrsell4_uvPlanarSquare_rel_variation`):**
    Across every spacetime quadruple `x : SpacetimeN 4` in the support of
    `uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀` (`ρ = r₀ / 256`), the continuum single-loop 4-gluon
    box amplitude `ymFreeUrsell4 (lieDimOf G L) x` varies by at most `1 / 4` relative to its
    exact corner value on `squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)`. -/
theorem ymFreeUrsell4_uvPlanarSquare_rel_variation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (s₀ : ℕ)
    {x : SpacetimeN 4}
    (hx : ∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) :
    let r₀ := uvOctaveScale ℓ_conf s₀ / 20
    |ymFreeUrsell4 (lieDimOf G L) x -
        ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀)| ≤
      (1 / 4 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) := by
  intro r₀
  have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
  have hρ : 0 < uvOctaveScale ℓ_conf s₀ / 5120 := by unfold uvOctaveScale; positivity
  have hρ_le : uvOctaveScale ℓ_conf s₀ / 5120 ≤ r₀ / 8 := by dsimp only [r₀]; linarith
  have hprops := planarSquareBumpQuadruple4D_props hr₀ hρ hρ_le
  set y : Fin 4 → Spacetime4 := fun i ↦ r₀⁻¹ • x i
  have hy_bound : ∀ (i : Fin 4) (μ : Fin 4), |y i μ - squareConfig4D 1 i μ| ≤ 1 / 256 := by
    intro i μ
    have hc := (hprops.2.2.2.2.1 i (x i) (hx i)).1 μ
    have hsq_eq : squareConfig4D r₀ i μ = r₀ * squareConfig4D 1 i μ := by
      fin_cases i <;> fin_cases μ <;> simp [squareConfig4D]
    have hdiff : y i μ - squareConfig4D 1 i μ = r₀⁻¹ * (x i μ - squareConfig4D r₀ i μ) := by
      dsimp only [y]; rw [Pi.smul_apply, smul_eq_mul, hsq_eq]; field_simp [hr₀.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hr₀)]
    have hlt : |x i μ - squareConfig4D r₀ i μ| ≤ r₀ / 256 := by
      dsimp only [r₀] at hc ⊢; linarith
    calc r₀⁻¹ * |x i μ - squareConfig4D r₀ i μ|
        ≤ r₀⁻¹ * (r₀ / 256) := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr hr₀.le)
      _ = 1 / 256 := by field_simp [hr₀.ne']
  have hd_pos : 0 < lieDimOf G L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hhols := (ym_square_holonomies_and_ratio hd_pos one_pos one_ne_zero).1
  set c := squareConfig4D 1
  have b01 := unitSquare_edge_perturbation_bounds hy_bound (show (0 : Fin 4) ≠ 1 by decide)
  have b12 := unitSquare_edge_perturbation_bounds hy_bound (show (1 : Fin 4) ≠ 2 by decide)
  have b23 := unitSquare_edge_perturbation_bounds hy_bound (show (2 : Fin 4) ≠ 3 by decide)
  have b30 := unitSquare_edge_perturbation_bounds hy_bound (show (3 : Fin 4) ≠ 0 by decide)
  have b13 := unitSquare_edge_perturbation_bounds hy_bound (show (1 : Fin 4) ≠ 3 by decide)
  have b32 := unitSquare_edge_perturbation_bounds hy_bound (show (3 : Fin 4) ≠ 2 by decide)
  have b20 := unitSquare_edge_perturbation_bounds hy_bound (show (2 : Fin 4) ≠ 0 by decide)
  have b02 := unitSquare_edge_perturbation_bounds hy_bound (show (0 : Fin 4) ≠ 2 by decide)
  have b21 := unitSquare_edge_perturbation_bounds hy_bound (show (2 : Fin 4) ≠ 1 by decide)
  have cyc1 := cycle_term_perturbation_bounds
    (unitSquare_diff_normSq_ge_one (by decide)) (unitSquare_diff_normSq_ge_one (by decide))
    (unitSquare_diff_normSq_ge_one (by decide)) (unitSquare_diff_normSq_ge_one (by decide))
    b01 b12 b23 b30 hhols.1
  have cyc2 := cycle_term_perturbation_bounds
    (unitSquare_diff_normSq_ge_one (by decide)) (unitSquare_diff_normSq_ge_one (by decide))
    (unitSquare_diff_normSq_ge_one (by decide)) (unitSquare_diff_normSq_ge_one (by decide))
    b01 b13 b32 b20 hhols.2.1
  have cyc3 := cycle_term_perturbation_bounds
    (unitSquare_diff_normSq_ge_one (by decide)) (unitSquare_diff_normSq_ge_one (by decide))
    (unitSquare_diff_normSq_ge_one (by decide)) (unitSquare_diff_normSq_ge_one (by decide))
    b02 b21 b13 b30 hhols.2.2
  have hc1_eq : ymCycleTrace (c 0 - c 1) (c 1 - c 2) (c 2 - c 3) (c 3 - c 0) = 6 := by
    rw [ymCycleTrace_eq_product, hhols.1, extSqMat_trace_one]
  have hc2_eq : ymCycleTrace (c 0 - c 1) (c 1 - c 3) (c 3 - c 2) (c 2 - c 0) = 6 := by
    rw [ymCycleTrace_eq_product, hhols.2.1, extSqMat_trace_one]
  have hc3_eq : ymCycleTrace (c 0 - c 2) (c 2 - c 1) (c 1 - c 3) (c 3 - c 0) = 6 := by
    rw [ymCycleTrace_eq_product, hhols.2.2, extSqMat_trace_one]
  have hpref_nn : 0 ≤ 256 * (lieDimOf G L : ℝ) / Real.pi ^ 8 := by positivity
  have hy_encl : |ymFreeUrsell4 (lieDimOf G L) y - ymFreeUrsell4 (lieDimOf G L) c| ≤
      (1 / 4 : ℝ) * ymFreeUrsell4 (lieDimOf G L) c := by
    unfold ymFreeUrsell4
    rw [hc1_eq, hc2_eq, hc3_eq]
    have hsum_lo := add_le_add (add_le_add cyc1.1 cyc2.1) cyc3.1
    have hsum_hi := add_le_add (add_le_add cyc1.2 cyc2.2) cyc3.2
    rw [← mul_add, ← mul_add] at hsum_lo hsum_hi
    have hm_lo := mul_le_mul_of_nonneg_left hsum_lo hpref_nn
    have hm_hi := mul_le_mul_of_nonneg_left hsum_hi hpref_nn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_eq : x = fun i ↦ r₀ • y i := by
    funext i; dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  have hsq_r₀ : squareConfig4D r₀ = fun i ↦ r₀ • c i := by
    funext i; ext μ; fin_cases i <;> fin_cases μ <;> simp [c, squareConfig4D]
  rw [hx_eq, hsq_r₀, ymFreeUrsell4_smul_pos _ hr₀, ymFreeUrsell4_smul_pos _ hr₀,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < r₀⁻¹ ^ 16), ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left hy_encl (by positivity)

/-!
## Section 3: Exact `r`-Step `iterStapledBoltzmann4D` Four-Point Cumulant Pushforward & Wick Cancel
-/

/-- Coarse connected four-point cumulant on `Link4D Nc → G` under the `r`-step blocked Boltzmann
    measure `iterStapledBoltzmann4D G s aSeq β₀ Nc r`. -/
def iterCoarseCumulant4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Φ : Fin 4 → (Link4D Nc → G) → ℝ) : ℝ :=
  iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V) -
    iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 2 V * Φ 3 V) -
    iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 2 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 3 V) -
    iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 3 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 2 V)

/-- Conditional two-point fibre covariance given coarse configuration `V : Link4D Nc → G`. -/
def iterCondCov2
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (F₁ F₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U * F₂ U) V -
    iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V

/-- Conditional four-point fibre factorization defect given `V : Link4D Nc → G`. -/
def iterCondProdDefect4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (F : Fin 4 → (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  iterCondExpect G s aSeq β₀ Nc r (fun U ↦ ∏ i : Fin 4, F i U) V -
    ∏ i : Fin 4, iterCondExpect G s aSeq β₀ Nc r (F i) V

private lemma iterCoarseExpect_add_cont
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Φ₁ Φ₂ : (Link4D Nc → G) → ℝ} (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) :
    iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ₁ V + Φ₂ V) =
      iterCoarseExpect G s aSeq β₀ Nc r Φ₁ + iterCoarseExpect G s aSeq β₀ Nc r Φ₂ := by
  have hB : Continuous (iterStapledBoltzmann4D G s aSeq β₀ Nc r) :=
    continuous_iterStapledWeight G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
  unfold iterCoarseExpect
  rw [← add_div]
  congr 1
  have hrew : (fun V : Link4D Nc → G ↦
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V * (Φ₁ V + Φ₂ V)) =
      fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V * Φ₁ V +
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V * Φ₂ V := by funext V; ring
  rw [hrew]
  exact integral_add
    (integrable_continuous_linkHaar4D G (hB.mul hΦ₁))
    (integrable_continuous_linkHaar4D G (hB.mul hΦ₂))

private lemma iterCoarseExpect_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Φ : (Link4D Nc → G) → ℝ} (hΦ : Continuous Φ) {M : ℝ} (hM : ∀ V, |Φ V| ≤ M) :
    |iterCoarseExpect G s aSeq β₀ Nc r Φ| ≤ M := by
  let B := iterStapledBoltzmann4D G s aSeq β₀ Nc r
  have hB_cont : Continuous B :=
    continuous_iterStapledWeight G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
  have hB_pos : ∀ V, 0 < B V :=
    iterStapledWeight_pos G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
      (fun _ ↦ Real.exp_pos _)
  have hZ_pos : 0 < wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
  unfold iterCoarseExpect
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ V : Link4D Nc → G, B V * Φ V ∂(linkHaar4D G Nc)|
      ≤ ∫ V : Link4D Nc → G, ‖B V * Φ V‖ ∂(linkHaar4D G Nc) :=
        (Real.norm_eq_abs _).symm.trans_le (MeasureTheory.norm_integral_le_integral_norm _)
    _ ≤ ∫ V : Link4D Nc → G, B V * M ∂(linkHaar4D G Nc) := by
        refine integral_mono
          (integrable_continuous_linkHaar4D G (hB_cont.mul hΦ).norm)
          (integrable_continuous_linkHaar4D G (hB_cont.mul continuous_const))
          fun V ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hB_pos V)]
        exact mul_le_mul_of_nonneg_left (hM V) (hB_pos V).le
    _ = M * wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
        rw [integral_mul_const, iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r, mul_comm]

/-- **Exact `r`-Step Multiscale Pushforward of `connSiteCumulant4`
    (`ymExpect4D_connSiteCumulant4_eq_iterStapled_decomp`):**
    On `Nf = scaleBox4D r Nc`, the bare four-site connected Wilson cumulant `connSiteCumulant4`
    equals `iterCoarseCumulant4` of the `r`-step conditional expectations `iterCondExpect` plus
    the exact conditional four-point and pair-fibre covariance defects. -/
theorem ymExpect4D_connSiteCumulant4_eq_iterStapled_decomp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : Site4D (scaleBox4D r Nc) → (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (σ : Fin 4 → Site4D (scaleBox4D r Nc)) :
    let F : Fin 4 → (Link4D (scaleBox4D r Nc) → G) → ℝ :=
      fun i ↦ centred s β₀ (scaleBox4D r Nc) φ (σ i)
    let M : Fin 4 → (Link4D Nc → G) → ℝ :=
      fun i ↦ iterCondExpect G s aSeq β₀ Nc r (F i)
    let E₂ := fun i j : Fin 4 ↦ iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ M i V * M j V)
    let C₂ := fun i j : Fin 4 ↦
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (F i) (F j))
    connSiteCumulant4 G s β₀ (scaleBox4D r Nc) φ σ =
      iterCoarseCumulant4 G s aSeq β₀ Nc r M +
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondProdDefect4 G s aSeq β₀ Nc r F) -
        (E₂ 0 1 * C₂ 2 3 + C₂ 0 1 * E₂ 2 3 + C₂ 0 1 * C₂ 2 3) -
        (E₂ 0 2 * C₂ 1 3 + C₂ 0 2 * E₂ 1 3 + C₂ 0 2 * C₂ 1 3) -
        (E₂ 0 3 * C₂ 1 2 + C₂ 0 3 * E₂ 1 2 + C₂ 0 3 * C₂ 1 2) := by
  intro F M E₂ C₂
  have hF_cont : ∀ i : Fin 4, Continuous (F i) :=
    fun i ↦ (hcont (σ i)).sub continuous_const
  have hM_cont : ∀ i : Fin 4, Continuous (M i) :=
    fun i ↦ continuous_iterCondExpect G hs aSeq β₀ Nc r (hF_cont i)
  have heq_tower : ∀ {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous H →
      ymExpect4D G s β₀ (scaleBox4D r Nc) H =
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondExpect G s aSeq β₀ Nc r H) := fun hH ↦ by
    rw [ymExpect4D_eq_iterStapled_expect G hs aSeq β₀ Nc r hH,
      iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    rfl
  have hprod4_cont : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ ∏ i : Fin 4, F i U) :=
    continuous_finsetProd Finset.univ fun i _ ↦ hF_cont i
  have hMprod_cont : Continuous (fun V : Link4D Nc → G ↦ ∏ i : Fin 4, M i V) :=
    continuous_finsetProd Finset.univ fun i _ ↦ hM_cont i
  have hdef4_cont : Continuous (iterCondProdDefect4 G s aSeq β₀ Nc r F) :=
    (continuous_iterCondExpect G hs aSeq β₀ Nc r hprod4_cont).sub hMprod_cont
  have h4_split : ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ ∏ i : Fin 4, F i U) =
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, M i V) +
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondProdDefect4 G s aSeq β₀ Nc r F) := by
    rw [heq_tower hprod4_cont]
    have hsum : iterCondExpect G s aSeq β₀ Nc r (fun U ↦ ∏ i : Fin 4, F i U) =
        fun V ↦ (∏ i : Fin 4, M i V) + iterCondProdDefect4 G s aSeq β₀ Nc r F V := by
      funext V; unfold iterCondProdDefect4; dsimp only [M]; ring
    rw [hsum, iterCoarseExpect_add_cont hs aSeq β₀ Nc r hMprod_cont hdef4_cont]
  have h2_split : ∀ i j : Fin 4,
      ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F i U * F j U) = E₂ i j + C₂ i j := by
    intro i j
    rw [heq_tower (H := fun U ↦ F i U * F j U) ((hF_cont i).mul (hF_cont j))]
    have hcov_cont : Continuous (iterCondCov2 G s aSeq β₀ Nc r (F i) (F j)) :=
      (continuous_iterCondExpect G hs aSeq β₀ Nc r ((hF_cont i).mul (hF_cont j))).sub
        ((hM_cont i).mul (hM_cont j))
    have hsum : iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F i U * F j U) =
        fun V ↦ (M i V * M j V) + iterCondCov2 G s aSeq β₀ Nc r (F i) (F j) V := by
      funext V; unfold iterCondCov2; dsimp only [M]; ring
    rw [hsum, iterCoarseExpect_add_cont hs aSeq β₀ Nc r
      (Φ₁ := fun V ↦ M i V * M j V) ((hM_cont i).mul (hM_cont j)) hcov_cont]
  unfold connSiteCumulant4 iterCoarseCumulant4
  change ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ ∏ i : Fin 4, F i U) -
      ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F 0 U * F 1 U) *
        ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F 2 U * F 3 U) -
      ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F 0 U * F 2 U) *
        ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F 1 U * F 3 U) -
      ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F 0 U * F 3 U) *
        ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F 1 U * F 2 U) = _
  rw [h4_split, h2_split 0 1, h2_split 2 3, h2_split 0 2, h2_split 1 3, h2_split 0 3, h2_split 1 2]
  dsimp only [E₂]
  ring

private lemma abs_prod4_sub_le {a b : Fin 4 → ℝ} {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hb : ∀ i : Fin 4, |b i| ≤ B) (hdiff : ∀ i : Fin 4, |a i - b i| ≤ ε) :
    |(∏ i : Fin 4, a i) - (∏ i : Fin 4, b i)| ≤ 4 * (B + ε) ^ 3 * ε := by
  have ha : ∀ i : Fin 4, |a i| ≤ B + ε := fun i ↦ by
    calc |a i| = |(a i - b i) + b i| := congrArg abs (by ring)
      _ ≤ |a i - b i| + |b i| := abs_add_le _ _
      _ ≤ B + ε := by linarith [hdiff i, hb i]
  have hb' : ∀ i : Fin 4, |b i| ≤ B + ε := fun i ↦ (hb i).trans (by linarith)
  have htel : (∏ i : Fin 4, a i) - (∏ i : Fin 4, b i) =
      (a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3 + (b 0 * b 1 * b 2) * (a 3 - b 3) := by
    simp only [Fin.prod_univ_four]; ring
  rw [htel]
  have htri : |(a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3 + (b 0 * b 1 * b 2) * (a 3 - b 3)| ≤
      |a 0 - b 0| * (|a 1| * |a 2| * |a 3|) + |b 0| * |a 1 - b 1| * (|a 2| * |a 3|) +
        (|b 0| * |b 1|) * |a 2 - b 2| * |a 3| + (|b 0| * |b 1| * |b 2|) * |a 3 - b 3| := by
    have t1 := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
      (b 0 * b 1) * (a 2 - b 2) * a 3) ((b 0 * b 1 * b 2) * (a 3 - b 3))
    have t2 := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3))
      ((b 0 * b 1) * (a 2 - b 2) * a 3)
    have t3 := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3)) (b 0 * (a 1 - b 1) * (a 2 * a 3))
    simp only [abs_mul] at t1 t2 t3
    linarith
  have p3 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ B + ε → y ≤ B + ε → z ≤ B + ε → x * y * z ≤ (B + ε) ^ 3 := by
    intro x y z hx hy hz h1 h2 h3
    calc x * y * z ≤ (B + ε) * (B + ε) * (B + ε) :=
          mul_le_mul (mul_le_mul h1 h2 hy (by positivity)) h3 hz (by positivity)
      _ = (B + ε) ^ 3 := by ring
  have s1 : |a 0 - b 0| * (|a 1| * |a 2| * |a 3|) ≤ ε * (B + ε) ^ 3 :=
    mul_le_mul (hdiff 0)
      (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (ha 1) (ha 2) (ha 3))
      (by positivity) hε
  have s2 : |b 0| * |a 1 - b 1| * (|a 2| * |a 3|) ≤ ε * (B + ε) ^ 3 := by
    calc |b 0| * |a 1 - b 1| * (|a 2| * |a 3|)
        = |a 1 - b 1| * (|b 0| * |a 2| * |a 3|) := by ring
      _ ≤ ε * (B + ε) ^ 3 := mul_le_mul (hdiff 1)
          (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hb' 0) (ha 2) (ha 3))
          (by positivity) hε
  have s3 : (|b 0| * |b 1|) * |a 2 - b 2| * |a 3| ≤ ε * (B + ε) ^ 3 := by
    calc (|b 0| * |b 1|) * |a 2 - b 2| * |a 3|
        = |a 2 - b 2| * (|b 0| * |b 1| * |a 3|) := by ring
      _ ≤ ε * (B + ε) ^ 3 := mul_le_mul (hdiff 2)
          (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hb' 0) (hb' 1) (ha 3))
          (by positivity) hε
  have s4 : (|b 0| * |b 1| * |b 2|) * |a 3 - b 3| ≤ ε * (B + ε) ^ 3 := by
    calc (|b 0| * |b 1| * |b 2|) * |a 3 - b 3|
        = |a 3 - b 3| * (|b 0| * |b 1| * |b 2|) := by ring
      _ ≤ ε * (B + ε) ^ 3 := mul_le_mul (hdiff 3)
          (p3 _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hb' 0) (hb' 1) (hb' 2))
          (by positivity) hε
  linarith

/-- **Quantitative `r`-Step Four-Point Localization & Fibre-Cluster Transfer Bound
    (`connSiteCumulant4_iterStapled_local_transfer_le`):**
    Extending `UVMultiscalePolymerDescent4D.iterCondExpect_local_shell_cov_diff_le` (`UVD2e`) from
    2-point covariances to `connSiteCumulant4`: whenever `iterCondExpect ... (Z * F_i)` decomposes
    into a localized coarse observable `Φ_i` (`|Φ_i V| ≤ M_loc`) plus a spanning polymer tail
    (`≤ ε_tail`) and conditional fibre cross-defects across separated blocks are bounded by
    `ε_fib4` and `ε_fib2`, the rescaled bare cumulant `Z^4 * connSiteCumulant4` differs from
    `iterCoarseCumulant4 ... Φ` by a vanishing polynomial in `(ε_tail, ε_fib2, ε_fib4)`. -/
theorem connSiteCumulant4_iterStapled_local_transfer_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ Z : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : Site4D (scaleBox4D r Nc) → (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (σ : Fin 4 → Site4D (scaleBox4D r Nc))
    {Φ : Fin 4 → (Link4D Nc → G) → ℝ} (hΦ : ∀ i, Continuous (Φ i))
    {M_loc ε_tail ε_fib2 ε_fib4 : ℝ}
    (hM : 0 ≤ M_loc) (hε_t : 0 ≤ ε_tail) (hε_f2 : 0 ≤ ε_fib2)
    (hloc : ∀ (i : Fin 4) (V : Link4D Nc → G), |Φ i V| ≤ M_loc)
    (htail : ∀ (i : Fin 4) (V : Link4D Nc → G),
      |iterCondExpect G s aSeq β₀ Nc r
        (fun U ↦ Z * centred s β₀ (scaleBox4D r Nc) φ (σ i) U) V - Φ i V| ≤ ε_tail)
    (hfib4 : ∀ V : Link4D Nc → G,
      |iterCondProdDefect4 G s aSeq β₀ Nc r
        (fun i U ↦ Z * centred s β₀ (scaleBox4D r Nc) φ (σ i) U) V| ≤ ε_fib4)
    (hfib2 : ∀ i j : Fin 4, i ≠ j → ∀ V : Link4D Nc → G,
      |iterCondCov2 G s aSeq β₀ Nc r
        (fun U ↦ Z * centred s β₀ (scaleBox4D r Nc) φ (σ i) U)
        (fun U ↦ Z * centred s β₀ (scaleBox4D r Nc) φ (σ j) U) V| ≤ ε_fib2) :
    |Z ^ 4 * connSiteCumulant4 G s β₀ (scaleBox4D r Nc) φ σ -
        iterCoarseCumulant4 G s aSeq β₀ Nc r Φ| ≤
      ε_fib4 + 4 * (M_loc + ε_tail) ^ 3 * ε_tail +
        6 * (M_loc + ε_tail) ^ 2 * (2 * M_loc * ε_tail + ε_tail ^ 2) +
        3 * (2 * (M_loc + ε_tail) ^ 2 * ε_fib2 + ε_fib2 ^ 2) := by
  let F₀ : Fin 4 → (Link4D (scaleBox4D r Nc) → G) → ℝ :=
    fun i ↦ centred s β₀ (scaleBox4D r Nc) φ (σ i)
  let FZ : Fin 4 → (Link4D (scaleBox4D r Nc) → G) → ℝ := fun i U ↦ Z * F₀ i U
  let MZ : Fin 4 → (Link4D Nc → G) → ℝ := fun i ↦ iterCondExpect G s aSeq β₀ Nc r (FZ i)
  have hF₀_cont : ∀ i, Continuous (F₀ i) := fun i ↦ (hcont (σ i)).sub continuous_const
  have hFZ_cont : ∀ i, Continuous (FZ i) := fun i ↦ continuous_const.mul (hF₀_cont i)
  have hMZ_cont : ∀ i, Continuous (MZ i) :=
    fun i ↦ continuous_iterCondExpect G hs aSeq β₀ Nc r (hFZ_cont i)
  have hMZ_eq : ∀ (i : Fin 4) (V : Link4D Nc → G),
      MZ i V = Z * iterCondExpect G s aSeq β₀ Nc r (F₀ i) V :=
    fun i V ↦ iterCondExpect_const_mul G s aSeq β₀ Z Nc r (F₀ i) V
  have hMZ_bdd : ∀ (i : Fin 4) (V : Link4D Nc → G), |MZ i V| ≤ M_loc + ε_tail := fun i V ↦ by
    calc |MZ i V| = |(MZ i V - Φ i V) + Φ i V| := congrArg abs (by ring)
      _ ≤ |MZ i V - Φ i V| + |Φ i V| := abs_add_le _ _
      _ ≤ M_loc + ε_tail := by linarith [htail i V, hloc i V]
  set K₁ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 1 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 2) (FZ 3)) +
    iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 0) (FZ 1)) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 2 V * MZ 3 V) +
    iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 0) (FZ 1)) *
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 2) (FZ 3))
  set K₂ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 2 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 1) (FZ 3)) +
    iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 0) (FZ 2)) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 1 V * MZ 3 V) +
    iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 0) (FZ 2)) *
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 1) (FZ 3))
  set K₃ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 3 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 1) (FZ 2)) +
    iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 0) (FZ 3)) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 1 V * MZ 2 V) +
    iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 0) (FZ 3)) *
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ 1) (FZ 2))
  have hscale_id : Z ^ 4 * connSiteCumulant4 G s β₀ (scaleBox4D r Nc) φ σ =
      iterCoarseCumulant4 G s aSeq β₀ Nc r MZ +
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondProdDefect4 G s aSeq β₀ Nc r FZ) -
        K₁ - K₂ - K₃ := by
    rw [ymExpect4D_connSiteCumulant4_eq_iterStapled_decomp G hs aSeq β₀ Nc r hcont σ]
    have hZ_pull : ∀ (g : (Link4D Nc → G) → ℝ) (c : ℝ),
        c * iterCoarseExpect G s aSeq β₀ Nc r g =
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ c * g V) := fun g c ↦ by
      unfold iterCoarseExpect
      rw [← mul_div_assoc, ← integral_const_mul]
      have hfn : (fun V : Link4D Nc → G ↦
            c * (iterStapledBoltzmann4D G s aSeq β₀ Nc r V * g V)) =
          fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V * (c * g V) := by funext V; ring
      rw [hfn]
    have hd4 : (fun V ↦ Z ^ 4 * iterCondProdDefect4 G s aSeq β₀ Nc r F₀ V) =
        iterCondProdDefect4 G s aSeq β₀ Nc r FZ := by
      funext V
      change Z ^ 4 * (iterCondExpect G s aSeq β₀ Nc r (fun U ↦ ∏ i : Fin 4, F₀ i U) V -
          ∏ i : Fin 4, iterCondExpect G s aSeq β₀ Nc r (F₀ i) V) =
        iterCondExpect G s aSeq β₀ Nc r (fun U ↦ ∏ i : Fin 4, FZ i U) V -
          ∏ i : Fin 4, MZ i V
      have hp1 : (fun U ↦ ∏ i : Fin 4, FZ i U) = fun U ↦ Z ^ 4 * ∏ i : Fin 4, F₀ i U := by
        funext U; simp only [FZ, Fin.prod_univ_four]; ring
      rw [hp1, iterCondExpect_const_mul]
      simp only [Fin.prod_univ_four, hMZ_eq]
      ring
    have hcov_z : ∀ i j : Fin 4,
        (fun V ↦ Z ^ 2 * iterCondCov2 G s aSeq β₀ Nc r (F₀ i) (F₀ j) V) =
          iterCondCov2 G s aSeq β₀ Nc r (FZ i) (FZ j) := fun i j ↦ by
      funext V
      change Z ^ 2 * (iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₀ i U * F₀ j U) V -
          iterCondExpect G s aSeq β₀ Nc r (F₀ i) V * iterCondExpect G s aSeq β₀ Nc r (F₀ j) V) =
        iterCondExpect G s aSeq β₀ Nc r (fun U ↦ FZ i U * FZ j U) V - MZ i V * MZ j V
      have hp : (fun U ↦ FZ i U * FZ j U) = fun U ↦ Z ^ 2 * (F₀ i U * F₀ j U) := by
        funext U; dsimp only [FZ]; ring
      rw [hp, iterCondExpect_const_mul, hMZ_eq i V, hMZ_eq j V]
      ring
    have he2_z : ∀ i j : Fin 4,
        Z ^ 2 * iterCoarseExpect G s aSeq β₀ Nc r
            (fun V ↦ iterCondExpect G s aSeq β₀ Nc r (F₀ i) V *
              iterCondExpect G s aSeq β₀ Nc r (F₀ j) V) =
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V) := fun i j ↦ by
      rw [hZ_pull _ (Z ^ 2)]
      have hfn : (fun V : Link4D Nc → G ↦
            Z ^ 2 * (iterCondExpect G s aSeq β₀ Nc r (F₀ i) V *
              iterCondExpect G s aSeq β₀ Nc r (F₀ j) V)) =
          fun V ↦ MZ i V * MZ j V := by
        funext V; rw [hMZ_eq i V, hMZ_eq j V]; ring
      rw [hfn]
    have hc2_z : ∀ i j : Fin 4,
        Z ^ 2 * iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (F₀ i) (F₀ j)) =
          iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ i) (FZ j)) := by
      intro i j
      rw [hZ_pull _ (Z ^ 2), hcov_z i j]
    have h4_z : Z ^ 4 * iterCoarseExpect G s aSeq β₀ Nc r
          (fun V ↦ ∏ i : Fin 4, iterCondExpect G s aSeq β₀ Nc r (F₀ i) V) =
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, MZ i V) := by
      rw [hZ_pull _ (Z ^ 4)]
      have hfn : (fun V : Link4D Nc → G ↦
            Z ^ 4 * ∏ i : Fin 4, iterCondExpect G s aSeq β₀ Nc r (F₀ i) V) =
          fun V ↦ ∏ i : Fin 4, MZ i V := by
        funext V; simp only [Fin.prod_univ_four, hMZ_eq]; ring
      rw [hfn]
    have hdf_z : Z ^ 4 * iterCoarseExpect G s aSeq β₀ Nc r
          (iterCondProdDefect4 G s aSeq β₀ Nc r F₀) =
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondProdDefect4 G s aSeq β₀ Nc r FZ) := by
      rw [hZ_pull _ (Z ^ 4), hd4]
    unfold iterCoarseCumulant4
    dsimp only [K₁, K₂, K₃]
    rw [← h4_z, ← hdf_z, ← he2_z 0 1, ← he2_z 2 3, ← he2_z 0 2, ← he2_z 1 3,
      ← he2_z 0 3, ← he2_z 1 2, ← hc2_z 0 1, ← hc2_z 2 3, ← hc2_z 0 2, ← hc2_z 1 3,
      ← hc2_z 0 3, ← hc2_z 1 2]
    dsimp only [F₀]
    ring
  have hE2_bdd : ∀ i j : Fin 4,
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V)| ≤ (M_loc + ε_tail) ^ 2 := by
    intro i j
    refine iterCoarseExpect_abs_le hs aSeq β₀ Nc r
      (Φ := fun V ↦ MZ i V * MZ j V) ((hMZ_cont i).mul (hMZ_cont j)) fun V ↦ ?_
    rw [abs_mul, sq]
    exact mul_le_mul (hMZ_bdd i V) (hMZ_bdd j V) (abs_nonneg _) (by positivity)
  have hΦ2_bdd : ∀ i j : Fin 4,
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ i V * Φ j V)| ≤ (M_loc + ε_tail) ^ 2 := by
    intro i j
    refine iterCoarseExpect_abs_le hs aSeq β₀ Nc r
      (Φ := fun V ↦ Φ i V * Φ j V) ((hΦ i).mul (hΦ j)) fun V ↦ ?_
    rw [abs_mul, sq]
    exact mul_le_mul ((hloc i V).trans (by linarith)) ((hloc j V).trans (by linarith))
      (abs_nonneg _) (by positivity)
  have hE2_diff : ∀ i j : Fin 4,
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V) -
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ i V * Φ j V)| ≤
        2 * M_loc * ε_tail + ε_tail ^ 2 := fun i j ↦
    iterCondExpect_local_shell_cov_diff_le G hs aSeq β₀ Nc r
      (hFZ_cont i) (hFZ_cont j) (hΦ i) (hΦ j) hM hε_t (hloc i) (hloc j) (htail i) (htail j)
  have hpair_prod_diff : ∀ i j k l : Fin 4,
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V) *
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ k V * MZ l V) -
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ i V * Φ j V) *
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ k V * Φ l V)| ≤
        2 * (M_loc + ε_tail) ^ 2 * (2 * M_loc * ε_tail + ε_tail ^ 2) := by
    intro i j k l
    set A₁ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V)
    set A₂ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ k V * MZ l V)
    set B₁ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ i V * Φ j V)
    set B₂ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ k V * Φ l V)
    have hid : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by ring
    rw [hid]
    have ht := abs_add_le ((A₁ - B₁) * A₂) (B₁ * (A₂ - B₂))
    rw [abs_mul, abs_mul] at ht
    have m1 := mul_le_mul (hE2_diff i j) (hE2_bdd k l) (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (hΦ2_bdd i j) (hE2_diff k l) (abs_nonneg _) (by positivity)
    linarith
  have hprod4_diff :
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, MZ i V) -
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V)| ≤
        4 * (M_loc + ε_tail) ^ 3 * ε_tail := by
    have hMprod : Continuous (fun V : Link4D Nc → G ↦ ∏ i : Fin 4, MZ i V) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hMZ_cont i
    have hΦprod : Continuous (fun V : Link4D Nc → G ↦ ∏ i : Fin 4, Φ i V) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hΦ i
    have hsub_eq : iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, MZ i V) -
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V) =
        iterCoarseExpect G s aSeq β₀ Nc r
          (fun V ↦ (∏ i : Fin 4, MZ i V) - (∏ i : Fin 4, Φ i V)) := by
      have hadd := iterCoarseExpect_add_cont hs aSeq β₀ Nc r
        (Φ₁ := fun V ↦ (∏ i : Fin 4, MZ i V) - (∏ i : Fin 4, Φ i V))
        (Φ₂ := fun V ↦ ∏ i : Fin 4, Φ i V)
        (hMprod.sub hΦprod) hΦprod
      have hcan : (fun V : Link4D Nc → G ↦
            ((∏ i : Fin 4, MZ i V) - (∏ i : Fin 4, Φ i V)) + (∏ i : Fin 4, Φ i V)) =
          fun V ↦ ∏ i : Fin 4, MZ i V := by funext V; ring
      rw [hcan] at hadd
      linarith
    rw [hsub_eq]
    exact iterCoarseExpect_abs_le hs aSeq β₀ Nc r
      (Φ := fun V ↦ (∏ i : Fin 4, MZ i V) - (∏ i : Fin 4, Φ i V))
      (hMprod.sub hΦprod)
      fun V ↦ abs_prod4_sub_le hM hε_t (fun i ↦ hloc i V) (fun i ↦ htail i V)
  have hcum_diff : |iterCoarseCumulant4 G s aSeq β₀ Nc r MZ -
      iterCoarseCumulant4 G s aSeq β₀ Nc r Φ| ≤
      4 * (M_loc + ε_tail) ^ 3 * ε_tail +
        6 * (M_loc + ε_tail) ^ 2 * (2 * M_loc * ε_tail + ε_tail ^ 2) := by
    unfold iterCoarseCumulant4
    set D₄ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, MZ i V) -
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V)
    set P₁ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 1 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 2 V * MZ 3 V) -
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 2 V * Φ 3 V)
    set P₂ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 2 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 1 V * MZ 3 V) -
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 2 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 3 V)
    set P₃ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 3 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 1 V * MZ 2 V) -
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 3 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 2 V)
    have hrew : (iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, MZ i V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 1 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 2 V * MZ 3 V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 2 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 1 V * MZ 3 V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 0 V * MZ 3 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ 1 V * MZ 2 V)) -
        (iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 2 V * Φ 3 V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 2 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 3 V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 3 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 2 V)) =
        D₄ - P₁ - P₂ - P₃ := by dsimp only [D₄, P₁, P₂, P₃]; ring
    rw [hrew]
    have t1 := abs_sub (D₄ - P₁ - P₂) P₃
    have t2 := abs_sub (D₄ - P₁) P₂
    have t3 := abs_sub D₄ P₁
    linarith [hprod4_diff, hpair_prod_diff 0 1 2 3,
      hpair_prod_diff 0 2 1 3, hpair_prod_diff 0 3 1 2]
  have hC4_bdd : |iterCoarseExpect G s aSeq β₀ Nc r (iterCondProdDefect4 G s aSeq β₀ Nc r FZ)| ≤
      ε_fib4 :=
    iterCoarseExpect_abs_le hs aSeq β₀ Nc r
      ((continuous_iterCondExpect G hs aSeq β₀ Nc r
          (continuous_finsetProd Finset.univ fun i _ ↦ hFZ_cont i)).sub
        (continuous_finsetProd Finset.univ fun i _ ↦ hMZ_cont i)) hfib4
  have hC2_bdd : ∀ {i j : Fin 4}, i ≠ j →
      |iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ i) (FZ j))| ≤
        ε_fib2 := fun {i j} hij ↦
    iterCoarseExpect_abs_le hs aSeq β₀ Nc r
      ((continuous_iterCondExpect G hs aSeq β₀ Nc r ((hFZ_cont i).mul (hFZ_cont j))).sub
        ((hMZ_cont i).mul (hMZ_cont j))) (hfib2 i j hij)
  have hcross_bdd : ∀ {i j k l : Fin 4}, i ≠ j → k ≠ l →
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V) *
          iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ k) (FZ l)) +
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ i) (FZ j)) *
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ k V * MZ l V) +
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ i) (FZ j)) *
          iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ k) (FZ l))| ≤
        2 * (M_loc + ε_tail) ^ 2 * ε_fib2 + ε_fib2 ^ 2 := by
    intro i j k l hij hkl
    set a := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ i V * MZ j V)
    set b := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ MZ k V * MZ l V)
    set c := iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ i) (FZ j))
    set d := iterCoarseExpect G s aSeq β₀ Nc r (iterCondCov2 G s aSeq β₀ Nc r (FZ k) (FZ l))
    have t1 := abs_add_le (a * d + c * b) (c * d)
    have t2 := abs_add_le (a * d) (c * b)
    simp only [abs_mul] at t1 t2
    have m1 := mul_le_mul (hE2_bdd i j) (hC2_bdd hkl) (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (hC2_bdd hij) (hE2_bdd k l) (abs_nonneg _) hε_f2
    have m3 := mul_le_mul (hC2_bdd hij) (hC2_bdd hkl) (abs_nonneg _) hε_f2
    linarith
  rw [hscale_id]
  set X_cum := iterCoarseCumulant4 G s aSeq β₀ Nc r MZ - iterCoarseCumulant4 G s aSeq β₀ Nc r Φ
  set X_d4 := iterCoarseExpect G s aSeq β₀ Nc r (iterCondProdDefect4 G s aSeq β₀ Nc r FZ)
  have hgoal_eq : (iterCoarseCumulant4 G s aSeq β₀ Nc r MZ + X_d4 - K₁ - K₂ - K₃) -
      iterCoarseCumulant4 G s aSeq β₀ Nc r Φ =
      X_cum + X_d4 - K₁ - K₂ - K₃ := by dsimp only [X_cum]; ring
  rw [hgoal_eq]
  have u1 := abs_sub (X_cum + X_d4 - K₁ - K₂) K₃
  have u2 := abs_sub (X_cum + X_d4 - K₁) K₂
  have u3 := abs_sub (X_cum + X_d4) K₁
  have u4 := abs_add_le X_cum X_d4
  have hc1 := hcross_bdd (show (0 : Fin 4) ≠ 1 by decide) (show (2 : Fin 4) ≠ 3 by decide)
  have hc2 := hcross_bdd (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide)
  have hc3 := hcross_bdd (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide)
  linarith

/-- **Exact Disconnected `(2, 2)` Gaussian Wick Cancellation in `iterCoarseCumulant4`
    (`iterCoarseCumulant4_eq_zero_of_wick`):**
    Whenever a coarse observable quadruple `Φ` obeys Gaussian Wick pairing under `iterCoarseExpect`,
    all three `(2, 2)` disconnected pairings cancel identically (`iterCoarseCumulant4 = 0`). -/
theorem iterCoarseCumulant4_eq_zero_of_wick
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Φ : Fin 4 → (Link4D Nc → G) → ℝ)
    (hwick : iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V) =
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 2 V * Φ 3 V) +
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 2 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 3 V) +
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 3 V) *
        iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 2 V)) :
    iterCoarseCumulant4 G s aSeq β₀ Nc r Φ = 0 := by
  unfold iterCoarseCumulant4
  rw [hwick]
  ring

/-!
## Section 4: Deep-UV Coarse-Grid Box Contraction Weld to `hUrsell4_lb`
-/

/-- **Coarse-UV `iterStapledBoltzmann4D` Box Transfer (`hUrsell4_lb_of_uv_pointwise_box`):**
    Welds `ymFreeUrsell4_uvPlanarSquare_rel_variation` (`≤ 1 / 4` corner-bump variation at
    `ρ = r₀ / 256`) with `ursellCumulant4_latS_centred_aff_lower_bound_of_site_window` (`48 =
    16 + 32` planar-square single-loop trace cycles, `3 ≤ lieDimOf G L`): whenever at deep-UV
    octave `s₀ : ℕ` the rescaled four-site cumulant approximates the pointwise continuum box kernel
    `ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4` within `1 / 4` across `supp(T₀)` with
    `0 < g_floor ≤ |g_eff m|`, it lies within `1 / 2` of the fixed corner value
    `ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (r_uv / 20)) * (g_eff m) ^ 4` (`1/4 + 1/4 = 1/2`)
    and yields `0 < δ4` with `∀ᶠ m in atTop, δ4 ≤ ‖ursellCumulant4 ... T₀‖` for any continuous
    plaquette character `s : G_car → ℝ` (covering both `L.carrier` and `FaithfulGaugeCarrier`). -/
theorem hUrsell4_lb_of_uv_pointwise_box
    {G_car G : Type*} [Group G_car] [TopologicalSpace G_car] [IsTopologicalGroup G_car]
    [CompactSpace G_car] [T2Space G_car] [SecondCountableTopology G_car]
    [MeasurableSpace G_car] [BorelSpace G_car]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G_car → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (s₀ : ℕ)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (hbox : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G_car s (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField s)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    let r₀ := uvOctaveScale ℓ_conf s₀ / 20
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop,
      ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G_car s (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField s)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (Z_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s))) T₀‖ := by
  intro T₀ r₀ δ4
  have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
  have hρ : 0 < uvOctaveScale ℓ_conf s₀ / 5120 := by unfold uvOctaveScale; positivity
  have hρ_le : uvOctaveScale ℓ_conf s₀ / 5120 ≤ r₀ / 8 := by dsimp only [r₀]; linarith
  have hprops := planarSquareBumpQuadruple4D_props hr₀ hρ hρ_le
  have hI_pos : 0 < quadIntegralProd T₀ := hprops.2.2.2.2.2.2
  have hU4_pos : 0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) :=
    ymFreeUrsell4_squareConfig4D_pos L hr₀
  let c_box : ℝ := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * g_floor ^ 4
  have hc_pos : 0 < c_box := by dsimp only [c_box]; positivity
  have hwin_ev : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G_car s (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField s)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
    filter_upwards [hbox] with m ⟨hgm, hxm⟩
    refine ⟨hgm, fun x hx ↦ ?_⟩
    have hvar := ymFreeUrsell4_uvPlanarSquare_rel_variation L hℓ s₀ hx
    have hg4_nn : 0 ≤ (g_eff m) ^ 4 := by positivity
    have hvar_g : |ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4 -
        ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
        (1 / 4 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hg4_nn, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hvar hg4_nn
    have hpt := hxm x hx
    set A := (Z_lat m) ^ 4 *
      connSiteCumulant4 G_car s (β_lat m) (cube4 (N_lat m))
        (plaqCubeCellField s) (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i))
    set B := ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4
    set C := ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4
    have htri : |A - C| ≤ |A - B| + |B - C| := by
      calc |A - C| = |(A - B) + (B - C)| := congrArg abs (by ring)
        _ ≤ |A - B| + |B - C| := abs_add_le _ _
    linarith
  refine ⟨mul_pos hc_pos hI_pos, hwin_ev.mono fun m hm ↦ hm.2, ?_⟩
  filter_upwards [hwin_ev] with m ⟨hgm, hwin_m⟩
  have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
    have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg_floor.le hgm 4
    have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
      calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
        _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (g_eff m) ^ 4 := by ring
    rwa [h2] at h1
  have hsite : ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
      c_box ≤ (Z_lat m) ^ 4 *
        connSiteCumulant4 G_car s (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField s)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) := by
    intro x hx
    have habs := (abs_le.mp (hwin_m x hx)).1
    have hhalf_ge : c_box ≤
        (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
      dsimp only [c_box]; nlinarith
    linarith
  exact (ursellCumulant4_latS_centred_aff_lower_bound_of_site_window hs
    (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m) (plaqCubeCellField s)
    (fun y ↦ continuous_plaqCubeCellField hs y)
    (fun y v U ↦ plaqCubeCellField_shift s y v U)
    T₀ hprops.2.2.1 hprops.2.2.2.1 hI_pos hc_pos hsite).2.2

/-- **Planar-Square UV Box Cumulant Asymptotic (`planar_square_uv_box_cumulant_asymptotic`):**
    Combines Callan–Symanzik two-loop vertex Jacobian convergence (`|ζ_m ^ 4 - 1| ≤ 1 / 16`),
    narrow-corner `uvPlanarSquareQuadruple4D` `≤ 1 / 4` variation, and the `48 = 16 + 32`
    planar-square Wick box budget (`3 ≤ lieDimOf G L`) along `twoLoopBetaSchedule`: whenever the
    coarse-UV `s₁` box cumulant approximates `ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4`
    within `1 / 16` of the corner amplitude after `r = m - s₁` steps (`1/16 + 5/64 + 1/16 < 1/4`),
    the rescaled four-site cumulant stays within `1 / 2` of the planar-square box amplitude across
    `supp(T₀)` and `ursellCumulant4` satisfies `δ4 ≤ ‖ursellCumulant4 ... T₀‖` eventually in `m`. -/
theorem planar_square_uv_box_cumulant_asymptotic
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (oneLoopBetaSlope4D G L) ^ 2 * (s₁ : ℝ))
    (ε_jac : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (U_coarse : ℕ → SpacetimeN 4 → ℝ)
    (htrans : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let r₀ := uvOctaveScale ℓ_conf s₀ / 20
        let ζ := ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ζ ^ 4 * U_coarse m x| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
        |U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    let r₀ := uvOctaveScale ℓ_conf s₀ / 20
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop,
      ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (twoLoopBetaSchedule G L β_cross δβ)
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ := by
  have hbox : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4) := by
    filter_upwards [htrans] with m ⟨hgm, hxm⟩
    refine ⟨hgm, fun x hx ↦ ?_⟩
    set r₀ := uvOctaveScale ℓ_conf s₀ / 20
    set B₀ := ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4
    set ζ := ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)
    have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
    have hU₀_nn : 0 ≤ ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) :=
      (ymFreeUrsell4_squareConfig4D_pos L hr₀).le
    have hB₀_nn : 0 ≤ B₀ := mul_nonneg hU₀_nn (by positivity)
    obtain ⟨h1, h2⟩ := hxm x hx
    have hvar := ymFreeUrsell4_uvPlanarSquare_rel_variation L hℓ s₀ hx
    have hBx_le : |ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤ (5 / 4 : ℝ) * B₀ := by
      have hg4_nn : 0 ≤ (g_eff m) ^ 4 := by positivity
      have hv : |ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4 - B₀| ≤ (1 / 4 : ℝ) * B₀ := by
        dsimp only [B₀]
        rw [← sub_mul, abs_mul, abs_of_nonneg hg4_nn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hvar hg4_nn
      have ht := abs_add_le (ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4 - B₀) B₀
      rw [sub_add_cancel, abs_of_nonneg hB₀_nn] at ht
      linarith
    have hU_le : |U_coarse m x| ≤ (21 / 16 : ℝ) * B₀ := by
      have ht := abs_add_le (U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
        (ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
      rw [sub_add_cancel] at ht
      linarith
    have hζ := (uv_jacobian_prod_enclosure L hβc hδ_lo hC_Z hs₁_pos hs₁_large (m - s₁)
      (ε_jac m) (hε_jac m)).2.2
    have hζ_diff : |ζ ^ 4 * U_coarse m x - U_coarse m x| ≤ (21 / 256 : ℝ) * B₀ := by
      have hrew : ζ ^ 4 * U_coarse m x - U_coarse m x = (ζ ^ 4 - 1) * U_coarse m x := by ring
      rw [hrew, abs_mul]
      calc |ζ ^ 4 - 1| * |U_coarse m x|
          ≤ (1 / 16 : ℝ) * ((21 / 16 : ℝ) * B₀) :=
            mul_le_mul hζ hU_le (abs_nonneg _) (by norm_num)
        _ = (21 / 256 : ℝ) * B₀ := by ring
    set A := (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
      connSiteCumulant4 G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₀ K m)) (plaqCubeCellField L.carrier.wilsonPlaq)
        (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
          (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i))
    have htri : |A - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
        |A - ζ ^ 4 * U_coarse m x| + |ζ ^ 4 * U_coarse m x - U_coarse m x| +
          |U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| := by
      have t1 := abs_add_le (A - ζ ^ 4 * U_coarse m x)
        (ζ ^ 4 * U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
      have t2 := abs_add_le (ζ ^ 4 * U_coarse m x - U_coarse m x)
        (U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
      simp only [sub_add_sub_cancel] at t1 t2
      linarith
    linarith
  exact hUrsell4_lb_of_uv_pointwise_box L L.carrier.continuous_wilsonPlaq
    (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
    (twoLoopBetaSchedule G L β_cross δβ)
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    hℓ s₀ hg_floor g_eff hbox

/-- **Base `pi1Order`-Free Planar-Square `hUrsell4_lb` (`rescaled_hUrsell4_lb_of_simple`):**
    Produces the explicit deep-UV separated test quadruple `T₀ = uvPlanarSquareQuadruple4D` and
    strictly positive lower bound `0 < δ4` for `rescaledCubeFam L.carrier` across every compact
    connected simple Lie group `(G, L)` (`pi1Order ≥ 1`). -/
theorem rescaled_hUrsell4_lb_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (huv_box : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ := by
  have h := hUrsell4_lb_of_uv_pointwise_box L L.carrier.continuous_wilsonPlaq
    (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
    (twoLoopBetaSchedule G L β_cross δβ)
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    hℓ s₀ hg_floor g_eff huv_box
  exact ⟨uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀, _, h.1, h.2.2⟩

/-- **Simply-Connected `pi1Order = 1` Wrapper (`rescaled_hUrsell4_lb_of_simplyConnected`):**
    1-line `pi1Order = 1` companion to `rescaled_hUrsell4_lb_of_simple` for periodic `T^4`
    simply connected synthesis (`GSC4b` / `Forged2` guard). -/
theorem rescaled_hUrsell4_lb_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (huv_box : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    L.quotientDatum.pi1Order = 1 ∧
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ :=
  ⟨hsc, rescaled_hUrsell4_lb_of_simple L hℓ β_cross δβ K s₀ hg_floor g_eff huv_box⟩

/-- **Faithful-Carrier Base `hUrsell4_lb` (`faithful_rescaled_hUrsell4_lb_of_simple`):**
    Companion for `F_sc : FaithfulGaugeCarrier G_sc d_sc` at Killing-matched coupling
    `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ` and
    `canonicalCubeScale F_sc.c_R` (matching `CentralQuotientLocalEquiv4D`). -/
theorem faithful_rescaled_hUrsell4_lb_of_simple
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (huv_box_sc : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            (fun m' ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m')
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ := by
  have hs_sc : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have h := hUrsell4_lb_of_uv_pointwise_box L hs_sc
    (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
    (fun m' ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m')
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀))
    hℓ s₀ hg_floor g_eff huv_box_sc
  exact ⟨uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀, _, h.1, h.2.2⟩

/-- **Faithful Simply-Connected Wrapper (`faithful_rescaled_hUrsell4_lb_of_simplyConnected`):**
    1-line `pi1Order = 1` companion to `faithful_rescaled_hUrsell4_lb_of_simple`. -/
theorem faithful_rescaled_hUrsell4_lb_of_simplyConnected
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (huv_box_sc : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    L.quotientDatum.pi1Order = 1 ∧
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            (fun m' ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m')
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ :=
  ⟨hsc, faithful_rescaled_hUrsell4_lb_of_simple F_sc L hℓ β_cross δβ K s₀ hg_floor g_eff huv_box_sc⟩

/-!
## Section 5: Six-Foil Non-Gaussianity & Short-Distance Controls (`F6`, Tetrahedral, `SU(2)`)
-/

/-- **Foil `F6` Wick / Generalized-Free-Field Exclusion (`wick_gff_foil_ursellCumulant4_eq_zero`):**
    1. Every Wick-factorizing off-diagonal Schwinger family `S` has `ursellCumulant4 S T = 0`
       identically across all `T : SeparatedTestQuadruple4D` and cannot inhabit
       `GroundedYangMills4D G L`;
    2. Whenever site correlators obey Gaussian Wick pairing at rung `m`, `ursellCumulant4`
       vanishes identically on both `rescaledCubeFam` and `faithfulRescaledCubeFam`. -/
theorem wick_gff_foil_ursellCumulant4_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_car : FaithfulGaugeCarrier G d_F)
    (S_gff : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS1 : ∀ F : OffDiagSchwartzSubmodule 1, S_gff 1 F = 0)
    (hWick : ∀ T : SeparatedTestQuadruple4D,
      S_gff 4 (T.subProd (Function.Embedding.refl (Fin 4))) =
        S_gff 2 (T.subProd (quadEmb2 0 1 (by decide))) *
          S_gff 2 (T.subProd (quadEmb2 2 3 (by decide))) +
        S_gff 2 (T.subProd (quadEmb2 0 2 (by decide))) *
          S_gff 2 (T.subProd (quadEmb2 1 3 (by decide))) +
        S_gff 2 (T.subProd (quadEmb2 0 3 (by decide))) *
          S_gff 2 (T.subProd (quadEmb2 1 2 (by decide))))
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    (∀ T : SeparatedTestQuadruple4D, ursellCumulant4 S_gff T = 0) ∧
    (¬ ∃ W : GroundedYangMills4D G L, W.schwinger = S_gff) ∧
    (∀ T : SeparatedTestQuadruple4D,
      (∀ σ : Fin 4 → Site4D (cube4 (N_lat m)),
        connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField L.carrier.wilsonPlaq) σ = 0) →
      ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T = 0) ∧
    (∀ T : SeparatedTestQuadruple4D,
      (∀ σ : Fin 4 → Site4D (cube4 (N_lat m)),
        connSiteCumulant4 G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField F_car.wilsonPlaq) σ = 0) →
      ursellCumulant4 (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m) T = 0) := by
  have hgff_zero : ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 S_gff T = 0 := fun T ↦ by
    rw [ursellCumulant4_eq_of_one_eq_zero S_gff hS1 T, hWick T]
    ring
  refine ⟨hgff_zero, ?_, ?_, ?_⟩
  · rintro ⟨W, hW⟩
    obtain ⟨T₀, hne⟩ := W.hUrsell4_ne_zero
    rw [hW] at hne
    exact hne (hgff_zero T₀)
  · intro T h0
    rw [ursellCumulant4_rescaledCubeFam_eq_integral_connSiteCumulant4
      L.carrier N_lat a_lat β_lat Z_lat m T]
    simp only [h0, Complex.ofReal_zero, mul_zero, integral_zero]
  · intro T h0
    rw [(ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral
      F_car N_lat a_lat β_lat Z_lat m T).2.2.2.2.2.2]
    simp only [h0, Complex.ofReal_zero, mul_zero, integral_zero]

/-- **Tetrahedral Parity-Odd Vanishing vs Planar-Square Positivity
    (`tetraConfig4D_vanishing_vs_squareConfig4D_pos`):**
    For every compact connected simple Lie group `(G, L)` and scale `r > 0`:
    1. On the regular 3D tetrahedron `tetraConfig4D r`, all three reflection 4-cycles collapse to
       `SO(4)` 3-cycles with vanishing exterior-square trace, forcing
       `ymFreeUrsell4 (lieDimOf G L) (tetraConfig4D r) = 0`;
    2. On the planar square `squareConfig4D r`, all `48 = 16 + 32` single-loop gluon contractions
       add constructively (`0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r)`). -/
theorem tetraConfig4D_vanishing_vs_squareConfig4D_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {r : ℝ} (hr : 0 < r) :
    ymFreeUrsell4 (lieDimOf G L) (tetraConfig4D r) = 0 ∧
    0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r) ∧
    ymFreeUrsell4 (lieDimOf G L) (tetraConfig4D r) <
      ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r) := by
  have htet := (ym_tetra_holonomies_and_ratio_eq_zero (lieDimOf G L) hr).2.1
  have hsq_pos : 0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r) :=
    ymFreeUrsell4_squareConfig4D_pos L hr
  exact ⟨htet, hsq_pos, by rwa [htet]⟩

/-- The Lie dimension of `SU(2)` is three. This is the library's `su2_lieDim`
(`Aperanton.Su2SharpEquipartition4D`), whose `lieDim` is the rank that `lieDimOf` unfolds to; the
proof that stood in this place was a second derivation of the same fact. -/
private lemma su2_lieDimOf_eq_three :
    lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup = 3 :=
  Aperanton.Su2SharpEquipartition4D.su2_lieDim

/-- **Non-Abelian `3 ≤ lieDimOf G L` Floor & Sharp `9 / π^4 ≤ c_AF_ym G L` Bound
    (`nonAbelian_lieDim_ge_three_and_c_AF_ym_sharp`):**
    Across every compact connected simple Lie group `(G, L)`:
    1. `3 ≤ lieDimOf G L` and `9 / Real.pi ^ 4 ≤ c_AF_ym G L` (`0 < c_AF_ym G L`);
    2. On `SU2Group` (`dim 𝔤 = 3`), equality `c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup
       = 9 / Real.pi ^ 4` holds, refuting `10 / Real.pi ^ 4 ≤ c_AF_ym` (`Forged4` sharpness). -/
theorem nonAbelian_lieDim_ge_three_and_c_AF_ym_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    3 ≤ lieDimOf G L ∧
    9 / Real.pi ^ 4 ≤ c_AF_ym G L ∧
    0 < c_AF_ym G L ∧
    c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup = 9 / Real.pi ^ 4 ∧
    ¬ (10 / Real.pi ^ 4 ≤ c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup) := by
  have hd3 : 3 ≤ lieDimOf G L := three_le_finrank_lieTangent L
  have haf := twoPointAFModel_cont_pos_and_af_limit G L
  have hsu2_eq : c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup = 9 / Real.pi ^ 4 := by
    unfold c_AF_ym
    rw [su2_lieDimOf_eq_three]
    norm_num
  have hnot_10 : ¬ (10 / Real.pi ^ 4 ≤ c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup) := by
    rw [hsu2_eq, not_le]
    exact div_lt_div_of_pos_right (by norm_num) (pow_pos Real.pi_pos 4)
  exact ⟨hd3, haf.2.1, haf.2.2.1, hsu2_eq, hnot_10⟩

/-- **Abelian `b₀ = 0` Cumulant Collapse Foil (`abelian_b0_zero_cumulant_collapse_foil`):**
    In an abelian gauge model where neutral photons lack self-interaction (`b₀ = 0`,
    `subalgebraOneLoopShift2 = 0`), running the bare stiffness `β_lat m → +∞` leaves the
    effective coupling unrenormalized (`O(1 / β_lat m)`), so any four-point cumulant bounded by
    `C / (β_lat m) ^ 4` collapses to `0` as `m → ∞` and has no uniform positive floor `δ4 > 0`. -/
theorem abelian_b0_zero_cumulant_collapse_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {C : ℝ} {β_lat U_ab : ℕ → ℝ}
    (hβ_top : Tendsto β_lat atTop atTop)
    (hub : ∀ᶠ m : ℕ in atTop, |U_ab m| ≤ C / (β_lat m) ^ 4) :
    (∀ {d k : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      (∀ X ∈ V, ∀ Y ∈ V, X * Y = Y * X) →
      ∀ (e : Fin k → V) {X : Matrix (Fin d) (Fin d) ℂ}, X ∈ V →
        subalgebraOneLoopShift2 V e X = 0) ∧
    0 < oneLoopBetaShift2 G L ∧
    Tendsto U_ab atTop (𝓝 0) ∧
    ¬ ∃ δ4 : ℝ, 0 < δ4 ∧ ∀ᶠ m : ℕ in atTop, δ4 ≤ |U_ab m| := by
  have hfoil := abelian_vs_simple_oneLoopShift_foil G L
  have hpow4 : Tendsto (fun m : ℕ ↦ (β_lat m) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hβ_top
  have hmaj0 : Tendsto (fun m : ℕ ↦ |C| * ((β_lat m) ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := |C|).mul (tendsto_inv_atTop_zero.comp hpow4)
  have habs0 : Tendsto (fun m : ℕ ↦ |U_ab m|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m ↦ abs_nonneg (U_ab m)) ?_ hmaj0
    filter_upwards [hub, hβ_top.eventually_gt_atTop 0] with m hm hβm
    have h4_pos : 0 < (β_lat m) ^ 4 := pow_pos hβm 4
    calc |U_ab m| ≤ C / (β_lat m) ^ 4 := hm
      _ ≤ |C| / (β_lat m) ^ 4 := div_le_div_of_nonneg_right (le_abs_self C) h4_pos.le
      _ = |C| * ((β_lat m) ^ 4)⁻¹ := div_eq_mul_inv _ _
  have hU0 : Tendsto U_ab atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa [Real.norm_eq_abs] using habs0)
  refine ⟨hfoil.1, (oneLoopBetaShift2_pos G L).1, hU0, ?_⟩
  rintro ⟨δ4, hδ4, hev⟩
  have hlt : ∀ᶠ m : ℕ in atTop, |U_ab m| < δ4 := habs0.eventually (Iio_mem_nhds hδ4)
  obtain ⟨m, hge, hlt_m⟩ := (hev.and hlt).exists
  linarith

end

end Aperanton.UVPlanarSquareCumulantDischarge4D
