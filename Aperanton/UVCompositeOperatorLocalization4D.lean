/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RescaledOffDiagShellBound4D
import Aperanton.ShortDistanceVarianceFloor4D
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.IntraBlockFibreWeld4D
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.SuzukiEMTAndNonTrivial4D
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.UVOctaveScales4D

/-!
# Exact 4D Thick-Annulus Wilson Markov Factorization, Linear-`k!` Hanson–Wright Gaussian Moments,
# and Composite-Operator Dimension-4 Selection (`Aperanton.UVCompositeOperatorLocalization4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, §1.4, §1.5,
§2, §3.2, and §6 (Wall 2).

## Overview

1. **Exact 4D Disjoint-Ball & Thick-Annulus Wilson Markov Factorization and Weighted AM-GM
   Single-Origin Moment Reduction (`UCOL1`):**
   Establishes the triangle inequality and `SiteNear4D` inclusion for the periodic `ℓ^∞` metric
   `torusInfDist`, proves homogeneous and weighted power AM-GM (`abs_prod_le_avg_pow`,
   `abs_prod_le_weighted_avg_pow`) via `Real.log_le_sub_one_of_pos`, defines interior-ball
   conditional expectations `ballCondExpect` and the thick-annulus centered observable
   `annulusCondCentred`, proves collar locality (`ballCondExpect_congr_collar`) and the exact
   `k`-ball and thick-annulus Markov product identities (`ymExpect4D_disjoint_balls_prod_eq`,
   `ymExpect4D_centred_prod_eq_annulusCondCentred_prod`), and reduces any separated `k`-point
   centered expectation on `cube4 M` (independently of the torus side `M`) to single-origin `k`-th
   moments (`abs_ymExpect4D_centred_prod_le_weighted_annulus_origin`,
   `abs_ymExpect4D_centred_prod_le_annulus_moment`).

2. **Hubbard–Stratonovich Quadratic MGF, Linear-`k!` Hanson–Wright Multi-Channel Moments,
   Multipole `R^{-4k}` Weld, and UV-Horizon Clamping (`UCOL2`):**
   Re-exports `multidimGaussZ`, `integral_comp_orthogonal_mulVec`, and
   `gaussian_multidim_integral_eq_det` from `Aperanton.DressedBlockedTheory4D` and
   `gaussian_multidim_mgf_eq` from `Aperanton.IntraBlockHessianDecay4D` without duplicating them;
   proves the metric Cauchy–Schwarz dual inequality (`dotProduct_sq_le_quadFormMat_inv_mul`), the
   1D Hubbard–Stratonovich identity (`hubbard_stratonovich_one_dim`), the quadratic MGF ceiling
   (`gaussian_multidim_linear_sq_mgf_le_two`), linear-`k!` even and multi-channel centered
   quadratic-sum Gaussian moment bounds
       (`gaussian_multidim_quadSum_centred_moment_linear_factorial`,
   `≤ (48 * S)^k * k!`), the multipole `R^{-4k}` weld
   (`gaussian_quadSum_multipole_moment_linear_factorial`), and UV-horizon clamping from `(0, δ_uv]`
   to all `0 < δ` (`shell_bound_all_delta_of_uv_horizon`, `hoffB_all_delta_of_uv_horizon`).

3. **Localized Composite-Operator Dimension-4 Selection Pushforward and Single-Origin Thick-Annulus
   `hoffB` Reductions (`UCOL3`):**
   Proves `localized_composite_op_dim4_pushforward` (unifying fine and `stapledBlockKer`-coarse
   zero-mean preservation of `rescaledCubeField`, `[𝔤, 𝔤] = 𝔤` annihilation of `Ad`-invariant
   linear functionals on `lieTangent`, `centralInversion4D` parity-odd `ymExpect4D` vanishing,
   `condFluctExpect` shift covariance, `InCovariantWalshFiber` `λ_min = 2` floor, and
   `canonicalCubeScale` multipole cancellation) and `uvAnnulusRadius_bounds`, and derives
   single-channel (`L.carrier` and `F : FaithfulGaugeCarrier G d`) and multi-channel linear-`k!`
   and `(k!)^2` off-diagonal shell bounds from the 1-point origin thick-annulus moment bound
   `hann_uv`.

4. **Staked Foils and Finite-Torus Diagonal Non-Disconnecting Path (`UCOL4`):**
   Proves `foil1_u1_dim2_curvature_vs_simple_dim4_selection` (abelian `U(1)` dimension-2
   `Ad`-invariant linear functional vs simple `[𝔤, 𝔤] = 𝔤` annihilation),
   `uncentered_and_coincident_hoffB_foils` (uncentered `k = 1` divergence and `δ → 0⁺` free
   two-point divergence), and `cube4_diag_not_disconnecting_mod4` (an explicit 7-vertex
   nearest-neighbor path in `(ZMod 4)² \ {x₀ = x₁}` connecting `(1, 0)` to `(0, 1)`).

## Classical Attribution (`W = 0`)

Gibbs/DLR spatial Markov conditioning (Dobrushin 1968, Lanford–Ruelle 1969), Hubbard–Stratonovich
Gaussian linearization (Stratonovich 1957, Hubbard 1959), Hanson–Wright quadratic-form tail and
moment bounds (Hanson–Wright 1971), Bałaban ultraviolet localization (1984–1989), and Osterwalder–
Schrader `(E0')` linear-factorial shell growth (1975) carry `W = 0`. All Lean 4 proofs have zero
`sorry` and zero custom axioms.

## What this file does not prove

* Rows `UCOL2a`–`UCOL2g` are statements about symmetric coercive matrices and Lebesgue Gaussian
  integrals on `I → ℝ`; no theorem in this file proves that the conditional lattice measure on a
  ball is dominated by such a Gaussian without remainder.
* `shell_bound_all_delta_of_uv_horizon` and `hoffB_all_delta_of_uv_horizon` (`UCOL2i`, `UCOL2j`)
  take the UV-horizon shell bound `huv` on `0 < δ ≤ δ_uv` as a hypothesis and extend it to all
  `0 < δ`; `siteCorr_hoffB_sq_of_linear_factorial` (`UCOL2k`) takes the linear-`k!` bound `hlin`.
* Every `rescaled_hoffB_*` and `faithful_rescaled_hoffB_*` theorem (`UCOL3c`–`UCOL3j`) takes as
  hypothesis the single-origin thick-annulus moment bound `hann_uv` on balls of lattice radius
  `1 ≤ R` with `R * a_m ≤ δ_uv / 16` (and
      `latticeMixedSiteCorr_annulus_linear_factorial_shell_bound`
  takes `hann`). While this eliminates the `k`-point configuration `σ` and the torus volume
  `N_lat(m)⁴`, the non-abelian curved-background multiscale polymer bound `hann_uv` as `R → ∞` is
  not proved here. Accordingly, the unconditional `hoffB` discharge staked in §2 is NOT DELIVERED.
* `pi1Order = 1` in the `..._of_simplyConnected` forms (`UCOL3e`, `UCOL3f`) is a label of the datum
  (`QuotientDatumLabelGuard4D`) passed through as a conjunct; the topological fact is
  `[SimplyConnectedSpace G]` (`UCOL3i`, `UCOL3j`), and simple connectedness is not used to prove
  `hoffB` in these statements.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCompositeOperatorLocalization4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.GaugeInvCompositeOpRG4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.SmallFieldBrascampLiebFibre4D Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.LatticeGroup4D
open SignedPerm4

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)
export Aperanton.DressedBlockedTheory4D
  (multidimGaussZ integral_comp_orthogonal_mulVec gaussian_multidim_integral_eq_det)
export Aperanton.IntraBlockHessianDecay4D (gaussian_multidim_mgf_eq)

noncomputable section

/-!
## Section 1 (`UCOL1`): Periodic `ℓ^∞` Metric Geometry, Exact Disjoint-Ball & Thick-Annulus
Markov Factorization, and Weighted AM-GM Single-Origin Moment Reduction
-/

section TorusInfDistMetricAndAMGM

private lemma zmod_val_natCast_le {M : ℕ} [NeZero M] (n : ℕ) :
    ((n : ZMod M).val) ≤ n := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [ZMod.val_natCast]
    exact Nat.mod_le n (m + 1)

private lemma zmod_val_add_le {M : ℕ} [NeZero M] (a b : ZMod M) :
    (a + b).val ≤ a.val + b.val := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [ZMod.val_add]
    exact Nat.mod_le (a.val + b.val) (m + 1)

private lemma zmod_min_add_and_sub_le {M : ℕ} [NeZero M] (x y : ZMod M) :
    min (x + y).val (-(x + y)).val ≤ x.val + y.val ∧
    min (x - y).val (-(x - y)).val ≤ x.val + y.val := by
  refine ⟨(min_le_left _ _).trans (zmod_val_add_le x y), ?_⟩
  rcases le_total y.val x.val with hyx | hxy
  · have hsub : x - y = ((x.val - y.val : ℕ) : ZMod M) := by
      rw [Nat.cast_sub hyx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv : (x - y).val ≤ x.val - y.val := by
      rw [hsub]
      exact zmod_val_natCast_le (x.val - y.val)
    exact (min_le_left _ _).trans (hv.trans (by omega))
  · have hsub : -(x - y) = ((y.val - x.val : ℕ) : ZMod M) := by
      have hn : -(x - y) = y - x := neg_sub x y
      rw [hn, Nat.cast_sub hxy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv : (-(x - y)).val ≤ y.val - x.val := by
      rw [hsub]
      exact zmod_val_natCast_le (y.val - x.val)
    exact (min_le_right _ _).trans (hv.trans (by omega))

theorem torusCoordDist_self (M : ℕ) [NeZero M] (u : ZMod M) :
    torusCoordDist M u u = 0 := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => simp [torusCoordDist]

theorem torusCoordDist_symm (M : ℕ) (u v : ZMod M) :
    torusCoordDist M u v = torusCoordDist M v u :=
  min_comm _ _

theorem torusCoordDist_add_right (M : ℕ) (u v w : ZMod M) :
    torusCoordDist M (u + w) (v + w) = torusCoordDist M u v := by
  unfold torusCoordDist
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

theorem torusCoordDist_triangle {M : ℕ} [NeZero M] (u v w : ZMod M) :
    torusCoordDist M u w ≤ torusCoordDist M u v + torusCoordDist M v w := by
  unfold torusCoordDist
  set a : ZMod M := u - v
  set b : ZMod M := v - w
  have huw : u - w = a + b := by dsimp only [a, b]; ring
  have hwu : w - u = -(a + b) := by dsimp only [a, b]; ring
  have hvu : v - u = -a := by dsimp only [a]; ring
  have hwv : w - v = -b := by dsimp only [b]; ring
  rw [huw, hwu, hvu, hwv]
  rcases le_total a.val (-a).val with ha | ha <;> rcases le_total b.val (-b).val with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
    exact (zmod_min_add_and_sub_le a b).1
  · rw [min_eq_left ha, min_eq_right hb]
    have heq1 : a + b = a - (-b) := by ring
    rw [heq1]
    exact (zmod_min_add_and_sub_le a (-b)).2
  · rw [min_eq_right ha, min_eq_left hb]
    have hswap : min (a + b).val (-(a + b)).val =
        min ((-a) - b).val (-((-a) - b)).val := by
      rw [min_comm]
      congr 1
      · exact congrArg ZMod.val (by ring : -(a + b) = (-a) - b)
      · exact congrArg ZMod.val (by ring : a + b = -((-a) - b))
    rw [hswap]
    exact (zmod_min_add_and_sub_le (-a) b).2
  · rw [min_eq_right ha, min_eq_right hb]
    have hswap : min (a + b).val (-(a + b)).val =
        min ((-a) + (-b)).val (-((-a) + (-b))).val := by
      rw [min_comm]
      congr 1
      · exact congrArg ZMod.val (by ring : -(a + b) = (-a) + (-b))
      · exact congrArg ZMod.val (by ring : a + b = -((-a) + (-b)))
    rw [hswap]
    exact (zmod_min_add_and_sub_le (-a) (-b)).1

theorem torusInfDist_self (M : ℕ) [NeZero M] (x : Site4D (cube4 M)) :
    torusInfDist M x x = 0 := by
  unfold torusInfDist
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun μ _ ↦ (torusCoordDist_self M (x μ)).le

theorem torusInfDist_symm (M : ℕ) (x y : Site4D (cube4 M)) :
    torusInfDist M x y = torusInfDist M y x := by
  unfold torusInfDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_symm M (x μ) (y μ)

theorem torusInfDist_add_right (M : ℕ) (x y v : Site4D (cube4 M)) :
    torusInfDist M (x + v) (y + v) = torusInfDist M x y := by
  unfold torusInfDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_add_right M (x μ) (y μ) (v μ)

theorem torusInfDist_triangle {M : ℕ} [NeZero M] (x y z : Site4D (cube4 M)) :
    torusInfDist M x z ≤ torusInfDist M x y + torusInfDist M y z := by
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ (torusCoordDist_triangle (x μ) (y μ) (z μ)).trans ?_
  exact add_le_add
    (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν)) (Finset.mem_univ μ))
    (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν)) (Finset.mem_univ μ))

theorem torusInfDist_shiftSite4D_le_one {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (μ : Fin 4) :
    torusInfDist M x (shiftSite4D x μ) ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun ρ _ ↦ ?_
  by_cases hρ : ρ = μ
  · subst hρ
    let xρ : ZMod M := x ρ
    let sρ : ZMod M := shiftSite4D x ρ ρ
    have hupd : sρ = xρ + 1 := by
      dsimp only [sρ, xρ]; unfold shiftSite4D; rw [Function.update_self]; rfl
    change torusCoordDist M xρ sρ ≤ 1
    rw [hupd]
    unfold torusCoordDist
    have hsub : xρ + 1 - xρ = ((1 : ℕ) : ZMod M) := by push_cast; ring
    rw [hsub]
    exact (min_le_right _ _).trans (zmod_val_natCast_le (M := M) 1)
  · have hupd : shiftSite4D x μ ρ = x ρ := by
      unfold shiftSite4D; exact Function.update_of_ne hρ _ _
    rw [hupd, torusCoordDist_self M (x ρ)]
    exact Nat.zero_le 1

theorem siteNear4D_imp_torusInfDist_le {M r : ℕ} [NeZero M]
    {x y : Site4D (cube4 M)} (h : SiteNear4D (cube4 M) r x y) :
    torusInfDist M x y ≤ r := by
  rcases h with ⟨d, hd_le, hd_eq⟩
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  let xμ : ZMod M := x μ
  let yμ : ZMod M := y μ
  have hy : yμ = xμ + ((d μ : ℤ) : ZMod M) := hd_eq μ
  change torusCoordDist M xμ yμ ≤ r
  rw [hy]
  set k : ℕ := (d μ).natAbs
  have hk_le : k ≤ r := by
    have h1 : (k : ℤ) = |d μ| := Int.natCast_natAbs (d μ)
    have h2 := hd_le μ
    omega
  rcases Int.natAbs_eq (d μ) with hpos | hneg
  · have hsub : xμ + ((d μ : ℤ) : ZMod M) - xμ = (k : ZMod M) := by
      rw [hpos, Int.cast_natCast]; ring
    unfold torusCoordDist
    rw [hsub]
    exact (min_le_right _ _).trans ((zmod_val_natCast_le (M := M) k).trans hk_le)
  · have hsub : xμ - (xμ + ((d μ : ℤ) : ZMod M)) = (k : ZMod M) := by
      rw [hneg, Int.cast_neg, Int.cast_natCast]; ring
    unfold torusCoordDist
    rw [hsub]
    exact (min_le_left _ _).trans ((zmod_val_natCast_le (M := M) k).trans hk_le)

/-- **Elementary Power AM-GM (`abs_prod_le_avg_pow`):**
    For `1 ≤ k` and any `a : Fin k → ℝ`, `|∏ i : Fin k, a i| ≤ (1 / k) * ∑ i : Fin k, |a i| ^ k`
    (proved directly via `Real.log_le_sub_one_of_pos` with zero fractional exponents). -/
theorem abs_prod_le_avg_pow {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) :
    |∏ i : Fin k, a i| ≤ (1 / (k : ℝ)) * ∑ i : Fin k, |a i| ^ k := by
  rw [Finset.abs_prod]
  set x : Fin k → ℝ := fun i ↦ |a i|
  have hx_nn : ∀ i : Fin k, 0 ≤ x i := fun i ↦ abs_nonneg (a i)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set A : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, (x i) ^ k
  have hA_nn : 0 ≤ A :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx_nn i) k)
  by_cases hzero : ∃ i : Fin k, x i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
    exact hA_nn
  · push Not at hzero
    have hx_pos : ∀ i : Fin k, 0 < x i := fun i ↦ lt_of_le_of_ne (hx_nn i) (hzero i).symm
    have hsum_pos : 0 < ∑ i : Fin k, (x i) ^ k :=
      Finset.sum_pos (fun i _ ↦ pow_pos (hx_pos i) k) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hA_pos : 0 < A := mul_pos (one_div_pos.mpr hk_pos) hsum_pos
    have hlog_sum : (∑ i : Fin k, Real.log ((x i) ^ k / A)) ≤ 0 := by
      have hle := Finset.sum_le_sum fun (i : Fin k) (_ : i ∈ Finset.univ) ↦
        Real.log_le_sub_one_of_pos (div_pos (pow_pos (hx_pos i) k) hA_pos)
      have hrhs : (∑ i : Fin k, ((x i) ^ k / A - 1)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hkA : ∑ i : Fin k, (x i) ^ k = (k : ℝ) * A := by
          dsimp only [A]
          field_simp [hk_pos.ne']
        rw [hkA, mul_div_cancel_right₀ _ hA_pos.ne', sub_self]
      rwa [hrhs] at hle
    have hprod_pos : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 < (x i) ^ k / A :=
      fun i _ ↦ div_pos (pow_pos (hx_pos i) k) hA_pos
    rw [← Real.log_prod fun i hi ↦ (hprod_pos i hi).ne'] at hlog_sum
    have hprod_le_one : (∏ i : Fin k, ((x i) ^ k / A)) ≤ 1 := by
      have hp_pos : 0 < ∏ i : Fin k, ((x i) ^ k / A) := Finset.prod_pos hprod_pos
      exact (Real.log_nonpos_iff hp_pos.le).mp hlog_sum
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, div_le_one (pow_pos hA_pos k)] at hprod_le_one
    exact le_of_pow_le_pow_left₀ (by omega) hA_pos.le hprod_le_one

/-- **Homogeneous Weighted Power AM-GM (`abs_prod_le_weighted_avg_pow`):**
    For `1 ≤ k` and positive channel scales `w : Fin k → ℝ` (`∀ i, 0 < w i`),
    `|∏ i, a i| ≤ (∏ i, w i) * ((1 / k) * ∑ i, (|a i| / w i) ^ k)`. -/
theorem abs_prod_le_weighted_avg_pow {k : ℕ} (hk : 1 ≤ k)
    {w : Fin k → ℝ} (hw : ∀ i : Fin k, 0 < w i) (a : Fin k → ℝ) :
    |∏ i : Fin k, a i| ≤
      (∏ i : Fin k, w i) * ((1 / (k : ℝ)) * ∑ i : Fin k, (|a i| / w i) ^ k) := by
  have hrew : ∏ i : Fin k, a i = (∏ i : Fin k, w i) * ∏ i : Fin k, (a i / w i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ (a i) (hw i).ne').symm
  have hw_pos : 0 < ∏ i : Fin k, w i := Finset.prod_pos fun i _ ↦ hw i
  rw [hrew, abs_mul, abs_of_pos hw_pos]
  have hamgm := abs_prod_le_avg_pow hk (fun i ↦ a i / w i)
  have habs_div : ∀ i : Fin k, |a i / w i| = |a i| / w i := fun i ↦ by
    rw [abs_div, abs_of_pos (hw i)]
  simp_rw [habs_div] at hamgm
  exact mul_le_mul_of_nonneg_left hamgm hw_pos.le

end TorusInfDistMetricAndAMGM

section DisjointBallAndThickAnnulusMarkov



/-- Predicate selecting links `(y, μ)` whose basepoint lies within periodic `ℓ^∞` distance `≤ r`
    of center `z` on `cube4 M`. -/
def ballLinkPred (M r : ℕ) (z : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Prop :=
  torusInfDist M z e.1 ≤ r

instance instDecidablePredBallLinkPred (M r : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (ballLinkPred M r z) :=
  fun e ↦ Nat.decLe (torusInfDist M z e.1) r

/-- Boolean predicate testing whether plaquette `p` reads at least one link in `ballLinkPred M r
    z`. -/
def plaqTouchesBall (M r : ℕ) (z : Site4D (cube4 M)) (p : Plaquette4D (cube4 M)) : Bool :=
  decide (torusInfDist M z p.1 ≤ r ∨
    torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r ∨
    torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r)

/-- Patches interior links `u_in : Subtype (ballLinkPred M r z) → G` onto exterior links `W`. -/
def patchBallLinks {G : Type*} (M r : ℕ) (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G) :
    Link4D (cube4 M) → G :=
  fun e ↦ if he : ballLinkPred M r z e then u_in ⟨e, he⟩ else W e

/-- Normalized product Haar probability measure on interior ball links `Subtype (ballLinkPred M r
    z)`. -/
def ballLinkHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Measure (Subtype (ballLinkPred M r z) → G) :=
  Measure.pi (fun _ : Subtype (ballLinkPred M r z) ↦ probHaar G)

/-- Local ball Boltzmann factor summing plaquettes touching `ballLinkPred M r z`. -/
def ballWilsonBoltzmann (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ plaqTouchesBall M r z p = true),
    s (plaquetteHolonomy4D U p))

/-- Exterior Boltzmann factor summing plaquettes NOT touching `ballLinkPred M r z`. -/
def extWilsonBoltzmann (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (plaqTouchesBall M r z p = true)),
    s (plaquetteHolonomy4D U p))

private lemma wilsonBoltzmann4D_eq_ball_mul_ext (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    wilsonBoltzmann4D s β U =
      ballWilsonBoltzmann G s β M r z U * extWilsonBoltzmann G s β M r z U := by
  unfold wilsonBoltzmann4D wilsonAction4D ballWilsonBoltzmann extWilsonBoltzmann
  rw [← Real.exp_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]

private lemma extWilsonBoltzmann_patchBallLinks (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (u_in : Subtype (ballLinkPred M r z) → G)
    (W : Link4D (cube4 M) → G) :
    extWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) =
      extWilsonBoltzmann G s β M r z W := by
  unfold extWilsonBoltzmann
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hnot : ¬ (plaqTouchesBall M r z p = true) := (Finset.mem_filter.mp hp).2
  unfold plaqTouchesBall at hnot
  rw [decide_eq_true_eq] at hnot
  push Not at hnot
  rcases hnot with ⟨h0, h1, h2⟩
  have hn0 : ¬ ballLinkPred M r z (p.1, p.2.1.1) := not_le.mpr h0
  have hn0' : ¬ ballLinkPred M r z (p.1, p.2.1.2) := not_le.mpr h0
  have hn1 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
  have hn2 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
  congr 1
  unfold plaquetteHolonomy4D patchBallLinks
  simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]

private lemma ballWilsonBoltzmann_patchBallLinks_congr (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ r + 2 → W₁ e = W₂ e) :
    ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W₁) =
      ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W₂) := by
  unfold ballWilsonBoltzmann
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have htouch : plaqTouchesBall M r z p = true := (Finset.mem_filter.mp hp).2
  unfold plaqTouchesBall at htouch
  rw [decide_eq_true_eq] at htouch
  have hp1_le : torusInfDist M z p.1 ≤ r + 1 := by
    rcases htouch with h0 | h1 | h2
    · omega
    · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
      rw [torusInfDist_symm] at hs
      have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1
      omega
    · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
      rw [torusInfDist_symm] at hs
      have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1
      omega
  have hs1_le : torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r + 2 := by
    have htr := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.1)
    have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
    omega
  have hs2_le : torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r + 2 := by
    have htr := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.2)
    have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
    omega
  have hlink_eq : ∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ r + 2 →
      patchBallLinks M r z u_in W₁ e = patchBallLinks M r z u_in W₂ e := by
    intro e he
    unfold patchBallLinks
    by_cases hb : ballLinkPred M r z e
    · simp only [hb, ↓reduceDIte]
    · simp only [hb, ↓reduceDIte, hW e he]
  have hp1_le2 : torusInfDist M z p.1 ≤ r + 2 := by omega
  congr 1
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hlink_eq (p.1, p.2.1.1) hp1_le2,
    hlink_eq (shiftSite4D p.1 p.2.1.1, p.2.1.2) hs1_le,
    hlink_eq (shiftSite4D p.1 p.2.1.2, p.2.1.1) hs2_le,
    hlink_eq (p.1, p.2.1.2) hp1_le2]

/-- Conditional partition integral over interior ball links `ballLinkPred M r z` holding exterior
    links of `W` fixed. -/
def ballCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) : ℝ :=
  ∫ u_in : Subtype (ballLinkPred M r z) → G,
    wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z)

/-- Exact conditional Wilson expectation of `Φ` given all links outside `ballLinkPred M r z`. -/
def ballCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype (ballLinkPred M r z) → G,
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        Φ (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z)) /
    ballCondPartition G s β M r z W

private lemma continuous_patchBallLinks_pair (G : Type*) [TopologicalSpace G]
    (M r : ℕ) (z : Site4D (cube4 M)) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (ballLinkPred M r z) → G) ↦
      patchBallLinks M r z p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))).comp continuous_snd
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

theorem ballCondPartition_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ)
    [NeZero M] (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    0 < ballCondPartition G s β M r z W := by
  have : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar; infer_instance
  let f : (Subtype (ballLinkPred M r z) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).comp
      ((continuous_patchBallLinks_pair G M r z).comp (continuous_const.prodMk continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := Real.exp_pos _
  have hmono : (∫ _u : Subtype (ballLinkPred M r z) → G, f u₀ ∂(ballLinkHaar G M r z)) ≤
      ballCondPartition G s β M r z W :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

theorem continuous_ballCondExpect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ)
    [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (ballCondPartition G s β M r z) ∧
    Continuous (ballCondExpect G s β M r z Φ) := by
  have : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar; infer_instance
  have hpatch := continuous_patchBallLinks_pair G M r z
  have hB : Continuous (fun p : (Link4D (cube4 M) → G) ×
      (Subtype (ballLinkPred M r z) → G) ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := ballLinkHaar G M r z)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M r z) → G) ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hpart : Continuous (ballCondPartition G s β M r z) := hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := ballLinkHaar G M r z)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M r z) → G) ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        Φ (patchBallLinks M r z u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact ⟨hpart, hnum_s.div hpart fun W ↦ (ballCondPartition_pos G hs β M r z W).ne'⟩

theorem abs_ballCondExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ)
    [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M r z Φ W| ≤ B := by
  have : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar; infer_instance
  have hZ := ballCondPartition_pos G hs β M r z W
  unfold ballCondExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hpatch : Continuous (fun u_in ↦ patchBallLinks M r z u_in W) :=
    (continuous_patchBallLinks_pair G M r z).comp (continuous_const.prodMk continuous_id)
  have hw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hprod_cont := hw_cont.mul (hΦ.comp hpatch)
  calc |∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          Φ (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z)|
      ≤ ∫ u_in, ‖wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          Φ (patchBallLinks M r z u_in W)‖ ∂(ballLinkHaar G M r z) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) * B
          ∂(ballLinkHaar G M r z) := by
        refine integral_mono
          (hprod_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun u_in ↦ ?_
        have hw_pos : 0 < wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB _) hw_pos.le
    _ = B * ballCondPartition G s β M r z W := by
        rw [integral_mul_const, mul_comm]; rfl

/-- **Collar Locality of `ballCondExpect` (`ballCondExpect_congr_collar`):**
    Because `extWilsonBoltzmann` cancels identically between numerator and `ballCondPartition`,
    for any observable `Φ` reading only `ballLinkPred M r z`, `ballCondExpect G s β M r z Φ W`
    depends ONLY on links within `torusInfDist M z e.1 ≤ r + 2`! -/
theorem ballCondExpect_congr_collar (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ r + 2 → W₁ e = W₂ e) :
    ballCondExpect G s β M r z Φ W₁ = ballCondExpect G s β M r z Φ W₂ := by
  have hext_eq : ∀ (W : Link4D (cube4 M) → G),
      ballCondExpect G s β M r z Φ W =
        (∫ u_in, ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) *
            Φ (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z)) /
          (∫ u_in, ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W)
            ∂(ballLinkHaar G M r z)) := by
    intro W
    unfold ballCondExpect ballCondPartition
    have hnum_pt : ∀ u_in,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) * Φ (patchBallLinks M r z u_in W) =
          extWilsonBoltzmann G s β M r z W *
            (ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) *
              Φ (patchBallLinks M r z u_in W)) := fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_ball_mul_ext G s β M r z,
        extWilsonBoltzmann_patchBallLinks G s β M r z u_in W]
      ring
    have hden_pt : ∀ u_in,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) =
          extWilsonBoltzmann G s β M r z W *
            ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) := fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_ball_mul_ext G s β M r z,
        extWilsonBoltzmann_patchBallLinks G s β M r z u_in W]
      ring
    simp_rw [hnum_pt, hden_pt, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  rw [hext_eq W₁, hext_eq W₂]
  have hΦ_pt : ∀ u_in, Φ (patchBallLinks M r z u_in W₁) = Φ (patchBallLinks M r z u_in W₂) :=
    fun u_in ↦ hΦ_loc _ _ fun e he ↦ by simp [patchBallLinks, he]
  have hB_pt : ∀ u_in,
      ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W₁) =
        ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W₂) :=
    fun u_in ↦ ballWilsonBoltzmann_patchBallLinks_congr G s β z u_in hW
  simp_rw [hB_pt, hΦ_pt]

/-- **Single-Ball Markov Tower Law (`ymExpect4D_mul_ballCondExpect_eq`):**
    For any continuous `G_ext` independent of `ballLinkPred M r z` and any continuous `Φ`,
    `ymExpect4D (G_ext * Φ) = ymExpect4D (G_ext * ballCondExpect Φ)`. -/
theorem ymExpect4D_mul_ballCondExpect_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {G_ext Φ : (Link4D (cube4 M) → G) → ℝ}
    (hG_cont : Continuous G_ext) (hΦ_cont : Continuous Φ)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * Φ U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * ballCondExpect G s β M r z Φ U) := by
  unfold ymExpect4D
  congr 1
  let P := ballLinkPred M r z
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ_in := ballLinkHaar G M r z
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in ballLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D μ_in ballLinkHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchBallLinks M r z u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchBallLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := (continuous_ballCondExpect G hs β M r z hΦ_cont).2
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΦ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * ballCondExpect G s β M r z Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype P → G, G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
    fun u_in ↦ hG_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchBallLinks, he]
  have hC_indep : ∀ u_in : Subtype P → G,
      ballCondExpect G s β M r z Φ (me.symm (u_in, w_out)) =
        ballCondExpect G s β M r z Φ (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype P → G,
        patchBallLinks M r z v_in (me.symm (u_in, w_out)) =
          patchBallLinks M r z v_in (liftOut w_out) := by
      intro v_in; funext e
      by_cases he : ballLinkPred M r z e
      · simp only [patchBallLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchBallLinks, he, ↓reduceDIte]
    unfold ballCondExpect ballCondPartition
    simp_rw [hp_eq]
  have hlhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
      G_ext (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) *
          Φ (patchBallLinks M r z u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
        G_ext (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) *
            Φ (patchBallLinks M r z u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) *
          ballCondExpect G s β M r z Φ (me.symm (u_in, w_out))) ∂μ_in) =
      (G_ext (liftOut w_out) * ballCondExpect G s β M r z Φ (liftOut w_out)) *
        ballCondPartition G s β M r z (liftOut w_out) := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) *
            ballCondExpect G s β M r z Φ (me.symm (u_in, w_out))) =
        (G_ext (liftOut w_out) * ballCondExpect G s β M r z Φ (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (ballCondPartition_pos G hs β M r z (liftOut w_out)).ne'
  unfold ballCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-- **UCOL1a (`ymExpect4D_disjoint_balls_prod_eq` — Exact `k`-Ball Markov Conditional Product):**
    Whenever `k` sites `σ : Fin k → Site4D (cube4 M)` satisfy pairwise separation
    `r i + r j + 3 ≤ torusInfDist M (σ i) (σ j)` and each observable `Φ i` is continuous and
    reads only `ballLinkPred M (r i) (σ i)`, the `k`-point `ymExpect4D` equals the `ymExpect4D`
    of the product of conditional ball expectations `∏ i,
        ballCondExpect G s β M (r i) (σ i) (Φ i)`. -/
theorem ymExpect4D_disjoint_balls_prod_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M k : ℕ} [NeZero M] (σ : Fin k → Site4D (cube4 M)) (r : Fin k → ℕ)
    (hsep : ∀ i j : Fin k, i ≠ j → r i + r j + 3 ≤ torusInfDist M (σ i) (σ j))
    (Φ : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_cont : ∀ i : Fin k, Continuous (Φ i))
    (hΦ_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) → Φ i U₁ = Φ i U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin k, Φ i U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, ballCondExpect G s β M (r i) (σ i) (Φ i) U) := by
  have hgen : ∀ (S : Finset (Fin k)) (G_ext : (Link4D (cube4 M) → G) → ℝ),
      Continuous G_ext →
      (∀ (i : Fin k), i ∈ S → ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) →
          G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * ∏ i ∈ S, Φ i U) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ G_ext U * ∏ i ∈ S, ballCondExpect G s β M (r i) (σ i) (Φ i) U) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro G_ext _ _
      simp only [Finset.prod_empty]
    | @insert i₀ S' hi₀ ih =>
      intro G_ext hG_cont hG_indep
      have hrew1 : (fun U ↦ G_ext U * ∏ i ∈ insert i₀ S', Φ i U) =
          fun U ↦ (G_ext U * ∏ j ∈ S', Φ j U) * Φ i₀ U := by
        funext U; rw [Finset.prod_insert hi₀]; ring
      have hprod_S'_cont : Continuous (fun U ↦ ∏ j ∈ S', Φ j U) :=
        continuous_finsetProd S' fun j _ ↦ hΦ_cont j
      have hstep1 := ymExpect4D_mul_ballCondExpect_eq G hs β (σ i₀) (r := r i₀)
        (G_ext := fun U ↦ G_ext U * ∏ j ∈ S', Φ j U)
        (hG_cont.mul hprod_S'_cont) (hΦ_cont i₀) fun U₁ U₂ hU ↦ by
          have hg := hG_indep i₀ (Finset.mem_insert_self i₀ S') U₁ U₂ hU
          have hp : (∏ j ∈ S', Φ j U₁) = ∏ j ∈ S', Φ j U₂ := by
            refine Finset.prod_congr rfl fun j hj ↦ hΦ_loc j U₁ U₂ fun e hej ↦ hU e fun hei₀ ↦ ?_
            have hji₀ : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
            have htr := torusInfDist_triangle (σ j) e.1 (σ i₀)
            rw [torusInfDist_symm M e.1 (σ i₀)] at htr
            have hs_ij := hsep j i₀ hji₀
            unfold ballLinkPred at hej hei₀
            omega
          rw [hg, hp]
      rw [hrew1, hstep1]
      have hrew2 : (fun U ↦ (G_ext U * ∏ j ∈ S', Φ j U) *
            ballCondExpect G s β M (r i₀) (σ i₀) (Φ i₀) U) =
          fun U ↦ (G_ext U * ballCondExpect G s β M (r i₀) (σ i₀) (Φ i₀) U) *
            ∏ j ∈ S', Φ j U := by
        funext U; ring
      rw [hrew2]
      have hcond_cont := (continuous_ballCondExpect G hs β M (r i₀) (σ i₀) (hΦ_cont i₀)).2
      have hstep2 := ih (fun U ↦ G_ext U * ballCondExpect G s β M (r i₀) (σ i₀) (Φ i₀) U)
        (hG_cont.mul hcond_cont) fun j hj U₁ U₂ hU ↦ by
          have hg := hG_indep j (Finset.mem_insert_of_mem hj) U₁ U₂ hU
          have hji₀ : i₀ ≠ j := fun h ↦ hi₀ (h ▸ hj)
          have hcb := ballCondExpect_congr_collar G s β (σ i₀) (hΦ_loc i₀)
            (W₁ := U₁) (W₂ := U₂) fun e he_col ↦ hU e fun he_j ↦ by
              have htr := torusInfDist_triangle (σ i₀) e.1 (σ j)
              rw [torusInfDist_symm M e.1 (σ j)] at htr
              have hs_ij := hsep i₀ j hji₀
              unfold ballLinkPred at he_j
              omega
          rw [hg, hcb]
      rw [hstep2]
      congr 1; funext U; rw [Finset.prod_insert hi₀]; ring
  have h1 := hgen Finset.univ (fun _ ↦ 1) continuous_const (fun _ _ _ _ _ ↦ rfl)
  simpa only [one_mul] using h1

/-- Equivalence shifting interior ball links around `z` by `v : Site4D (cube4 M)`. -/
def ballLinkShiftEquiv (M r : ℕ) (z v : Site4D (cube4 M)) :
    Subtype (ballLinkPred M r z) ≃ Subtype (ballLinkPred M r (z + v)) where
  toFun e := ⟨(e.1.1 + v, e.1.2), by
    change torusInfDist M (z + v) (e.1.1 + v) ≤ r
    rw [torusInfDist_add_right]
    exact e.2⟩
  invFun e := ⟨(e.1.1 - v, e.1.2), by
    change torusInfDist M z (e.1.1 - v) ≤ r
    have h := torusInfDist_add_right M z (e.1.1 - v) v
    rw [sub_add_cancel] at h
    rw [← h]
    exact e.2⟩
  left_inv e := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv e := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)

/-- **Shift Covariance of `ballCondExpect` (`ballCondExpect_shift_site`):**
    For any shift-covariant site observable `ψ` (`∀ z v U, ψ (z + v) (shiftConfig v U) = ψ z U`),
    `ballCondExpect G s β M r (z + v) (ψ (z +
        v)) (shiftConfig v W) = ballCondExpect ... z (ψ z) W`. -/
theorem ballCondExpect_shift_site (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M]
    (z v : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_shift : ∀ (x u : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + u) (shiftConfig u U) = ψ x U)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r (z + v) (ψ (z + v)) (shiftConfig v W) =
      ballCondExpect G s β M r z (ψ z) W := by
  let eqv := ballLinkShiftEquiv M r z v
  let me := MeasurableEquiv.piCongrLeft (fun _ : Subtype (ballLinkPred M r (z + v)) ↦ G) eqv
  have hmp : MeasurePreserving me (ballLinkHaar G M r z) (ballLinkHaar G M r (z + v)) := by
    unfold ballLinkHaar
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Subtype (ballLinkPred M r (z + v)) ↦ probHaar G) eqv
  have hpatch_eq : ∀ u_in : Subtype (ballLinkPred M r z) → G,
      patchBallLinks M r (z + v) (me u_in) (shiftConfig v W) =
        shiftConfig v (patchBallLinks M r z u_in W) := by
    intro u_in; funext ⟨y, μ⟩
    have hshift_app : ∀ U : Link4D (cube4 M) → G,
        shiftConfig v U (y, μ) = U (y - v, μ) := fun U ↦ by
      have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M) v U (y - v) μ
      rwa [sub_add_cancel] at h1
    rw [hshift_app]
    have hpred_iff : ballLinkPred M r (z + v) (y, μ) ↔ ballLinkPred M r z (y - v, μ) := by
      unfold ballLinkPred
      dsimp only
      have h := torusInfDist_add_right M z (y - v) v
      rw [sub_add_cancel] at h
      rw [h]
    by_cases hy : ballLinkPred M r (z + v) (y, μ)
    · have hy' : ballLinkPred M r z (y - v, μ) := hpred_iff.mp hy
      unfold patchBallLinks
      simp only [hy, hy', ↓reduceDIte]
      change (Equiv.piCongrLeft (fun _ : Subtype (ballLinkPred M r (z + v)) ↦ G) eqv u_in)
          ⟨(y, μ), hy⟩ = u_in ⟨(y - v, μ), hy'⟩
      have heqv_eq : (⟨(y, μ), hy⟩ : Subtype (ballLinkPred M r (z + v))) =
          eqv ⟨(y - v, μ), hy'⟩ :=
        Subtype.ext (Prod.ext (sub_add_cancel y v).symm rfl)
      rw [heqv_eq, Equiv.piCongrLeft_apply_apply]
    · have hy' : ¬ ballLinkPred M r z (y - v, μ) := fun h ↦ hy (hpred_iff.mpr h)
      unfold patchBallLinks
      simp only [hy, hy', ↓reduceDIte, hshift_app]
  unfold ballCondExpect ballCondPartition
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map, me.measurableEmbedding.integral_map]
  have hnum : ∀ u_in : Subtype (ballLinkPred M r z) → G,
      wilsonBoltzmann4D s β (patchBallLinks M r (z + v) (me u_in) (shiftConfig v W)) *
        ψ (z + v) (patchBallLinks M r (z + v) (me u_in) (shiftConfig v W)) =
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        ψ z (patchBallLinks M r z u_in W) := fun u_in ↦ by
    rw [hpatch_eq u_in, Peristrophe.wilsonBoltzmann4D_shiftConfig, hψ_shift]
  have hden : ∀ u_in : Subtype (ballLinkPred M r z) → G,
      wilsonBoltzmann4D s β (patchBallLinks M r (z + v) (me u_in) (shiftConfig v W)) =
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) := fun u_in ↦ by
    rw [hpatch_eq u_in, Peristrophe.wilsonBoltzmann4D_shiftConfig]
  simp_rw [hnum, hden]

/-- **4D Thick-Annulus Centered Conditional Observable (`annulusCondCentred`):**
    Averages `ballCondExpect G s β M (R + j) z (ψ z) - fieldMean s β (cube4 M) ψ` uniformly over
    all `R` concentric radii `R + j ∈ [R, 2 * R)`, smoothing the boundary condition over a 4D
    annulus of volume `(4 R)^4 - (2 R)^4`. -/
def annulusCondCentred (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) : ℝ :=
  (1 / (R : ℝ)) * ∑ j : Fin R,
    (ballCondExpect G s β M (R + j.1) z (ψ z) W - fieldMean s β (cube4 M) ψ)

theorem continuous_annulusCondCentred (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R : ℕ} [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_cont : ∀ z, Continuous (ψ z)) (z : Site4D (cube4 M)) :
    Continuous (annulusCondCentred G s β M R ψ z) := by
  unfold annulusCondCentred
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact ((continuous_ballCondExpect G hs β M (R + j.1) z (hψ_cont z)).2).sub continuous_const

theorem annulusCondCentred_shift_site (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_shift : ∀ (x u : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + u) (shiftConfig u U) = ψ x U)
    (z v : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M R ψ (z + v) (shiftConfig v W) =
      annulusCondCentred G s β M R ψ z W := by
  unfold annulusCondCentred
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ballCondExpect_shift_site G s β z v ψ hψ_shift W]

/-- **UCOL1b (`ymExpect4D_centred_prod_eq_annulusCondCentred_prod` — Exact 4D Thick-Annulus
    Identity):**
    For `1 ≤ R`, any `k` sites `σ : Fin k → Site4D (cube4 M)` at pairwise periodic `ℓ^∞` distance
    `4 * R + 3 ≤ torusInfDist M (σ i) (σ j)`, and local continuous observables `ψ i` reading only
    `SiteNear4D (cube4 M) r_loc` with `r_loc ≤ R`:
    `ymExpect4D (∏ i, centred (ψ i) (σ i)) = ymExpect4D (∏ i, annulusCondCentred R (ψ i) (σ i))`! -/
theorem ymExpect4D_centred_prod_eq_annulusCondCentred_prod
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (ψ : Fin k → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ (i : Fin k) (z : Site4D (cube4 M)), Continuous (ψ i z))
    (hψ_loc : ∀ (i : Fin k) (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ i z U₁ = ψ i z U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hper_tuple : ∀ τ : Fin k → Fin R,
      ymExpect4D G s β (cube4 M)
          (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i))) := by
    intro τ
    have hsep_τ : ∀ i j : Fin k, i ≠ j →
        (R + (τ i).1) + (R + (τ j).1) + 3 ≤ torusInfDist M (σ i) (σ j) := by
      intro i j hij
      have hi := (τ i).2
      have hj := (τ j).2
      have hs_ij := hsep i j hij
      omega
    have heq := ymExpect4D_disjoint_balls_prod_eq G hs β σ (fun i ↦ R + (τ i).1) hsep_τ
      (fun i ↦ centred s β (cube4 M) (ψ i) (σ i))
      (fun i ↦ (hψ_cont i (σ i)).sub continuous_const)
      (fun i U₁ U₂ hU ↦ by
        unfold centred
        congr 1
        refine hψ_loc i (σ i) U₁ U₂ fun e hnear ↦ hU e ?_
        have hd := siteNear4D_imp_torusInfDist_le hnear
        unfold ballLinkPred
        omega)
    rw [heq]
    congr 1; funext U
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    unfold ballCondExpect ballCondPartition centred
    set Z_i := ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U)
      ∂(ballLinkHaar G M (R + (τ i).1) (σ i))
    have hZ_ne : Z_i ≠ 0 := (ballCondPartition_pos G hs β M (R + (τ i).1) (σ i) U).ne'
    have hpatch_c : Continuous (fun u_in ↦ patchBallLinks M (R + (τ i).1) (σ i) u_in U) :=
      (continuous_patchBallLinks_pair G M (R + (τ i).1) (σ i)).comp
        (continuous_const.prodMk continuous_id)
    have hB_c := (continuous_wilsonBoltzmann4D G hs β).comp hpatch_c
    have : IsProbabilityMeasure (ballLinkHaar G M (R + (τ i).1) (σ i)) := by
      unfold ballLinkHaar; infer_instance
    have hsub_pt : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
          (ψ i (σ i) (patchBallLinks M (R + (τ i).1) (σ i) u_in U) -
            fieldMean s β (cube4 M) (ψ i))) =
        fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
            ψ i (σ i) (patchBallLinks M (R + (τ i).1) (σ i) u_in U) -
          wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
            fieldMean s β (cube4 M) (ψ i) := by
      funext u_in; ring
    have hint1 : Integrable (fun u_in ↦
        wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
          ψ i (σ i) (patchBallLinks M (R + (τ i).1) (σ i) u_in U))
        (ballLinkHaar G M (R + (τ i).1) (σ i)) :=
      (hB_c.mul ((hψ_cont i (σ i)).comp hpatch_c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u_in ↦
        wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
          fieldMean s β (cube4 M) (ψ i))
        (ballLinkHaar G M (R + (τ i).1) (σ i)) :=
      (hB_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsub_pt, integral_sub hint1 hint2,
      integral_mul_const, sub_div, mul_div_cancel_left₀ _ hZ_ne]
  have hprod_expand : ∀ U : Link4D (cube4 M) → G,
      (∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) =
        ((1 / (R : ℝ)) ^ k) *
          ∑ τ : Fin k → Fin R,
            ∏ i : Fin k,
              (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
                fieldMean s β (cube4 M) (ψ i)) := by
    intro U
    unfold annulusCondCentred
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Fintype.prod_sum fun (i : Fin k) (j : Fin R) ↦
      ballCondExpect G s β M (R + j.1) (σ i) (ψ i (σ i)) U - fieldMean s β (cube4 M) (ψ i)
  simp_rw [hprod_expand]
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)]
  unfold ymExpect4D
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hterm_int : ∀ τ : Fin k → Fin R, Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U *
        ∏ i : Fin k,
          (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
            fieldMean s β (cube4 M) (ψ i))) (linkHaar4D G (cube4 M)) := fun τ ↦ by
    refine integrable_continuous_linkHaar4D G (hB_cont.mul ?_)
    exact continuous_finsetProd Finset.univ fun i _ ↦
      ((continuous_ballCondExpect G hs β M (R + (τ i).1) (σ i)
        (hψ_cont i (σ i))).2).sub continuous_const
  have hpull_sum : (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s β U * ∑ τ : Fin k → Fin R,
          ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i))) =
      fun U ↦ ∑ τ : Fin k → Fin R,
        (wilsonBoltzmann4D s β U *
          ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i))) := by
    funext U; rw [Finset.mul_sum]
  rw [hpull_sum, integral_finsetSum Finset.univ fun τ _ ↦ hterm_int τ, Finset.sum_div]
  have hconst_tau : ∀ τ : Fin k → Fin R,
      (∫ U, wilsonBoltzmann4D s β U *
          ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i)) ∂(linkHaar4D G (cube4 M))) /
        wilsonPartition4D G s β (cube4 M) =
      (∫ U, wilsonBoltzmann4D s β U *
          ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U ∂(linkHaar4D G (cube4 M))) /
        wilsonPartition4D G s β (cube4 M) :=
    fun τ ↦ (hper_tuple τ).symm
  simp_rw [hconst_tau]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  have hcancel : (1 / (R : ℝ)) ^ k * ((R ^ k : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_pow, one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hR_pos.ne')]
  rw [hcancel, one_mul]

/-- **UCOL1c (`abs_ymExpect4D_centred_prod_le_weighted_annulus_origin`):**
    Combines `UCOL1b`, `abs_prod_le_weighted_avg_pow`, and torus shift invariance (`shiftConfig`):
    for `1 ≤ k`, `1 ≤ R`, `r_loc ≤ R`, positive channel weights `w : Fin k → ℝ`, and `4 * R + 3 ≤
    torusInfDist M (σ i) (σ j)` (`i ≠ j`), the `k`-point expectation on ANY torus size `M` is
    bounded purely by single-origin `k`-th moments of `annulusCondCentred ... 0`! -/
theorem abs_ymExpect4D_centred_prod_le_weighted_annulus_origin
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (ψ : Fin k → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ (i : Fin k) (z : Site4D (cube4 M)), Continuous (ψ i z))
    (hψ_shift : ∀ (i : Fin k) (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ i (x + v) (shiftConfig v U) = ψ i x U)
    (hψ_loc : ∀ (i : Fin k) (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ i z U₁ = ψ i z U₂)
    {w : Fin k → ℝ} (hw : ∀ i : Fin k, 0 < w i) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U)| ≤
      (∏ i : Fin k, w i) * ((1 / (k : ℝ)) *
        ∑ i : Fin k, (w i)⁻¹ ^ k *
          ymExpect4D G s β (cube4 M)
            (fun U ↦ |annulusCondCentred G s β M R (ψ i) 0 U| ^ k)) := by
  rw [ymExpect4D_centred_prod_eq_annulusCondCentred_prod G hs β hR hr_le σ hsep ψ hψ_cont hψ_loc]
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hprod_cont : Continuous (fun U ↦ ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_annulusCondCentred G hs β (hψ_cont i) (σ i)
  have hdom_cont : Continuous (fun U ↦
      (∏ i : Fin k, w i) * ((1 / (k : ℝ)) *
        ∑ i : Fin k, (|annulusCondCentred G s β M R (ψ i) (σ i) U| / w i) ^ k)) :=
    continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_annulusCondCentred G hs β (hψ_cont i) (σ i)).abs).div_const (w i)).pow k))
  have hstep1 : |ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U)| ≤
      ymExpect4D G s β (cube4 M) (fun U ↦
        (∏ i : Fin k, w i) * ((1 / (k : ℝ)) *
          ∑ i : Fin k, (|annulusCondCentred G s β M R (ψ i) (σ i) U| / w i) ^ k)) := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_div_iff_of_pos_right hZ_pos]
    calc |∫ U, wilsonBoltzmann4D s β U *
            (∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) ∂(linkHaar4D G (cube4 M))|
        ≤ ∫ U, ‖wilsonBoltzmann4D s β U *
            (∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U)‖ ∂(linkHaar4D G (cube4 M)) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ U, wilsonBoltzmann4D s β U *
            ((∏ i : Fin k, w i) * ((1 / (k : ℝ)) *
              ∑ i : Fin k, (|annulusCondCentred G s β M R (ψ i) (σ i) U| / w i) ^ k))
            ∂(linkHaar4D G (cube4 M)) := by
          refine integral_mono
            (integrable_continuous_linkHaar4D G (hB_cont.mul hprod_cont).norm)
            (integrable_continuous_linkHaar4D G (hB_cont.mul hdom_cont))
            fun U ↦ ?_
          have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left
            (abs_prod_le_weighted_avg_pow hk hw
              (fun i ↦ annulusCondCentred G s β M R (ψ i) (σ i) U))
            hw_pos.le
  refine hstep1.trans_eq ?_
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)]
  congr 2
  unfold ymExpect4D
  have hsum_pull : (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s β U *
          ∑ i : Fin k, (|annulusCondCentred G s β M R (ψ i) (σ i) U| / w i) ^ k) =
      fun U ↦ ∑ i : Fin k,
        wilsonBoltzmann4D s β U * ((w i)⁻¹ ^ k *
          |annulusCondCentred G s β M R (ψ i) (σ i) U| ^ k) := by
    funext U
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, mul_pow]; ring
  have hint_i : ∀ i : Fin k, Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * ((w i)⁻¹ ^ k *
        |annulusCondCentred G s β M R (ψ i) (σ i) U| ^ k))
      (linkHaar4D G (cube4 M)) := fun i ↦
    integrable_continuous_linkHaar4D G (hB_cont.mul (continuous_const.mul
      (((continuous_annulusCondCentred G hs β (hψ_cont i) (σ i)).abs).pow k)))
  rw [hsum_pull, integral_finsetSum Finset.univ fun i _ ↦ hint_i i, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp := Peristrophe.measurePreserving_shiftConfig (G := G) (N := cube4 M) (σ i)
  have hshift_i : (∫ U, wilsonBoltzmann4D s β U *
          ((w i)⁻¹ ^ k * |annulusCondCentred G s β M R (ψ i) (σ i) U| ^ k)
          ∂(linkHaar4D G (cube4 M))) =
      (w i)⁻¹ ^ k * ∫ U, wilsonBoltzmann4D s β U *
        |annulusCondCentred G s β M R (ψ i) 0 U| ^ k ∂(linkHaar4D G (cube4 M)) := by
    conv_lhs =>
      rw [← hmp.map_eq, (shiftConfig (G := G) (σ i)).measurableEmbedding.integral_map]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hann := annulusCondCentred_shift_site G s β (R := R) (ψ i) (hψ_shift i) 0 (σ i) U
    rw [zero_add] at hann
    rw [Peristrophe.wilsonBoltzmann4D_shiftConfig, hann]
    ring
  rw [hshift_i, mul_div_assoc]

/-- Specialization of `UCOL1c` to a single shift-covariant observable `ψ` (`w i = 1`):
    `|ymExpect4D (∏ i, centred ψ (σ i))| ≤ ymExpect4D (|annulusCondCentred R ψ 0| ^ k)`. -/
theorem abs_ymExpect4D_centred_prod_le_annulus_moment
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) ψ (σ i) U)| ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ |annulusCondCentred G s β M R ψ 0 U| ^ k) := by
  have h := abs_ymExpect4D_centred_prod_le_weighted_annulus_origin G hs β hk hR hr_le σ hsep
    (fun _ ↦ ψ) (fun _ ↦ hψ_cont) (fun _ ↦ hψ_shift) (fun _ ↦ hψ_loc)
    (w := fun _ ↦ 1) (fun _ ↦ one_pos)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simpa [Finset.prod_const_one, inv_one, one_pow, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hk_ne] using h

end DisjointBallAndThickAnnulusMarkov

/-!
## Section 2 (`UCOL2`): Hubbard–Stratonovich Quadratic MGF, Linear-`k!` Hanson–Wright Multi-Channel
Moments, Multipole `R^{-4k}` Weld, and UV-Horizon Shell Clamping
-/

private lemma multidimGaussZ_pos {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) :
    0 < multidimGaussZ Q := by
  classical
  obtain ⟨hdet_pos, -, hZ_eq⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  rw [hZ_eq]
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  exact div_pos (pow_pos h2pi_pos _) (Real.sqrt_pos.mpr hdet_pos)

private lemma quadFormMat_eq_dotProduct_mulVec {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat Q v = dotProduct v (Q.mulVec v) := by
  unfold quadFormMat Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadFormMat_smul_vec {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (c : ℝ) (x : I → ℝ) :
    quadFormMat M (c • x) = c ^ 2 * quadFormMat M x := by
  unfold quadFormMat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma continuous_quadFormMat {I : Type*} [Fintype I] (Q : Matrix I I ℝ) :
    Continuous (fun v : I → ℝ ↦ quadFormMat Q v) := by
  unfold quadFormMat
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

private lemma continuous_dotProduct_const {I : Type*} [Fintype I] (ℓ : I → ℝ) :
    Continuous (fun v : I → ℝ ↦ dotProduct ℓ v) := by
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)


private lemma gaussian_one_dim_std {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) = Real.sqrt (2 * Real.pi / c) := by
  have heq : (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) =
      fun t : ℝ ↦ Real.exp (-(c / 2) * t ^ 2) := by
    funext t
    congr 1
    ring
  rw [heq, integral_gaussian (c / 2)]
  congr 1
  field_simp [hc.ne']


private lemma quadFormMat_inv_bounds_and_zero {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (α : I → ℝ) :
    0 ≤ quadFormMat Q⁻¹ α ∧
    quadFormMat Q⁻¹ α ≤ (1 / c_min) * ∑ i : I, (α i) ^ 2 ∧
    (quadFormMat Q⁻¹ α = 0 → α = 0) := by
  obtain ⟨hdet_pos, -, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  set w : I → ℝ := Q⁻¹.mulVec α
  have hQw : Q.mulVec w = α := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hunit, Matrix.one_mulVec]
  have hco_w := hcoerc w
  rw [quadFormMat_eq_dotProduct_mulVec, hQw] at hco_w
  have hcs : (dotProduct w α) ^ 2 ≤ (∑ i : I, (w i) ^ 2) * (∑ i : I, (α i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w α
  have hq_eq : quadFormMat Q⁻¹ α = dotProduct w α := by
    rw [quadFormMat_eq_dotProduct_mulVec, dotProduct_comm]
  have hw_sq_nn : 0 ≤ ∑ i : I, (w i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdp_nn : 0 ≤ dotProduct w α := le_trans (mul_nonneg hc.le hw_sq_nn) hco_w
  have hzero : quadFormMat Q⁻¹ α = 0 → α = 0 := by
    intro h0
    rw [hq_eq] at h0
    have hsum0 : (∑ i : I, (w i) ^ 2) = 0 := by nlinarith [hw_sq_nn, hc, hco_w, h0]
    have hw0 : w = 0 := by
      funext i
      have hi_le : (w i) ^ 2 ≤ ∑ j : I, (w j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
      have hi0 : (w i) ^ 2 = 0 := le_antisymm (hsum0 ▸ hi_le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hi0
    rw [← hQw, hw0, Matrix.mulVec_zero]
  have hub : quadFormMat Q⁻¹ α ≤ (1 / c_min) * ∑ i : I, (α i) ^ 2 := by
    rw [hq_eq]
    by_cases hw0 : (∑ i : I, (w i) ^ 2) = 0
    · have hdp0 : dotProduct w α = 0 := by
        rw [hw0, zero_mul] at hcs
        nlinarith [sq_nonneg (dotProduct w α)]
      rw [hdp0]
      exact mul_nonneg (one_div_nonneg.mpr hc.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hw_pos : 0 < ∑ i : I, (w i) ^ 2 := lt_of_le_of_ne hw_sq_nn (Ne.symm hw0)
      have hstep1 : c_min ^ 2 * (∑ i : I, (w i) ^ 2) ^ 2 ≤ (dotProduct w α) ^ 2 := by
        have hmul := mul_le_mul hco_w hco_w (mul_nonneg hc.le hw_pos.le) hdp_nn
        nlinarith
      have hstep2 : (∑ i : I, (w i) ^ 2) ≤ (1 / c_min ^ 2) * ∑ i : I, (α i) ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hc 2)]
        nlinarith [hstep1.trans hcs]
      have hstep3 : (dotProduct w α) ^ 2 ≤ ((1 / c_min) * ∑ i : I, (α i) ^ 2) ^ 2 := by
        calc (dotProduct w α) ^ 2
            ≤ (∑ i : I, (w i) ^ 2) * (∑ i : I, (α i) ^ 2) := hcs
          _ ≤ ((1 / c_min ^ 2) * ∑ i : I, (α i) ^ 2) * (∑ i : I, (α i) ^ 2) :=
              mul_le_mul_of_nonneg_right hstep2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ((1 / c_min) * ∑ i : I, (α i) ^ 2) ^ 2 := by ring
      have hrhs_nn : 0 ≤ (1 / c_min) * ∑ i : I, (α i) ^ 2 :=
        mul_nonneg (one_div_nonneg.mpr hc.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [hstep3, hrhs_nn, sq_nonneg (dotProduct w α - (1 / c_min) * ∑ i : I, (α i) ^ 2)]
  exact ⟨hq_eq ▸ hdp_nn, hub, hzero⟩


/-- **Metric Cauchy–Schwarz Dual Inequality (`dotProduct_sq_le_quadFormMat_inv_mul`, `W = 0`):**
    For every symmetric coercive matrix `Q : Matrix I I ℝ` and vectors `α v : I → ℝ`,
    `(dotProduct α v)^2 ≤ quadFormMat Q⁻¹ α * quadFormMat Q v`. -/
theorem dotProduct_sq_le_quadFormMat_inv_mul {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (α v : I → ℝ) :
    (dotProduct α v) ^ 2 ≤ quadFormMat Q⁻¹ α * quadFormMat Q v := by
  obtain ⟨hdet_pos, -, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  obtain ⟨hs_nn, -, hs0_imp⟩ := quadFormMat_inv_bounds_and_zero Q hQ hc hcoerc α
  set s : ℝ := quadFormMat Q⁻¹ α
  by_cases hs0 : s = 0
  · have hα0 : α = 0 := hs0_imp hs0
    rw [hα0, zero_dotProduct, hs0]
    simp
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hQt : Qᵀ = Q := by
      have h := hQ.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    set w : I → ℝ := Q⁻¹.mulVec α
    set t : ℝ := dotProduct α v / s
    have hQw : Q.mulVec w = α := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hunit, Matrix.one_mulVec]
    have hq_nn : 0 ≤ quadFormMat Q (v - t • w) :=
      le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (hcoerc (v - t • w))
    have hq_sub : quadFormMat Q (v - t • w) =
        quadFormMat Q v - 2 * t * dotProduct α v + t ^ 2 * s := by
      rw [quadFormMat_eq_dotProduct_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hQw,
        dotProduct_sub, sub_dotProduct, sub_dotProduct]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsym1 : dotProduct v α = dotProduct α v := dotProduct_comm v α
      have hsym2 : dotProduct w (Q.mulVec v) = dotProduct α v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, hQw]
      have hwa : dotProduct w α = s := by
        dsimp [s, w]
        rw [quadFormMat_eq_dotProduct_mulVec, dotProduct_comm]
      rw [hsym1, hsym2, hwa, ← quadFormMat_eq_dotProduct_mulVec]
      ring
    rw [hq_sub] at hq_nn
    have hmul : 0 ≤ s * (quadFormMat Q v - 2 * t * dotProduct α v + t ^ 2 * s) :=
      mul_nonneg hs_pos.le hq_nn
    have hident : s * (quadFormMat Q v - 2 * t * dotProduct α v + t ^ 2 * s) =
        s * quadFormMat Q v - (dotProduct α v) ^ 2 := by
      dsimp [t]
      field_simp [hs_pos.ne']
      ring
    linarith

/-!
## Part B: Hubbard–Stratonovich Quadratic MGF & Linear-`k!` Hanson–Wright Moment Bounds
-/

/-- **One-Dimensional Hubbard–Stratonovich Identity (`hubbard_stratonovich_one_dim`, `W = 0`):**
    For every real scalar `b : ℝ`,
      `(1 / √(2π)) * ∫ u : ℝ, exp(b * u - (1/2) * u^2) = exp((1/2) * b^2)`. -/
theorem hubbard_stratonovich_one_dim (b : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) *
        (∫ u : ℝ, Real.exp (b * u - (1 / 2 : ℝ) * u ^ 2)) =
      Real.exp ((1 / 2 : ℝ) * b ^ 2) := by
  have hrew : (fun u : ℝ ↦ Real.exp (b * u - (1 / 2 : ℝ) * u ^ 2)) =
      fun u : ℝ ↦ Real.exp ((1 / 2 : ℝ) * b ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * 1 * (u - b) ^ 2) := by
    funext u
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * 1 * t ^ 2)) b,
    gaussian_one_dim_std one_pos, div_one]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
  calc (1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp ((1 / 2 : ℝ) * b ^ 2) * Real.sqrt (2 * Real.pi))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
          Real.exp ((1 / 2 : ℝ) * b ^ 2) := by rw [one_div]; ring
    _ = Real.exp ((1 / 2 : ℝ) * b ^ 2) := by rw [inv_mul_cancel₀ h2pi_ne, one_mul]

private lemma integrable_hubbard_stratonovich_joint {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlam : 4 * lam * quadFormMat Q⁻¹ ℓ ≤ 1) :
    Integrable
      (Function.uncurry fun (v : I → ℝ) (u : ℝ) ↦
        Real.exp (Real.sqrt (2 * lam) * dotProduct ℓ v * u -
          (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v))
      ((volume : Measure (I → ℝ)).prod (volume : Measure ℝ)) := by
  have hc6 : 0 < c_min / 6 := div_pos hc (by norm_num)
  have hdom1 : Integrable (fun v : I → ℝ ↦ ∏ i : I, Real.exp (-(c_min / 6) * (v i) ^ 2))
      volume :=
    Integrable.fintype_prod
      (f := fun _ : I ↦ fun t : ℝ ↦ Real.exp (-(c_min / 6) * t ^ 2))
      (μ := fun _ : I ↦ volume)
      (fun _ ↦ integrable_exp_neg_mul_sq hc6)
  have hg1_int : Integrable (fun v : I → ℝ ↦ Real.exp (-(1 / 6 : ℝ) * quadFormMat Q v))
      volume := by
    refine hdom1.mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_quadFormMat Q))).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    have hsum : (∑ i : I, -(c_min / 6) * (v i) ^ 2) =
        -(1 / 6 : ℝ) * (c_min * ∑ i : I, (v i) ^ 2) := by
      rw [← Finset.mul_sum]; ring
    rw [hsum]
    exact Real.exp_le_exp.mpr (by linarith [hcoerc v])
  have hg2_int : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have hprod_dom := hg1_int.mul_prod hg2_int
  have hcont : Continuous (Function.uncurry fun (v : I → ℝ) (u : ℝ) ↦
      Real.exp (Real.sqrt (2 * lam) * dotProduct ℓ v * u -
        (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) := by
    have c_lin : Continuous (fun p : (I → ℝ) × ℝ ↦
        Real.sqrt (2 * lam) * dotProduct ℓ p.1 * p.2) :=
      (continuous_const.mul ((continuous_dotProduct_const ℓ).comp continuous_fst)).mul
        continuous_snd
    have c_u : Continuous (fun p : (I → ℝ) × ℝ ↦ (1 / 2 : ℝ) * p.2 ^ 2) :=
      continuous_const.mul (continuous_snd.pow 2)
    have c_v : Continuous (fun p : (I → ℝ) × ℝ ↦ (1 / 2 : ℝ) * quadFormMat Q p.1) :=
      continuous_const.mul ((continuous_quadFormMat Q).comp continuous_fst)
    exact Real.continuous_exp.comp ((c_lin.sub c_u).sub c_v)
  refine hprod_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  change ‖Real.exp (Real.sqrt (2 * lam) * dotProduct ℓ p.1 * p.2 -
      (1 / 2 : ℝ) * p.2 ^ 2 - (1 / 2 : ℝ) * quadFormMat Q p.1)‖ ≤
    Real.exp (-(1 / 6 : ℝ) * quadFormMat Q p.1) * Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  set q : ℝ := quadFormMat Q p.1
  set B : ℝ := Real.sqrt (2 * lam) * dotProduct ℓ p.1
  have hq_nn : 0 ≤ q :=
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoerc p.1)
  have hcs := dotProduct_sq_le_quadFormMat_inv_mul Q hQ hc hcoerc ℓ p.1
  have hB2 : B ^ 2 ≤ (1 / 2 : ℝ) * q := by
    have hBeq : B ^ 2 = 2 * lam * (dotProduct ℓ p.1) ^ 2 := by
      dsimp [B]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h1 : 2 * lam * (dotProduct ℓ p.1) ^ 2 ≤ 2 * lam * (quadFormMat Q⁻¹ ℓ * q) :=
      mul_le_mul_of_nonneg_left hcs (by linarith)
    have h2 : (4 * lam * quadFormMat Q⁻¹ ℓ) * q ≤ 1 * q :=
      mul_le_mul_of_nonneg_right hlam hq_nn
    linarith
  have hyoung_id : 4 * B ^ 2 - 6 * (B * p.2) + (9 / 4 : ℝ) * p.2 ^ 2 =
      (2 * B - (3 / 2 : ℝ) * p.2) ^ 2 := by ring
  have hyoung_nn : 0 ≤ (2 * B - (3 / 2 : ℝ) * p.2) ^ 2 := sq_nonneg _
  exact Real.exp_le_exp.mpr (by linarith [hB2, hyoung_id, hyoung_nn])

private lemma hubbard_stratonovich_inner_v_integral {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) {lam : ℝ} (hlam_nn : 0 ≤ lam) (u : ℝ) :
    (∫ v : I → ℝ,
        Real.exp (Real.sqrt (2 * lam) * dotProduct ℓ v * u -
          (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) =
      Real.exp ((-(1 / 2 : ℝ) + lam * quadFormMat Q⁻¹ ℓ) * u ^ 2) * multidimGaussZ Q := by
  set α : I → ℝ := (u * Real.sqrt (2 * lam)) • ℓ
  have hf_u : (fun v : I → ℝ ↦
      Real.exp (Real.sqrt (2 * lam) * dotProduct ℓ v * u -
        (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) =
      fun v : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
        Real.exp ((∑ i : I, α i * v i) - (1 / 2 : ℝ) * quadFormMat Q v) := by
    funext v
    have hdp : Real.sqrt (2 * lam) * dotProduct ℓ v * u = ∑ i : I, α i * v i := by
      unfold dotProduct
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [α, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdp, ← Real.exp_add]
    congr 1; ring
  rw [hf_u, integral_const_mul, (gaussian_multidim_mgf_eq Q hQ hc hcoerc α).1,
    ← mul_assoc, ← Real.exp_add]
  congr 1; congr 1
  have hq_smul : quadFormMat Q⁻¹ α = u ^ 2 * (2 * lam) * quadFormMat Q⁻¹ ℓ := by
    dsimp [α]
    rw [quadFormMat_smul_vec, mul_pow, Real.sq_sqrt (by linarith)]
  rw [hq_smul]; ring

/-- **Quadratic Linear-Functional MGF Ceiling (`gaussian_multidim_linear_sq_mgf_le_two`, `W = 0`):**
    For every symmetric coercive matrix `Q : Matrix I I ℝ`, linear functional `ℓ : I → ℝ`, and
    `0 ≤ lam` with `4 * lam * quadFormMat Q⁻¹ ℓ ≤ 1`,
      `∫ v, exp(lam * (dotProduct ℓ v)^2 - (1/2) * quadFormMat Q v) ≤ 2 * multidimGaussZ Q`. -/
theorem gaussian_multidim_linear_sq_mgf_le_two {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlam : 4 * lam * quadFormMat Q⁻¹ ℓ ≤ 1) :
    (∫ v : I → ℝ, Real.exp (lam * (dotProduct ℓ v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) ≤
      2 * multidimGaussZ Q := by
  have hZ_pos := multidimGaussZ_pos Q hQ hc hcoerc
  set f : (I → ℝ) → ℝ → ℝ := fun v u ↦
    Real.exp (Real.sqrt (2 * lam) * dotProduct ℓ v * u -
      (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)
  have hf_joint := integrable_hubbard_stratonovich_joint Q hQ hc hcoerc ℓ hlam_nn hlam
  have hlhs : (∫ v : I → ℝ,
      Real.exp (lam * (dotProduct ℓ v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ v : I → ℝ, ∫ u : ℝ, f v u := by
    rw [← integral_const_mul]
    congr 1
    funext v
    set b : ℝ := Real.sqrt (2 * lam) * dotProduct ℓ v
    have hf_split : (fun u : ℝ ↦ f v u) = fun u : ℝ ↦
        Real.exp (b * u - (1 / 2 : ℝ) * u ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
      funext u
      dsimp [f, b]
      rw [← Real.exp_add]
      congr 1; ring
    have hb_sq : (1 / 2 : ℝ) * b ^ 2 = lam * (dotProduct ℓ v) ^ 2 := by
      dsimp [b]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hf_split, integral_mul_const, ← mul_assoc, hubbard_stratonovich_one_dim b,
      hb_sq, ← Real.exp_add]
    congr 1; ring
  rw [hlhs, MeasureTheory.integral_integral_swap hf_joint]
  have hint_dom : Integrable
      (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2) * multidimGaussZ Q) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_const (multidimGaussZ Q)
  have hu_le : (∫ u : ℝ, ∫ v : I → ℝ, f v u) ≤
      ∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2) * multidimGaussZ Q := by
    refine integral_mono hf_joint.integral_prod_right hint_dom (fun u ↦ ?_)
    rw [hubbard_stratonovich_inner_v_integral Q hQ hc hcoerc ℓ hlam_nn u]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ_pos.le
    nlinarith [sq_nonneg u, hlam]
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hratio_le : (1 / Real.sqrt (2 * Real.pi)) *
      Real.sqrt (Real.pi / (1 / 4 : ℝ)) ≤ 2 := by
    have hsq_le : Real.pi / (1 / 4 : ℝ) ≤ (2 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two Real.pi_pos).le]
      linarith [Real.pi_pos]
    have hsqrt_le : Real.sqrt (Real.pi / (1 / 4 : ℝ)) ≤ 2 * Real.sqrt (2 * Real.pi) := by
      calc Real.sqrt (Real.pi / (1 / 4 : ℝ))
          ≤ Real.sqrt ((2 * Real.sqrt (2 * Real.pi)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 2 * Real.sqrt (2 * Real.pi) := Real.sqrt_sq (by positivity)
    calc (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 4 : ℝ))
        ≤ (1 / Real.sqrt (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (one_div_nonneg.mpr h2pi_pos.le)
      _ = 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) := by
          rw [one_div]; ring
      _ = 2 := by rw [inv_mul_cancel₀ h2pi_pos.ne', mul_one]
  calc (1 / Real.sqrt (2 * Real.pi)) * ∫ u : ℝ, ∫ v : I → ℝ, f v u
      ≤ (1 / Real.sqrt (2 * Real.pi)) *
          ∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2) * multidimGaussZ Q :=
        mul_le_mul_of_nonneg_left hu_le (one_div_nonneg.mpr h2pi_pos.le)
    _ = ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 4 : ℝ))) *
          multidimGaussZ Q := by
        rw [integral_mul_const, integral_gaussian (1 / 4 : ℝ), mul_assoc]
    _ ≤ 2 * multidimGaussZ Q := mul_le_mul_of_nonneg_right hratio_le hZ_pos.le

private lemma integrable_mul_gauss_of_poly_bound {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    {g : (I → ℝ) → ℝ} (hg_cont : Continuous g) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hg_le : ∀ v : I → ℝ, |g v| ≤ C * (1 + ∑ i : I, (v i) ^ 2) ^ k) :
    Integrable
      (fun v : I → ℝ ↦ g v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  set δ : ℝ := c_min / 4
  have hδ : 0 < δ := div_pos hc (by norm_num)
  have hdom_prod : Integrable (fun v : I → ℝ ↦ ∏ i : I, Real.exp (-δ * (v i) ^ 2)) volume :=
    Integrable.fintype_prod
      (f := fun _ : I ↦ fun t : ℝ ↦ Real.exp (-δ * t ^ 2))
      (μ := fun _ : I ↦ volume)
      (fun _ ↦ integrable_exp_neg_mul_sq hδ)
  set K : ℝ := C * ((Nat.factorial k : ℝ) / δ ^ k * Real.exp δ)
  have hcont : Continuous
      (fun v : I → ℝ ↦ g v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) :=
    hg_cont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat Q)))
  refine (hdom_prod.const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  set r : ℝ := ∑ i : I, (v i) ^ 2
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hδk_pos : 0 < δ ^ k := pow_pos hδ k
  have hpow_exp := Real.pow_div_factorial_le_exp (δ * (1 + r)) (by positivity) k
  have hpow_le : (1 + r) ^ k ≤
      ((Nat.factorial k : ℝ) / δ ^ k * Real.exp δ) * Real.exp (δ * r) := by
    have h1 : δ ^ k * (1 + r) ^ k ≤ Real.exp (δ * (1 + r)) * (Nat.factorial k : ℝ) := by
      rw [← mul_pow]
      exact (div_le_iff₀ hfac_pos).mp hpow_exp
    have h2 : (1 + r) ^ k ≤
        (Real.exp (δ + δ * r) * (Nat.factorial k : ℝ)) / δ ^ k := by
      rw [le_div_iff₀ hδk_pos]
      have hd : δ * (1 + r) = δ + δ * r := by ring
      rw [← hd, mul_comm]
      exact h1
    calc (1 + r) ^ k
        ≤ (Real.exp (δ + δ * r) * (Nat.factorial k : ℝ)) / δ ^ k := h2
      _ = ((Nat.factorial k : ℝ) / δ ^ k * Real.exp δ) * Real.exp (δ * r) := by
          rw [Real.exp_add]; ring
  have hq_exp : Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤ Real.exp (-(2 * δ) * r) := by
    refine Real.exp_le_exp.mpr ?_
    have hco := hcoerc v
    have hd : -(1 / 2 : ℝ) * (c_min * r) = -(2 * δ) * r := by dsimp [δ]; ring
    linarith
  have hprod_sum : K * ∏ i : I, Real.exp (-δ * (v i) ^ 2) = K * Real.exp (-δ * r) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  change ‖g v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)‖ ≤
    K * ∏ i : I, Real.exp (-δ * (v i) ^ 2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hprod_sum]
  calc |g v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
      ≤ (C * (1 + r) ^ k) * Real.exp (-(2 * δ) * r) :=
        mul_le_mul (hg_le v) hq_exp (Real.exp_pos _).le (by positivity)
    _ ≤ (C * (((Nat.factorial k : ℝ) / δ ^ k * Real.exp δ) * Real.exp (δ * r))) *
          Real.exp (-(2 * δ) * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC) (Real.exp_pos _).le
    _ = K * (Real.exp (δ * r) * Real.exp (-(2 * δ) * r)) := by dsimp [K]; ring
    _ = K * Real.exp (-δ * r) := by
        rw [← Real.exp_add]
        congr 2; ring

private lemma integrable_linear_even_moment_mul_gauss {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) (k : ℕ) :
    Integrable
      (fun v : I → ℝ ↦ ((dotProduct ℓ v) ^ 2) ^ k *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  set L2 : ℝ := ∑ i : I, (ℓ i) ^ 2
  have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine integrable_mul_gauss_of_poly_bound Q hc hcoerc
    (((continuous_dotProduct_const ℓ).pow 2).pow k) (pow_nonneg hL2_nn k) k (fun v ↦ ?_)
  rw [abs_of_nonneg (pow_nonneg (sq_nonneg _) k), ← mul_pow]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
  calc (dotProduct ℓ v) ^ 2
      ≤ L2 * ∑ i : I, (v i) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ℓ v
    _ ≤ L2 * (1 + ∑ i : I, (v i) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hL2_nn

private lemma integrable_linear_sq_mgf_le_quarter {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlam : 4 * lam * quadFormMat Q⁻¹ ℓ ≤ 1) :
    Integrable
      (fun v : I → ℝ ↦
        Real.exp (lam * (dotProduct ℓ v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  have hc4 : 0 < c_min / 4 := div_pos hc (by norm_num)
  have hdom4 : Integrable (fun v : I → ℝ ↦ ∏ i : I, Real.exp (-(c_min / 4) * (v i) ^ 2))
      volume :=
    Integrable.fintype_prod
      (f := fun _ : I ↦ fun t : ℝ ↦ Real.exp (-(c_min / 4) * t ^ 2))
      (μ := fun _ : I ↦ volume)
      (fun _ ↦ integrable_exp_neg_mul_sq hc4)
  have hcont_mgf : Continuous (fun v : I → ℝ ↦
      Real.exp (lam * (dotProduct ℓ v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_dotProduct_const ℓ).pow 2)).sub
        (continuous_const.mul (continuous_quadFormMat Q)))
  refine hdom4.mono' hcont_mgf.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  have hq_nn : 0 ≤ quadFormMat Q v :=
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoerc v)
  have hcs := dotProduct_sq_le_quadFormMat_inv_mul Q hQ hc hcoerc ℓ v
  have h1 : lam * (dotProduct ℓ v) ^ 2 ≤ lam * (quadFormMat Q⁻¹ ℓ * quadFormMat Q v) :=
    mul_le_mul_of_nonneg_left hcs hlam_nn
  have h2 : (4 * lam * quadFormMat Q⁻¹ ℓ) * quadFormMat Q v ≤ 1 * quadFormMat Q v :=
    mul_le_mul_of_nonneg_right hlam hq_nn
  have hsum : (∑ i : I, -(c_min / 4) * (v i) ^ 2) =
      -(1 / 4 : ℝ) * (c_min * ∑ i : I, (v i) ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hsum]
  exact Real.exp_le_exp.mpr (by linarith [hcoerc v, h1, h2])

/-- **Linear-`k!` Even Moment Bound for a Gaussian Linear Functional
    (`gaussian_multidim_linear_even_moment_le`, `W = 0`):**
    For every symmetric coercive matrix `Q : Matrix I I ℝ`, vector `ℓ : I → ℝ`, and `k : ℕ`,
      `∫ v, ((dotProduct ℓ v)^2)^k * exp(-(1/2) * quadFormMat Q v)`
        `≤ 2 * (4 * quadFormMat Q⁻¹ ℓ)^k * k! * multidimGaussZ Q`. -/
theorem gaussian_multidim_linear_even_moment_le {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) (k : ℕ) :
    (∫ v : I → ℝ, ((dotProduct ℓ v) ^ 2) ^ k *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤
      2 * (4 * quadFormMat Q⁻¹ ℓ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q := by
  have hZ_pos := multidimGaussZ_pos Q hQ hc hcoerc
  obtain ⟨hs_nn, -, hs0_imp⟩ := quadFormMat_inv_bounds_and_zero Q hQ hc hcoerc ℓ
  set s : ℝ := quadFormMat Q⁻¹ ℓ
  by_cases hs0 : s = 0
  · have hℓ0 : ℓ = 0 := hs0_imp hs0
    rcases k with _ | k'
    · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
      change multidimGaussZ Q ≤ 2 * multidimGaussZ Q
      linarith
    · have hzero : (fun v : I → ℝ ↦ ((dotProduct ℓ v) ^ 2) ^ (k' + 1) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) = fun _ ↦ 0 := by
        funext v
        rw [hℓ0, zero_dotProduct, sq, zero_mul, zero_pow (Nat.succ_ne_zero k'), zero_mul]
      rw [hzero, integral_zero]
      positivity
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    set lam : ℝ := 1 / (4 * s)
    have hlam_nn : 0 ≤ lam := by positivity
    have h4lam_eq : 4 * lam * s = 1 := by
      dsimp [lam]; field_simp [hs_pos.ne']
    have hint_rhs :=
      (integrable_linear_sq_mgf_le_quarter Q hQ hc hcoerc ℓ hlam_nn h4lam_eq.le).const_mul
        ((4 * s) ^ k * (Nat.factorial k : ℝ))
    have hmono : (∫ v : I → ℝ, ((dotProduct ℓ v) ^ 2) ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤
        ∫ v : I → ℝ, (4 * s) ^ k * (Nat.factorial k : ℝ) *
          Real.exp (lam * (dotProduct ℓ v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v) := by
      refine integral_mono (integrable_linear_even_moment_mul_gauss Q hc hcoerc ℓ k)
        hint_rhs (fun v ↦ ?_)
      set y : ℝ := (dotProduct ℓ v) ^ 2
      have hy_nn : 0 ≤ y := sq_nonneg _
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hexp := (div_le_iff₀ hfac_pos).mp
        (Real.pow_div_factorial_le_exp (lam * y) (mul_nonneg hlam_nn hy_nn) k)
      have hy_id : y = (4 * s) * (lam * y) := by
        dsimp [lam]; field_simp [hs_pos.ne']
      have hyk_le : y ^ k ≤ (4 * s) ^ k * (Nat.factorial k : ℝ) * Real.exp (lam * y) := by
        calc y ^ k = (4 * s) ^ k * (lam * y) ^ k := by conv_lhs => rw [hy_id, mul_pow]
          _ ≤ (4 * s) ^ k * (Real.exp (lam * y) * (Nat.factorial k : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (4 * s) ^ k * (Nat.factorial k : ℝ) * Real.exp (lam * y) := by ring
      calc y ^ k * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
          ≤ ((4 * s) ^ k * (Nat.factorial k : ℝ) * Real.exp (lam * y)) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
            mul_le_mul_of_nonneg_right hyk_le (Real.exp_pos _).le
        _ = (4 * s) ^ k * (Nat.factorial k : ℝ) *
              Real.exp (lam * y - (1 / 2 : ℝ) * quadFormMat Q v) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hmgf := gaussian_multidim_linear_sq_mgf_le_two Q hQ hc hcoerc ℓ hlam_nn h4lam_eq.le
    rw [integral_const_mul] at hmono
    calc (∫ v : I → ℝ, ((dotProduct ℓ v) ^ 2) ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
        ≤ (4 * s) ^ k * (Nat.factorial k : ℝ) *
            ∫ v : I → ℝ,
              Real.exp (lam * (dotProduct ℓ v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v) := hmono
      _ ≤ (4 * s) ^ k * (Nat.factorial k : ℝ) * (2 * multidimGaussZ Q) :=
          mul_le_mul_of_nonneg_left hmgf (by positivity)
      _ = 2 * (4 * s) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q := by ring

private lemma chebyshev_weighted_step {ι : Type*} (t : Finset ι) {s x : ι → ℝ}
    (hs : ∀ i ∈ t, 0 ≤ s i) (hx : ∀ i ∈ t, 0 ≤ x i) (m : ℕ) :
    (∑ i ∈ t, s i * x i) * (∑ j ∈ t, s j * (x j) ^ m) ≤
      (∑ i ∈ t, s i) * (∑ j ∈ t, s j * (x j) ^ (m + 1)) := by
  have hnn : 0 ≤ ∑ i ∈ t, ∑ j ∈ t,
      s i * s j * (x i - x j) * ((x i) ^ m - (x j) ^ m) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hsi := hs i hi
    have hsj := hs j hj
    rcases le_total (x j) (x i) with hji | hij
    · have hp : (x j) ^ m ≤ (x i) ^ m := pow_le_pow_left₀ (hx j hj) hji m
      exact mul_nonneg (mul_nonneg (mul_nonneg hsi hsj) (sub_nonneg.mpr hji))
        (sub_nonneg.mpr hp)
    · have hp : (x i) ^ m ≤ (x j) ^ m := pow_le_pow_left₀ (hx i hi) hij m
      have hflip : s i * s j * (x i - x j) * ((x i) ^ m - (x j) ^ m) =
          s i * s j * (x j - x i) * ((x j) ^ m - (x i) ^ m) := by ring
      rw [hflip]
      exact mul_nonneg (mul_nonneg (mul_nonneg hsi hsj) (sub_nonneg.mpr hij))
        (sub_nonneg.mpr hp)
  have hexpand : (∑ i ∈ t, ∑ j ∈ t,
      s i * s j * (x i - x j) * ((x i) ^ m - (x j) ^ m)) =
      2 * ((∑ i ∈ t, s i) * (∑ j ∈ t, s j * (x j) ^ (m + 1)) -
        (∑ i ∈ t, s i * x i) * (∑ j ∈ t, s j * (x j) ^ m)) := by
    have hterm : ∀ i j : ι,
        s i * s j * (x i - x j) * ((x i) ^ m - (x j) ^ m) =
          (s i * (x i) ^ (m + 1)) * s j + s i * (s j * (x j) ^ (m + 1)) -
            (s i * x i) * (s j * (x j) ^ m) - (s i * (x i) ^ m) * (s j * x j) := by
      intro i j; rw [pow_succ]; ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma weighted_sum_pow_le_sum_pow {ι : Type*} (t : Finset ι) {s x : ι → ℝ}
    (hs : ∀ i ∈ t, 0 ≤ s i) (hx : ∀ i ∈ t, 0 ≤ x i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ t, s i * x i) ^ k ≤
      (∑ i ∈ t, s i) ^ (k - 1) * ∑ i ∈ t, s i * (x i) ^ k := by
  have hall : ∀ n : ℕ, (∑ i ∈ t, s i * x i) ^ (n + 1) ≤
      (∑ i ∈ t, s i) ^ n * ∑ i ∈ t, s i * (x i) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hS_nn : 0 ≤ ∑ i ∈ t, s i := Finset.sum_nonneg hs
      have hSX_nn : 0 ≤ ∑ i ∈ t, s i * x i :=
        Finset.sum_nonneg fun i hi ↦ mul_nonneg (hs i hi) (hx i hi)
      have hcheb := chebyshev_weighted_step t hs hx (n + 1)
      calc (∑ i ∈ t, s i * x i) ^ (n + 2)
          = (∑ i ∈ t, s i * x i) * (∑ i ∈ t, s i * x i) ^ (n + 1) := pow_succ' _ (n + 1)
        _ ≤ (∑ i ∈ t, s i * x i) *
              ((∑ i ∈ t, s i) ^ n * ∑ i ∈ t, s i * (x i) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left ih hSX_nn
        _ = (∑ i ∈ t, s i) ^ n *
              ((∑ i ∈ t, s i * x i) * ∑ i ∈ t, s i * (x i) ^ (n + 1)) := by ring
        _ ≤ (∑ i ∈ t, s i) ^ n *
              ((∑ i ∈ t, s i) * ∑ i ∈ t, s i * (x i) ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left hcheb (pow_nonneg hS_nn n)
        _ = (∑ i ∈ t, s i) ^ (n + 1) * ∑ i ∈ t, s i * (x i) ^ (n + 2) := by
            rw [pow_succ]; ring
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simpa [hk_eq] using hall (k - 1)

private lemma abs_sub_pow_le_two_pow_mul_add {a b : ℝ} (k : ℕ) :
    |a - b| ^ k ≤ (2 : ℝ) ^ k * (|a| ^ k + |b| ^ k) := by
  set m : ℝ := max |a| |b|
  have hab : |a - b| ≤ 2 * m := by
    have h1 := abs_sub a b
    have ha : |a| ≤ m := le_max_left _ _
    have hb : |b| ≤ m := le_max_right _ _
    linarith
  have hpow : |a - b| ^ k ≤ (2 : ℝ) ^ k * m ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hab k
  have hm_le : m ^ k ≤ |a| ^ k + |b| ^ k := by
    dsimp only [m]
    rcases max_choice |a| |b| with hma | hmb
    · rw [hma]
      linarith [pow_nonneg (abs_nonneg b) k]
    · rw [hmb]
      linarith [pow_nonneg (abs_nonneg a) k]
  exact hpow.trans (mul_le_mul_of_nonneg_left hm_le (by positivity))

private lemma integrable_quadSum_pow_mul_gauss {I : Type*} [Fintype I] {M : ℕ}
    (Q : Matrix I I ℝ) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin M → I → ℝ) (k : ℕ) :
    Integrable (fun v : I → ℝ ↦
      (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  set C_raw : ℝ := ∑ m : Fin M, ∑ i : I, (ℓ m i) ^ 2
  have hCr : 0 ≤ C_raw :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine integrable_mul_gauss_of_poly_bound Q hc hcoerc
    ((continuous_finsetSum _ fun m _ ↦ (continuous_dotProduct_const (ℓ m)).pow 2).pow k)
    (pow_nonneg hCr k) k (fun v ↦ ?_)
  have hq_nn : 0 ≤ ∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_of_nonneg (pow_nonneg hq_nn k), ← mul_pow]
  refine pow_le_pow_left₀ hq_nn ?_ k
  calc (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2)
      ≤ ∑ m : Fin M, (∑ i : I, (ℓ m i) ^ 2) * (1 + ∑ i : I, (v i) ^ 2) :=
        Finset.sum_le_sum fun m _ ↦
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ℓ m) v).trans
            (mul_le_mul_of_nonneg_left (by linarith)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = C_raw * (1 + ∑ i : I, (v i) ^ 2) := (Finset.sum_mul _ _ _).symm

private lemma integrable_quadSum_centred_pow_mul_gauss {I : Type*} [Fintype I] {M : ℕ}
    (Q : Matrix I I ℝ) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin M → I → ℝ) (μ_Q : ℝ) (k : ℕ) :
    Integrable (fun v : I → ℝ ↦
      |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  set C_poly : ℝ := (∑ m : Fin M, ∑ i : I, (ℓ m i) ^ 2) + |μ_Q|
  have hC_nn : 0 ≤ C_poly :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (abs_nonneg _)
  have hcont_abs : Continuous (fun v : I → ℝ ↦
      |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k) :=
    (continuous_abs.comp
      ((continuous_finsetSum _ fun m _ ↦ (continuous_dotProduct_const (ℓ m)).pow 2).sub
        continuous_const)).pow k
  refine integrable_mul_gauss_of_poly_bound Q hc hcoerc hcont_abs
    (pow_nonneg hC_nn k) k (fun v ↦ ?_)
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) k), ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  have hq_nn : 0 ≤ ∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq_le : (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ≤
      (∑ m : Fin M, ∑ i : I, (ℓ m i) ^ 2) * (1 + ∑ i : I, (v i) ^ 2) := by
    calc (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2)
        ≤ ∑ m : Fin M, (∑ i : I, (ℓ m i) ^ 2) * (1 + ∑ i : I, (v i) ^ 2) :=
          Finset.sum_le_sum fun m _ ↦
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ℓ m) v).trans
              (mul_le_mul_of_nonneg_left (by linarith)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (∑ m : Fin M, ∑ i : I, (ℓ m i) ^ 2) * (1 + ∑ i : I, (v i) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
  have h1r : 1 ≤ 1 + ∑ i : I, (v i) ^ 2 :=
    by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)]
  have hμ_le : |μ_Q| ≤ |μ_Q| * (1 + ∑ i : I, (v i) ^ 2) :=
    le_mul_of_one_le_right (abs_nonneg μ_Q) h1r
  calc |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q|
      ≤ |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2)| + |μ_Q| := abs_sub _ _
    _ = (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) + |μ_Q| := by rw [abs_of_nonneg hq_nn]
    _ ≤ C_poly * (1 + ∑ i : I, (v i) ^ 2) := by dsimp [C_poly]; linarith [hq_le, hμ_le]

/-- **Raw `k`-th Moment Bound for Multi-Channel Quadratic Sums
    (`gaussian_multidim_quadSum_raw_moment_le`, `W = 0`):**
    For `ℓ : Fin M → I → ℝ`, let `Q_sum v = ∑ m, (dotProduct (ℓ m) v)^2` and
    `S = ∑ m, quadFormMat Q⁻¹ (ℓ m)`. For every `k : ℕ`,
      `∫ v, (Q_sum v)^k * exp(-(1/2) * quadFormMat Q v) ≤ 2 * (4 * S)^k * k! * multidimGaussZ Q`. -/
theorem gaussian_multidim_quadSum_raw_moment_le
    {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin M → I → ℝ) (k : ℕ) :
    (∫ v : I → ℝ,
        (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤
      2 * (4 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ^ k *
        (Nat.factorial k : ℝ) * multidimGaussZ Q := by
  have hZ_pos := multidimGaussZ_pos Q hQ hc hcoerc
  set s : Fin M → ℝ := fun m ↦ quadFormMat Q⁻¹ (ℓ m)
  set S : ℝ := ∑ m : Fin M, s m
  have hs_nn : ∀ m : Fin M, 0 ≤ s m :=
    fun m ↦ (quadFormMat_inv_bounds_and_zero Q hQ hc hcoerc (ℓ m)).1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ hs_nn m
  rcases k with _ | n
  · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    change multidimGaussZ Q ≤ 2 * multidimGaussZ Q
    linarith
  · set k := n + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
    have hint_lhs := integrable_quadSum_pow_mul_gauss Q hc hcoerc ℓ k
    have hint_term : ∀ m : Fin M, Integrable (fun v : I → ℝ ↦
        (s m / (s m) ^ k) * (((dotProduct (ℓ m) v) ^ 2) ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) volume :=
      fun m ↦ (integrable_linear_even_moment_mul_gauss Q hc hcoerc (ℓ m) k).const_mul _
    have hpt : ∀ v : I → ℝ,
        (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
          S ^ (k - 1) * ∑ m : Fin M,
            (s m / (s m) ^ k) * (((dotProduct (ℓ m) v) ^ 2) ^ k *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      intro v
      set x : Fin M → ℝ := fun m ↦ (dotProduct (ℓ m) v) ^ 2 / s m
      have hrecon : ∀ m : Fin M, (dotProduct (ℓ m) v) ^ 2 = s m * x m := by
        intro m
        by_cases h0 : s m = 0
        · have hℓ0 := (quadFormMat_inv_bounds_and_zero Q hQ hc hcoerc (ℓ m)).2.2 h0
          rw [hℓ0, zero_dotProduct, h0, sq, zero_mul, zero_mul]
        · exact (mul_div_cancel₀ _ h0).symm
      have hjens := weighted_sum_pow_le_sum_pow Finset.univ (s := s) (x := x)
        (fun m _ ↦ hs_nn m) (fun m _ ↦ div_nonneg (sq_nonneg _) (hs_nn m)) hk
      have hlhs_eq : (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) = ∑ m : Fin M, s m * x m :=
        Finset.sum_congr rfl fun m _ ↦ hrecon m
      have hrhs_eq : (S ^ (k - 1) * ∑ m : Fin M, s m * (x m) ^ k) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) =
          S ^ (k - 1) * ∑ m : Fin M,
            (s m / (s m) ^ k) * (((dotProduct (ℓ m) v) ^ 2) ^ k *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [x]
        rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hlhs_eq, ← hrhs_eq]
      exact mul_le_mul_of_nonneg_right hjens (Real.exp_pos _).le
    have hmono := integral_mono hint_lhs
      ((integrable_finsetSum Finset.univ fun m _ ↦ hint_term m).const_mul (S ^ (k - 1))) hpt
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_term m] at hmono
    have hterm_le : ∀ m : Fin M,
        (∫ v : I → ℝ, (s m / (s m) ^ k) * (((dotProduct (ℓ m) v) ^ 2) ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) ≤
          s m * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
      intro m
      rw [integral_const_mul]
      by_cases h0 : s m = 0
      · rw [h0, zero_div, zero_mul, zero_mul]
      · have hm_le := gaussian_multidim_linear_even_moment_le Q hQ hc hcoerc (ℓ m) k
        calc (s m / (s m) ^ k) * ∫ v : I → ℝ, ((dotProduct (ℓ m) v) ^ 2) ^ k *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
            ≤ (s m / (s m) ^ k) *
                (2 * (4 * s m) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) :=
              mul_le_mul_of_nonneg_left hm_le (div_nonneg (hs_nn m) (pow_nonneg (hs_nn m) k))
          _ = ((s m / (s m) ^ k) * (s m) ^ k) *
                (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
              rw [mul_pow]; ring
          _ = s m * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
              rw [div_mul_cancel₀ (s m) (pow_ne_zero k h0)]
    have hsum_le : (∑ m : Fin M, ∫ v : I → ℝ,
          (s m / (s m) ^ k) * (((dotProduct (ℓ m) v) ^ 2) ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) ≤
        S * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
      have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm_le m
      rwa [← Finset.sum_mul] at h1
    have hSk : S ^ (k - 1) * S = S ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    calc (∫ v : I → ℝ, (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
        ≤ S ^ (k - 1) * (S * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hS_nn (k - 1)))
      _ = (S ^ (k - 1) * S) * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
          ring
      _ = 2 * (4 * S) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q := by
          rw [hSk, mul_pow]; ring

/-- **Centered Multi-Channel Quadratic-Sum Linear-`k!` Moment Bound
    (`gaussian_multidim_quadSum_centred_moment_linear_factorial`, `W = 0`):**
    For `ℓ : Fin M → I → ℝ`, let `Q_sum v = ∑ m, (dotProduct (ℓ m) v)^2` and
    `S = ∑ m, quadFormMat Q⁻¹ (ℓ m)`. For every `k : ℕ` and every scalar `μ_Q : ℝ` with
    `|μ_Q| ≤ S`, the normalized `k`-th absolute centered moment satisfies
      `(∫ v, |Q_sum v - μ_Q|^k * exp(-(1/2) * quadFormMat Q v)) / multidimGaussZ Q`
        `≤ (48 * S)^k * k!`. -/
theorem gaussian_multidim_quadSum_centred_moment_linear_factorial
    {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin M → I → ℝ) {μ_Q : ℝ}
    (hμ : |μ_Q| ≤ ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) (k : ℕ) :
    (∫ v : I → ℝ,
        |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q ≤
      (48 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ^ k * (Nat.factorial k : ℝ) := by
  obtain ⟨-, hint_w, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hZ_pos := multidimGaussZ_pos Q hQ hc hcoerc
  set S : ℝ := ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)
  have hS_nn : 0 ≤ S := le_trans (abs_nonneg μ_Q) hμ
  rcases k with _ | n
  · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    change multidimGaussZ Q / multidimGaussZ Q ≤ 1
    rw [div_self hZ_pos.ne']
  · set k := n + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
    have hint_lhs := integrable_quadSum_centred_pow_mul_gauss Q hc hcoerc ℓ μ_Q k
    have hint_raw := integrable_quadSum_pow_mul_gauss Q hc hcoerc ℓ k
    have hsplit : (∫ v : I → ℝ,
          |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤
        (2 : ℝ) ^ k * ((∫ v : I → ℝ,
            (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) +
          S ^ k * multidimGaussZ Q) := by
      have hint_sum : Integrable (fun v : I → ℝ ↦
          (∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) +
          S ^ k * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume :=
        hint_raw.add (hint_w.const_mul (S ^ k))
      have hmono := integral_mono hint_lhs (hint_sum.const_mul ((2 : ℝ) ^ k))
        (fun v ↦ ?_)
      · rw [integral_const_mul, integral_add hint_raw (hint_w.const_mul (S ^ k)),
          integral_const_mul] at hmono
        exact hmono
      · have hq_nn : 0 ≤ ∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have habs := abs_sub_pow_le_two_pow_mul_add
          (a := ∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) (b := μ_Q) k
        rw [abs_of_nonneg hq_nn] at habs
        have hμk : |μ_Q| ^ k ≤ S ^ k := pow_le_pow_left₀ (abs_nonneg μ_Q) hμ k
        calc |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
            ≤ ((2 : ℝ) ^ k * ((∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k + S ^ k)) *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
              mul_le_mul_of_nonneg_right (habs.trans
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (Real.exp_pos _).le
          _ = (2 : ℝ) ^ k * ((∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) ^ k *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) +
              S ^ k * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by ring
    have hraw := gaussian_multidim_quadSum_raw_moment_le Q hQ hc hcoerc ℓ k
    have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos k)
    have hcoeff : (2 : ℝ) ^ k * (2 * (4 : ℝ) ^ k + 1) ≤ (48 : ℝ) ^ k := by
      have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ k := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
          _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      calc (2 : ℝ) ^ k * (2 * (4 : ℝ) ^ k + 1)
          ≤ (2 : ℝ) ^ k * (3 * (4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (2 : ℝ) ^ k * ((3 : ℝ) ^ k * (4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h3_le (by positivity)) (by positivity)
        _ = (24 : ℝ) ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
        _ ≤ (48 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    rw [div_le_iff₀ hZ_pos]
    calc (∫ v : I → ℝ, |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
        ≤ (2 : ℝ) ^ k * (2 * (4 * S) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q +
            S ^ k * multidimGaussZ Q) :=
          hsplit.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ (2 : ℝ) ^ k * (2 * (4 * S) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q +
            S ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
          have hSkZ : S ^ k * multidimGaussZ Q ≤
              S ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q := by
            have h1 : S ^ k * 1 ≤ S ^ k * (Nat.factorial k : ℝ) :=
              mul_le_mul_of_nonneg_left hfac_ge1 (pow_nonneg hS_nn k)
            exact mul_le_mul_of_nonneg_right (by simpa using h1) hZ_pos.le
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ k * (2 * (4 : ℝ) ^ k + 1)) *
            (S ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) := by
          rw [mul_pow]; ring
      _ ≤ (48 : ℝ) ^ k * (S ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (48 * S) ^ k * (Nat.factorial k : ℝ) * multidimGaussZ Q := by
          rw [mul_pow]; ring


/-- **UCOL2g (`gaussian_quadSum_multipole_moment_linear_factorial`, `W = 0`):**
    Multipole `R^{-4k}` Hanson–Wright weld: whenever `0 ≤ S₀`,
    `∑ m, quadFormMat Q⁻¹ (ℓ m) ≤ S₀ * ((R : ℝ)⁻¹) ^ 4`, and `|μ_Q| ≤ ∑ m, quadFormMat Q⁻¹ (ℓ m)`,
    the normalized centered `k`-th Gaussian moment of `∑ m, (dotProduct (ℓ m) v)^2` is bounded by
    `(48 * S₀) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k)`. -/
theorem gaussian_quadSum_multipole_moment_linear_factorial
    {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin M → I → ℝ) {μ_Q S₀ : ℝ} (R : ℕ) (hS₀ : 0 ≤ S₀)
    (hS_le : (∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ≤ S₀ * ((R : ℝ)⁻¹) ^ 4)
    (hμ : |μ_Q| ≤ ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) (k : ℕ) :
    (∫ v : I → ℝ,
        |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q ≤
      (48 * S₀) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
  have hbase := gaussian_multidim_quadSum_centred_moment_linear_factorial Q hQ hc hcoerc ℓ hμ k
  have hS_nn : 0 ≤ ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m) := (abs_nonneg μ_Q).trans hμ
  have hR_nn : 0 ≤ ((R : ℝ)⁻¹) ^ 4 := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) 4
  have h48S_nn : 0 ≤ 48 * S₀ := mul_nonneg (by norm_num) hS₀
  have h48_le : 48 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m) ≤ 48 * S₀ * ((R : ℝ)⁻¹) ^ 4 := by
    nlinarith [hS_le, h48S_nn, hR_nn]
  have hpow : (48 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ^ k ≤
      (48 * S₀) ^ k * ((R : ℝ)⁻¹) ^ (4 * k) := by
    calc (48 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ^ k
        ≤ (48 * S₀ * ((R : ℝ)⁻¹) ^ 4) ^ k := pow_le_pow_left₀ (by positivity) h48_le k
      _ = (48 * S₀) ^ k * (((R : ℝ)⁻¹) ^ 4) ^ k := mul_pow _ _ k
      _ = (48 * S₀) ^ k * ((R : ℝ)⁻¹) ^ (4 * k) := by rw [← pow_mul]
  calc (∫ v : I → ℝ,
          |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q
      ≤ (48 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ^ k * (Nat.factorial k : ℝ) := hbase
    _ ≤ ((48 * S₀) ^ k * ((R : ℝ)⁻¹) ^ (4 * k)) * (Nat.factorial k : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ = (48 * S₀) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by ring

/-!
## Part C: UV-Horizon Off-Diagonal Shell Clamping & Linear-`k!` to `(k!)^2` Bridge
-/

/-- **Linear-`k!` to `(k!)^2` Shell Growth Bridge (`hoffB_linear_factorial_implies_sq_factorial`):**
    Because `1 ≤ k!` for every `k : ℕ`, any off-diagonal shell bound with linear factorial growth
    `C₀ ^ k * k! * (1 + δ ^ (-(4 * k + 3)))` (`0 ≤ C₀`, `0 < δ`) immediately implies the `RS3b`
    `(k!)^2` shell bound with the identical constant `C₀`. -/
theorem hoffB_linear_factorial_implies_sq_factorial
    {X C₀ δ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (k : ℕ)
    (hlin : X ≤ C₀ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :
    X ≤ C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hfac_sq : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
    calc (Nat.factorial k : ℝ) = (Nat.factorial k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) :=
          mul_le_mul_of_nonneg_left hfac_ge1 (by linarith)
      _ = (Nat.factorial k : ℝ) ^ 2 := (sq _).symm
  have hsh_nn : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) :=
    add_nonneg zero_le_one (zpow_nonneg hδ.le _)
  exact hlin.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfac_sq (pow_nonneg hC₀ k)) hsh_nn)

private lemma one_add_pow_le_pow_one_add {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : 1 ≤ k) :
    1 + A ^ k ≤ (1 + A) ^ k := by
  have hall : ∀ n : ℕ, 1 + A ^ (n + 1) ≤ (1 + A) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc 1 + A ^ (n + 2)
          ≤ 1 + A + A ^ (n + 1) + A ^ (n + 1) * A := by
            rw [pow_succ]
            linarith [pow_nonneg hA (n + 1)]
        _ = (1 + A ^ (n + 1)) * (1 + A) := by ring
        _ ≤ (1 + A) ^ (n + 1) * (1 + A) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + A) ^ (n + 2) := (pow_succ (1 + A) (n + 1)).symm
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simpa [hk_eq] using hall (k - 1)

private lemma uv_horizon_shell_factor_le {δ_uv : ℝ} (hδ_uv : 0 < δ_uv) (hδ_le1 : δ_uv ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    1 + δ_uv ^ (-(4 * (k : ℤ) + 3)) ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k := by
  have hu_ge1 : 1 ≤ δ_uv⁻¹ := by
    have hmul : 1 * δ_uv ≤ δ_uv⁻¹ * δ_uv := by
      rw [one_mul, inv_mul_cancel₀ hδ_uv.ne']
      exact hδ_le1
    exact le_of_mul_le_mul_right hmul hδ_uv
  have hz1 : δ_uv ^ (-(4 * (k : ℤ) + 3)) = (δ_uv⁻¹) ^ (4 * k + 3) := by
    have hexp : -(4 * (k : ℤ) + 3) = -((4 * k + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  have hz7 : δ_uv ^ (-7 : ℤ) = (δ_uv⁻¹) ^ 7 := by
    have hexp : (-7 : ℤ) = -((7 : ℕ) : ℤ) := by norm_num
    rw [hexp, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  have hpow_le : (δ_uv⁻¹) ^ (4 * k + 3) ≤ ((δ_uv⁻¹) ^ 7) ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hu_ge1 (by omega)
  rw [hz1, hz7]
  calc 1 + (δ_uv⁻¹) ^ (4 * k + 3)
      ≤ 1 + ((δ_uv⁻¹) ^ 7) ^ k := by linarith
    _ ≤ (1 + (δ_uv⁻¹) ^ 7) ^ k :=
        one_add_pow_le_pow_one_add (pow_nonneg (inv_nonneg.mpr hδ_uv.le) 7) hk

/-- **General UV-Horizon Off-Diagonal Shell Clamping (`shell_bound_all_delta_of_uv_horizon`):**
    Given `0 < δ_uv ≤ 1` and `1 ≤ C₁`, if a correlation sequence `F m k` satisfies `|F m 0 y| ≤ 1`
    eventually and satisfies the linear-`k!` shell bound on `0 < δ ≤ δ_uv` for all `1 ≤ k`, then
    with `C₀ := C₁ * (1 + δ_uv ^ (-7 : ℤ))` we have `1 ≤ C₀` and the identical linear-`k!` shell
    bound holds across **all** `k : ℕ` and **all** unrestricted `0 < δ`. -/
theorem shell_bound_all_delta_of_uv_horizon
    {F : (m : ℕ) → (k : ℕ) → SpacetimeN k → ℝ}
    {R_box : ℕ → ℝ} {δ_uv C₁ : ℝ}
    (hδ_uv : 0 < δ_uv) (hδ_le1 : δ_uv ≤ 1) (hC₁ : 1 ≤ C₁)
    (h0 : ∀ᶠ m : ℕ in atTop, ∀ y : SpacetimeN 0, |F m 0 y| ≤ 1)
    (huv : ∀ (k : ℕ), 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_uv →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ, y ∈ ballN k (R_box m) →
        |F m k y| ≤ C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :
    1 ≤ C₁ * (1 + δ_uv ^ (-7 : ℤ)) ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ, y ∈ ballN k (R_box m) →
        |F m k y| ≤
          (C₁ * (1 + δ_uv ^ (-7 : ℤ))) ^ k * (Nat.factorial k : ℝ) *
            (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  set C₀ : ℝ := C₁ * (1 + δ_uv ^ (-7 : ℤ))
  have hz7_nn : 0 ≤ δ_uv ^ (-7 : ℤ) := zpow_nonneg hδ_uv.le (-7)
  have hC₁_le_C₀ : C₁ ≤ C₀ := by
    dsimp [C₀]
    nlinarith
  refine ⟨by linarith, fun k δ hδ ↦ ?_⟩
  have hsh_ge1 : 1 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) :=
    le_add_of_nonneg_right (zpow_nonneg hδ.le _)
  rcases k with _ | n
  · filter_upwards [h0] with m hm y _ _
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
    exact (hm y).trans hsh_ge1
  · set k := n + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
    by_cases hle : δ ≤ δ_uv
    · filter_upwards [huv k hk hδ hle] with m hm y hy_sh hy_bl
      have hCk : C₁ ^ k ≤ C₀ ^ k := pow_le_pow_left₀ (by linarith) hC₁_le_C₀ k
      have hfac_nn : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
      have hsh_nn : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by linarith
      exact (hm y hy_sh hy_bl).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCk hfac_nn) hsh_nn)
    · have hgt : δ_uv ≤ δ := le_of_not_ge hle
      filter_upwards [huv k hk hδ_uv le_rfl] with m hm y hy_sh hy_bl
      have hy_uv : y ∈ offDiagShell4D k δ_uv := by
        intro i j hij
        exact (pow_le_pow_left₀ hδ_uv.le hgt 2).trans (hy_sh i j hij)
      have hbase := hm y hy_uv hy_bl
      have huv_fac := uv_horizon_shell_factor_le hδ_uv hδ_le1 hk
      have hfac_nn : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
      calc |F m k y|
          ≤ C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ_uv ^ (-(4 * (k : ℤ) + 3))) := hbase
        _ ≤ C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ_uv ^ (-7 : ℤ)) ^ k :=
            mul_le_mul_of_nonneg_left huv_fac (mul_nonneg (pow_nonneg (by linarith) k) hfac_nn)
        _ = C₀ ^ k * (Nat.factorial k : ℝ) * 1 := by dsimp [C₀]; rw [mul_pow]; ring
        _ ≤ C₀ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
            mul_le_mul_of_nonneg_left hsh_ge1
              (mul_nonneg (pow_nonneg (by linarith) k) hfac_nn)

/-- **Lattice `siteCorr` UV-Horizon Off-Diagonal Shell Clamping
    (`hoffB_all_delta_of_uv_horizon`):**
    Direct instantiation of `shell_bound_all_delta_of_uv_horizon` for 4D lattice correlations
    `siteCorr s (β_lat m) (N_seq m) (a_lat m) (φ m)`: a linear-`k!` shell bound on `0 < δ ≤ δ_uv`
    (`0 < δ_uv ≤ 1`, `1 ≤ k`) together with `|siteCorr ... 0 y| ≤ 1` extends to all `k : ℕ` and
    all unrestricted `0 < δ` with constant `C₀ = C₁ * (1 + δ_uv ^ (-7 : ℤ)) ≥ 1`. -/
theorem hoffB_all_delta_of_uv_horizon
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_lat : ℕ → ℝ) (N_seq : ℕ → Fin 4 → ℕ) [∀ m μ, NeZero (N_seq m μ)]
    (a_lat R_box : ℕ → ℝ)
    (φ : (m : ℕ) → Site4D (N_seq m) → (Link4D (N_seq m) → G) → ℝ)
    {δ_uv C₁ : ℝ} (hδ_uv : 0 < δ_uv) (hδ_le1 : δ_uv ≤ 1) (hC₁ : 1 ≤ C₁)
    (h0 : ∀ᶠ m : ℕ in atTop, ∀ y : SpacetimeN 0,
      |siteCorr s (β_lat m) (N_seq m) (a_lat m) (φ m) 0 y| ≤ 1)
    (huv : ∀ (k : ℕ), 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_uv →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ, y ∈ ballN k (R_box m) →
        |siteCorr s (β_lat m) (N_seq m) (a_lat m) (φ m) k y| ≤
          C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :
    1 ≤ C₁ * (1 + δ_uv ^ (-7 : ℤ)) ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ, y ∈ ballN k (R_box m) →
        |siteCorr s (β_lat m) (N_seq m) (a_lat m) (φ m) k y| ≤
          (C₁ * (1 + δ_uv ^ (-7 : ℤ))) ^ k * (Nat.factorial k : ℝ) *
            (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  shell_bound_all_delta_of_uv_horizon hδ_uv hδ_le1 hC₁ h0 huv

/-- **Lattice `siteCorr` Linear-`k!` to `(k!)^2` `RS3b` Shell Transfer
    (`siteCorr_hoffB_sq_of_linear_factorial`):**
    Lifts any all-`δ` linear-`k!` off-diagonal shell bound on `siteCorr` directly to the `(k!)^2`
    `RS3b` shell growth law with the identical constant `C₀`. -/
theorem siteCorr_hoffB_sq_of_linear_factorial
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_lat : ℕ → ℝ) (N_seq : ℕ → Fin 4 → ℕ) [∀ m μ, NeZero (N_seq m μ)]
    (a_lat R_box : ℕ → ℝ)
    (φ : (m : ℕ) → Site4D (N_seq m) → (Link4D (N_seq m) → G) → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hlin : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ, y ∈ ballN k (R_box m) →
        |siteCorr s (β_lat m) (N_seq m) (a_lat m) (φ m) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ, y ∈ ballN k (R_box m) →
        |siteCorr s (β_lat m) (N_seq m) (a_lat m) (φ m) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro k δ hδ
  filter_upwards [hlin k hδ] with m hm y hy_sh hy_bl
  exact hoffB_linear_factorial_implies_sq_factorial (by linarith) hδ k (hm y hy_sh hy_bl)


/-!
## Section 3 (`UCOL3`): Localized Composite-Operator Dimension-4 Selection Pushforward and
Single-Origin Thick-Annulus → All-`δ` Linear-`k!` `hoffB` Shell Discharges

Scope (Law 51):
- `localized_composite_op_dim4_pushforward` is proved with **zero top-level `Prop` binders** for
  every compact connected simple Lie group `(G, L)`.
- `uvAnnulusRadius_bounds` is proved unconditionally from floor arithmetic on `ℝ`.
- `rescaled_hoffB_linear_factorial_of_simple`, `rescaled_hoffB_linear_factorial_of_simplyConnected`,
  `faithful_rescaled_hoffB_linear_factorial_of_simple`,
  `faithful_rescaled_hoffB_linear_factorial_of_simplyConnected`, and the multi-channel theorem
  `latticeMixedSiteCorr_annulus_linear_factorial_shell_bound` reduce all-`k`, all-`δ ∈ (0, ∞)`
  off-diagonal shell growth to the 1-point origin thick-annulus moment hypothesis `hann_uv` inside
  a fixed deep-UV ball `(R : ℝ) * a_lat m ≤ δ_uv / 16`. The non-abelian curved-manifold cluster
  expansion of `hann_uv` is an explicit named hypothesis, not proved unconditionally here.
-/

section CompositeOpSelectionAndAnnulusHoffB

/-- **UCOL3a (`localized_composite_op_dim4_pushforward` — zero top-level `Prop` binders):**
    Unifies the four composite-operator renormalization pillars on every compact connected simple
    Lie group `(G, L)`:
    1. **Dimension 0 (`1`):** `rescaledCubeField L.carrier` has exact zero fine `ymExpect4D` mean
       and exact zero `stapledBlockKer` pushed-forward coarse integral;
    2. **Dimension 2 (`Tr F`):** `[𝔤, 𝔤] = 𝔤` (`lieDerivedSubmodule_eq_lieTangent`) annihilates
       every `Ad(carrierRange L)`-invariant linear functional on `lieTangent`;
    3. **Dimension 3 (`Tr(F D F)`):** `centralInversion4D` (`x ↦ -x`) annihilates the `ymExpect4D`
       expectation of every parity-odd functional on `(ℤ/Mℤ)⁴`;
    4. **Dimension 4 (`‖F‖²`):** on any doubled lattice `Nf = 2 * Nc`, `condFluctExpect` intertwines
       `dblSite4D` with `shiftConfig`, `InCovariantWalshFiber` enforces the sharp Brillouin floor
       `2 * totalLieWalshNormSq L X ≤ ∑_p ‖linPlaqCurl X p‖_F²` (`λ_min = 2`), and
       `canonicalCubeScale (killingRatio L)` cancels `(a_lat m)^(4 * k)` identically. -/
theorem localized_composite_op_dim4_pushforward
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (Z a β : ℝ) (x : Site4D Nf) (v : Site4D Nc) (V : Link4D Nc → G) :
    (ymExpect4D G L.carrier.wilsonPlaq β Nf (rescaledCubeField L.carrier Z β Nf x) = 0 ∧
      (∫ V' : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
          L.carrier.wilsonPlaq β V' *
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (rescaledCubeField L.carrier Z β Nf x) V'
        ∂(linkHaar4D G Nc)) = 0) ∧
    (lieDerivedSubmodule L = lieTangent (carrierRange L) (isClosed_carrierRange L) ∧
      ∀ (Λ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →ₗ[ℝ] ℝ),
        (∀ (h : carrierRange L) (Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
          Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) →
          Λ (h.1.1 * Y * h.1.1ᴴ) = Λ Y) →
        ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), Λ X = 0) ∧
    (∀ {M : ℕ} [NeZero M] (F_odd : (Link4D (cube4 M) → G) → ℝ),
      (∀ U : Link4D (cube4 M) → G, F_odd (actConfIso G centralInversion4D U) = -F_odd U) →
      ymExpect4D G L.carrier.wilsonPlaq β (cube4 M) F_odd = 0) ∧
    ((∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (rescaledCubeField L.carrier Z β Nf (x + dblSite4D (Nf := Nf) v)) (shiftConfig v V) =
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (rescaledCubeField L.carrier Z β Nf x) V ∧
      ∀ (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
        (∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) →
        InCovariantWalshFiber L (Nc := Nc) X →
        2 * totalLieWalshNormSq L (Nc := Nc) X ≤
          ∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) ∧
    (∀ {a_lat : ℕ → ℝ}, (∀ m : ℕ, 0 < a_lat m) → ∀ k m : ℕ,
      (canonicalCubeScale (killingRatio L) a_lat m) ^ k * (a_lat m) ^ (4 * k) =
        (killingRatio L)⁻¹ ^ k) := by
  refine ⟨rescaledCubeField_fine_and_coarse_mean_zero G L.carrier Z a β x,
    ⟨lieDerivedSubmodule_eq_lieTangent L, fun Λ hAd ↦ adInvariant_linear_eq_zero L Λ hAd⟩,
    fun {M} _ F_odd hodd ↦ ymExpect4D_eq_zero_of_signedPerm_odd G centralInversion4D
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv β F_odd hodd,
    fun hNf ↦ ⟨condFluctExpect_rescaledCubeField_shift_covariant G L.carrier hNf Z a β x v V,
      fun X hX hfib ↦ (covariant_walsh_fiber_curl_ge_two_normSq L hNf hX hfib).2⟩,
    fun ha_pos k m ↦ canonicalCubeScale_pow_mul_multipole_eq ha_pos k m⟩

/-- Microscopic thick-annulus inner lattice radius `⌊δ / (16 * a)⌋₊` for off-diagonal separation
    `δ > 0` at lattice spacing `a > 0`. -/
def uvAnnulusRadius (δ a : ℝ) : ℕ :=
  Nat.floor (δ / (16 * a))

/-- **UCOL3b (`uvAnnulusRadius_bounds`):**
    Whenever `0 < a`, `0 < δ`, and `16 * ((r_loc : ℝ) + 3) * a ≤ δ`, the thick-annulus inner radius
    `R := uvAnnulusRadius δ a` satisfies `1 ≤ R`, `r_loc ≤ R`, `(R : ℝ) * a ≤ δ / 16`,
    `δ / (24 * a) ≤ (R : ℝ)`, `((R : ℝ)⁻¹) ^ D ≤ 24 ^ D * (a / δ) ^ D` for every `D : ℕ`, and
    `4 * R + 3 ≤ torusInfDist M σ₁ σ₂` whenever `δ / 3 ≤ a * (torusInfDist M σ₁ σ₂ : ℝ)`. -/
theorem uvAnnulusRadius_bounds {r_loc : ℕ} {δ a : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hsep_a : 16 * ((r_loc : ℝ) + 3) * a ≤ δ) :
    let R := uvAnnulusRadius δ a
    1 ≤ R ∧
    r_loc ≤ R ∧
    (R : ℝ) * a ≤ δ / 16 ∧
    δ / (24 * a) ≤ (R : ℝ) ∧
    (∀ D : ℕ, ((R : ℝ)⁻¹) ^ D ≤ (24 : ℝ) ^ D * (a / δ) ^ D) ∧
    (∀ {M : ℕ} {σ₁ σ₂ : Site4D (cube4 M)},
      δ / 3 ≤ a * (torusInfDist M σ₁ σ₂ : ℝ) →
      4 * R + 3 ≤ torusInfDist M σ₁ σ₂) := by
  intro R
  have ha_ne : a ≠ 0 := ha.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have h16a_pos : 0 < 16 * a := by positivity
  have hq_ge : (r_loc : ℝ) + 3 ≤ δ / (16 * a) := by
    rw [le_div_iff₀ h16a_pos]
    linarith
  have hr3_le : r_loc + 3 ≤ R := by
    unfold R uvAnnulusRadius
    exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hq_ge)
  have hR_ub : (R : ℝ) ≤ δ / (16 * a) := Nat.floor_le (by positivity)
  have hRa_ub : (R : ℝ) * a ≤ δ / 16 := by
    have hm := mul_le_mul_of_nonneg_right hR_ub ha.le
    have heq : δ / (16 * a) * a = δ / 16 := by field_simp [ha_ne]
    linarith
  have h48a : 48 * a ≤ δ := by
    have hr_nn : (0 : ℝ) ≤ (r_loc : ℝ) := Nat.cast_nonneg r_loc
    nlinarith
  have h1_le_48 : 1 ≤ δ / (48 * a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hR_gt : δ / (16 * a) - 1 < (R : ℝ) := by
    unfold R uvAnnulusRadius
    linarith [Nat.lt_floor_add_one (δ / (16 * a))]
  have hdiff_24 : δ / (16 * a) - δ / (48 * a) = δ / (24 * a) := by
    field_simp [ha_ne]
    ring
  have hR_lb : δ / (24 * a) ≤ (R : ℝ) := by linarith
  have hinv_le : (R : ℝ)⁻¹ ≤ 24 * (a / δ) := by
    have h1 := inv_anti₀ (by positivity : 0 < δ / (24 * a)) hR_lb
    have heq : (δ / (24 * a))⁻¹ = 24 * (a / δ) := by field_simp [ha_ne, hδ_ne]
    rwa [heq] at h1
  refine ⟨by omega, by omega, hRa_ub, hR_lb, fun D ↦ ?_, fun {M σ₁ σ₂} hd ↦ ?_⟩
  · calc ((R : ℝ)⁻¹) ^ D ≤ (24 * (a / δ)) ^ D := pow_le_pow_left₀ (by positivity) hinv_le D
      _ = (24 : ℝ) ^ D * (a / δ) ^ D := mul_pow 24 (a / δ) D
  · have ha_3 : 3 * a ≤ δ / 16 := by linarith
    have hmul_lt : a * ((4 * R + 3 : ℕ) : ℝ) < a * (torusInfDist M σ₁ σ₂ : ℝ) := by
      have hexp : a * ((4 * R + 3 : ℕ) : ℝ) = 4 * ((R : ℝ) * a) + 3 * a := by
        push_cast; ring
      rw [hexp]
      linarith
    have hcast_lt : ((4 * R + 3 : ℕ) : ℝ) < (torusInfDist M σ₁ σ₂ : ℝ) :=
      lt_of_mul_lt_mul_left hmul_lt ha.le
    have hnat_lt : 4 * R + 3 < torusInfDist M σ₁ σ₂ := Nat.cast_lt.mp hcast_lt
    omega

private lemma one_add_pow_ge_one_add_self_pow {A : ℝ} (hA : 0 ≤ A) :
    ∀ {k : ℕ}, 1 ≤ k → 1 + A ^ k ≤ (1 + A) ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := one_add_pow_ge_one_add_self_pow hA (Nat.succ_pos k)
    have hmul : (1 + A ^ (k + 1)) * (1 + A) ≤ (1 + A) ^ (k + 1) * (1 + A) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp1 : (1 + A) ^ (k + 1) * (1 + A) = (1 + A) ^ (k + 2) := (pow_succ (1 + A) (k + 1)).symm
    have hexp2 : (1 + A ^ (k + 1)) * (1 + A) = 1 + A + A ^ (k + 1) + A ^ (k + 2) := by ring
    have hApow_nn : 0 ≤ A ^ (k + 1) := pow_nonneg hA (k + 1)
    linarith

private lemma uv_shell_clamp_factor_le {δ_uv δ : ℝ} (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    1 + δ_uv ^ (-(4 * (k : ℤ) + 3)) ≤
      (1 + δ_uv ^ (-7 : ℤ)) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hexp_le : -(7 * (k : ℤ)) ≤ -(4 * (k : ℤ) + 3) := by omega
  have hz_le : δ_uv ^ (-(4 * (k : ℤ) + 3)) ≤ δ_uv ^ (-(7 * (k : ℤ))) :=
    zpow_le_zpow_right_of_le_one₀ huv_pos huv_le1 hexp_le
  have hz_pow : δ_uv ^ (-(7 * (k : ℤ))) = (δ_uv ^ (-7 : ℤ)) ^ k := by
    have hm : -(7 * (k : ℤ)) = (-7 : ℤ) * (k : ℤ) := by ring
    rw [hm, _root_.zpow_mul, zpow_natCast]
  have hA_nn : 0 ≤ δ_uv ^ (-7 : ℤ) := zpow_nonneg huv_pos.le (-7)
  have hstep1 : 1 + δ_uv ^ (-(4 * (k : ℤ) + 3)) ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k := by
    calc 1 + δ_uv ^ (-(4 * (k : ℤ) + 3))
        ≤ 1 + (δ_uv ^ (-7 : ℤ)) ^ k := by rw [← hz_pow]; linarith
      _ ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k := one_add_pow_ge_one_add_self_pow hA_nn hk
  have h1_le_δ : 1 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
    linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
  calc 1 + δ_uv ^ (-(4 * (k : ℤ) + 3))
      ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k * 1 := by linarith [hstep1]
    _ ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
        mul_le_mul_of_nonneg_left h1_le_δ (pow_nonneg (by linarith) k)

private lemma hoffB_uv_horizon_from_origin_annulus
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R a₀ κ C_ann δ_uv : ℝ} (hcR : 0 < c_R) (ha₀ : 0 < a₀) (hκ : 0 < κ)
    (hC_ann : 1 ≤ C_ann)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
            (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R
              (plaqCubeCellField s) 0 U| ^ k) ≤
          (c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(κ * (R : ℝ)))) :
    let C_base := 2 * ((24 : ℝ) ^ 4 * C_ann)
    ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_uv →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (canonicalCubeScale c_R a_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s)) k y| ≤
          C_base ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro C_base k hk2 δ hδ hδ_le
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]; exact div_pos ha₀ (pow_pos zero_lt_two m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)
    have hm := (tendsto_const_nhds (x := a₀)).mul hinv
    rw [mul_zero] at hm
    exact hm.congr fun m ↦ by dsimp only [Function.comp]; rw [ha m, div_eq_mul_inv]
  have hr_zero : Tendsto (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa only [Nat.cast_one, one_mul] using ha_zero
  have hev_64a : ∀ᶠ m : ℕ in atTop, 16 * ((1 : ℕ) + 3 : ℝ) * a_lat m ≤ δ := by
    have h64_zero : Tendsto (fun m : ℕ ↦ (64 : ℝ) * a_lat m) atTop (𝓝 0) := by
      have hm := ha_zero.const_mul 64; rwa [mul_zero] at hm
    filter_upwards [h64_zero.eventually (eventually_le_nhds hδ)] with m hm
    push_cast
    linarith
  have hev_disj := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    N_lat (fun _ ↦ 1) a_lat ha_pos ha_zero hr_zero hIR k hδ
  obtain ⟨C_span, hev_ann⟩ := hann_uv k hk2
  set C₁ : ℝ := (24 : ℝ) ^ 4 * C_ann
  have hC₁_ge1 : 1 ≤ C₁ := by dsimp only [C₁]; linarith
  set B_t : ℝ := C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))
  have hBt_pos : 0 < B_t := by
    dsimp only [B_t]
    have hf_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hz_nn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
    positivity
  have hcrush := (spanning_polymer_crushes_canonicalCubeScale c_R ha₀
    (by positivity : 0 < κ / 24) hδ ha k).const_mul |C_span|
  rw [mul_zero] at hcrush
  have hev_tail : ∀ᶠ m : ℕ in atTop,
      |C_span| * (|(canonicalCubeScale c_R a_lat m) ^ k| *
        Real.exp (-((κ / 24) * δ / a_lat m))) ≤ B_t :=
    hcrush.eventually (eventually_le_nhds hBt_pos)
  filter_upwards [hev_64a, hev_disj, hev_ann, hev_tail] with m hm64 hmd hma hmt y hy_sh hy_bl
  have hb := uvAnnulusRadius_bounds (r_loc := 1) (ha_pos m) hδ
    (by simpa only [Nat.cast_one] using hm64)
  set R_m := uvAnnulusRadius δ (a_lat m)
  set σ : Fin k → Site4D (cube4 (N_lat m)) :=
    fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y i)
  have hsep_R : ∀ i j : Fin k, i ≠ j → 4 * R_m + 3 ≤ torusInfDist (N_lat m) (σ i) (σ j) :=
    fun i j hij ↦ hb.2.2.2.2.2 ((hmd y hy_sh hy_bl).2.2 i j hij)
  have hmarkov := abs_ymExpect4D_centred_prod_le_annulus_moment G hs (β_lat m)
    (by omega : 1 ≤ k) hb.1 hb.2.1 σ hsep_R (plaqCubeCellField s)
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun x v U ↦ plaqCubeCellField_shift s x v U)
    (fun z U₁ U₂ h ↦ plaqCubeCellField_local s z U₁ U₂ h)
  have hann_m := hma R_m hb.1 (hb.2.2.1.trans (div_le_div_of_nonneg_right hδ_le (by norm_num)))
  have hscale_pull : siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (aff (canonicalCubeScale c_R a_lat m)
        (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
        (plaqCubeCellField s)) k y =
      (canonicalCubeScale c_R a_lat m) ^ k *
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k,
            centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) (σ i) U) := by
    change ymExpect4D G s (β_lat m) (cube4 (N_lat m))
      (fun U ↦ ∏ i : Fin k, aff (canonicalCubeScale c_R a_lat m)
        (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
        (plaqCubeCellField s) (σ i) U) = _
    have hpt : (fun U ↦ ∏ i : Fin k, aff (canonicalCubeScale c_R a_lat m)
          (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
          (plaqCubeCellField s) (σ i) U) =
        fun U ↦ (canonicalCubeScale c_R a_lat m) ^ k *
          ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) (σ i) U := by
      funext U
      change (∏ i : Fin k, canonicalCubeScale c_R a_lat m *
        centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) (σ i) U) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpt]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m) (cube4 (N_lat m)) _ _
  rw [hscale_pull, abs_mul]
  have hZ_pos : 0 < (canonicalCubeScale c_R a_lat m) ^ k :=
    pow_pos (mul_pos (inv_pos.mpr hcR) (pow_pos (inv_pos.mpr (ha_pos m)) 4)) k
  have hR_pow := hb.2.2.2.2.1 (4 * k)
  have hexp_le : Real.exp (-(κ * (R_m : ℝ))) ≤ Real.exp (-((κ / 24) * δ / a_lat m)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm_lb := mul_le_mul_of_nonneg_left hb.2.2.2.1 hκ.le
    have heq : κ * (δ / (24 * a_lat m)) = (κ / 24) * δ / a_lat m := by ring
    linarith
  have hspan_le : C_span * Real.exp (-(κ * (R_m : ℝ))) ≤
      |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)) := by
    calc C_span * Real.exp (-(κ * (R_m : ℝ)))
        ≤ |C_span| * Real.exp (-(κ * (R_m : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C_span) (Real.exp_pos _).le
      _ ≤ |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)) :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg C_span)
  have hloc_le : (canonicalCubeScale c_R a_lat m) ^ k *
      ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R_m : ℝ)⁻¹) ^ (4 * k)) ≤ B_t := by
    have h1 : (canonicalCubeScale c_R a_lat m) ^ k *
        ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((24 : ℝ) ^ (4 * k) *
          (a_lat m / δ) ^ (4 * k))) =
        C₁ ^ k * (Nat.factorial k : ℝ) * δ ^ (-(4 * (k : ℤ))) := by
      have ha_ne : a_lat m ≠ 0 := (ha_pos m).ne'
      have hcR_ne : c_R ≠ 0 := hcR.ne'
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have hid := canonicalCubeScale_pow_mul_multipole_eq (c_R := c_R) ha_pos k m
      have hdiv_pow : (a_lat m / δ) ^ (4 * k) =
          (a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) := by
        rw [div_eq_mul_inv, mul_pow, inv_pow, ← zpow_natCast δ (4 * k), ← _root_.zpow_neg]
        push_cast; rfl
      have h24_pow : (24 : ℝ) ^ (4 * k) = ((24 : ℝ) ^ 4) ^ k := pow_mul 24 4 k
      rw [hdiv_pow, h24_pow]
      calc (canonicalCubeScale c_R a_lat m) ^ k *
            ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) *
              (((24 : ℝ) ^ 4) ^ k * ((a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))))))
          = ((canonicalCubeScale c_R a_lat m) ^ k * (a_lat m) ^ (4 * k)) * c_R ^ k *
              (((24 : ℝ) ^ 4 * C_ann) ^ k * (Nat.factorial k : ℝ) * δ ^ (-(4 * (k : ℤ)))) := by
              rw [mul_pow c_R C_ann k, mul_pow ((24 : ℝ) ^ 4) C_ann k]; ring
        _ = (c_R⁻¹ ^ k * c_R ^ k) *
              (C₁ ^ k * (Nat.factorial k : ℝ) * δ ^ (-(4 * (k : ℤ)))) := by
              rw [hid]
        _ = C₁ ^ k * (Nat.factorial k : ℝ) * δ ^ (-(4 * (k : ℤ))) := by
              rw [← mul_pow, inv_mul_cancel₀ hcR_ne, one_pow, one_mul]
    calc (canonicalCubeScale c_R a_lat m) ^ k *
          ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R_m : ℝ)⁻¹) ^ (4 * k))
        ≤ (canonicalCubeScale c_R a_lat m) ^ k *
            ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) *
              ((24 : ℝ) ^ (4 * k) * (a_lat m / δ) ^ (4 * k))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hR_pow (by positivity)) hZ_pos.le
      _ = C₁ ^ k * (Nat.factorial k : ℝ) * δ ^ (-(4 * (k : ℤ))) := h1
      _ ≤ B_t := by
          dsimp only [B_t]
          exact mul_le_mul_of_nonneg_left (shell_zpow_le_one_add_tempered_shell k hδ) (by
              positivity)
  have h2_pow : 2 * C₁ ^ k ≤ C_base ^ k := by
    have hC1_nn : 0 ≤ C₁ ^ k := pow_nonneg (by linarith [hC₁_ge1]) k
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (by omega)
    have hmul := mul_le_mul_of_nonneg_right h2k hC1_nn
    have heq : (2 : ℝ) ^ k * C₁ ^ k = C_base ^ k := (mul_pow 2 C₁ k).symm
    rwa [heq] at hmul
  calc |(canonicalCubeScale c_R a_lat m) ^ k| *
        |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m))
            (plaqCubeCellField s) (σ i) U)|
      ≤ (canonicalCubeScale c_R a_lat m) ^ k *
          ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R_m : ℝ)⁻¹) ^ (4 * k) +
            |C_span| * Real.exp (-((κ / 24) * δ / a_lat m))) := by
        rw [abs_of_pos hZ_pos]
        exact mul_le_mul_of_nonneg_left
          (hmarkov.trans (hann_m.trans (add_le_add le_rfl hspan_le))) hZ_pos.le
    _ ≤ B_t + B_t := by
        have hdist : (canonicalCubeScale c_R a_lat m) ^ k *
            ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R_m : ℝ)⁻¹) ^ (4 * k) +
              |C_span| * Real.exp (-((κ / 24) * δ / a_lat m))) =
          (canonicalCubeScale c_R a_lat m) ^ k *
            ((c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R_m : ℝ)⁻¹) ^ (4 * k)) +
          |C_span| * (|(canonicalCubeScale c_R a_lat m) ^ k| *
            Real.exp (-((κ / 24) * δ / a_lat m))) := by
          rw [abs_of_pos hZ_pos]; ring
        rw [hdist]
        exact add_le_add hloc_le hmt
    _ = (2 * C₁ ^ k) * ((Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
        dsimp only [B_t]; ring
    _ ≤ C_base ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
        have hnn : 0 ≤ (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
          have hz_nn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
          positivity
        nlinarith [mul_le_mul_of_nonneg_right h2_pow hnn]

private lemma hoffB_all_delta_from_origin_annulus
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R a₀ κ C_ann δ_uv : ℝ} (hcR : 0 < c_R) (ha₀ : 0 < a₀) (hκ : 0 < κ)
    (hC_ann : 1 ≤ C_ann) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
            (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R
              (plaqCubeCellField s) 0 U| ^ k) ≤
          (c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(κ * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (canonicalCubeScale c_R a_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s)) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro C_lin
  set C_base := 2 * ((24 : ℝ) ^ 4 * C_ann)
  have hCb_ge1 : 1 ≤ C_base := by dsimp only [C_base]; linarith
  have huv7_nn : 0 ≤ δ_uv ^ (-7 : ℤ) := zpow_nonneg huv_pos.le (-7)
  have hCl_ge1 : 1 ≤ C_lin := by
    dsimp only [C_lin]
    nlinarith
  refine ⟨hCl_ge1, fun k {δ} hδ ↦ ?_⟩
  rcases k with _ | k₁
  · refine Eventually.of_forall fun m y _ _ ↦ ?_
    have hz : siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (aff (canonicalCubeScale c_R a_lat m)
          (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
          (plaqCubeCellField s)) 0 y = 1 := by
      unfold siteCorr siteCorrSites
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_lat m) (cube4 (N_lat m)) 1
    rw [hz, abs_one]
    have hz_nn : 0 ≤ δ ^ (-(4 * (0 : ℤ) + 3)) := zpow_nonneg hδ.le _
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero]
    linarith
  · rcases k₁ with _ | k₂
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have h1 : siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (canonicalCubeScale c_R a_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s)) 1 y = 0 := by
        unfold siteCorr siteCorrSites
        simp only [Fin.prod_univ_one]
        have hmean_z : ∀ z : Site4D (cube4 (N_lat m)),
            ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s z) =
              fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) :=
          fun z ↦ Peristrophe.ymExpect4D_site_const (G := G) s (β_lat m) (plaqCubeCellField s)
            (fun x v U ↦ plaqCubeCellField_shift s x v U) z
        set z₀ := idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 1 y 0)
        unfold aff
        rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m) (cube4 (N_lat m)),
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs (β_lat m) (cube4 (N_lat m))
            (continuous_plaqCubeCellField hs z₀) continuous_const,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_lat m) (cube4 (N_lat m)),
          hmean_z z₀, sub_self, mul_zero]
      rw [h1, abs_zero]
      have hz_nn : 0 ≤ δ ^ (-(4 * ((1 : ℕ) : ℤ) + 3)) := zpow_nonneg hδ.le _
      positivity
    · set r := k₂ + 2
      have hr2 : 2 ≤ r := by omega
      rcases le_or_gt δ δ_uv with hle | hgt
      · filter_upwards [hoffB_uv_horizon_from_origin_annulus hs N_lat hcR ha₀ hκ hC_ann
          a_lat β_lat ha hIR hann_uv r hr2 hδ hle] with m hm y hy_sh hy_bl
        have h1 := hm y hy_sh hy_bl
        have hpow_le : C_base ^ r ≤ C_lin ^ r :=
          pow_le_pow_left₀ (by positivity)
            (by dsimp only [C_lin]; nlinarith) r
        have hnn : 0 ≤ (Nat.factorial r : ℝ) * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
          have hz_nn : 0 ≤ δ ^ (-(4 * (r : ℤ) + 3)) := zpow_nonneg hδ.le _
          positivity
        exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hpow_le hnn])
      · filter_upwards [hoffB_uv_horizon_from_origin_annulus hs N_lat hcR ha₀ hκ hC_ann
          a_lat β_lat ha hIR hann_uv r hr2 huv_pos le_rfl] with m hm y hy_sh hy_bl
        have hy_uv : y ∈ offDiagShell4D r δ_uv := fun i j hij ↦
          (pow_le_pow_left₀ huv_pos.le hgt.le 2).trans (hy_sh i j hij)
        have h1 := hm y hy_uv hy_bl
        have hclamp := uv_shell_clamp_factor_le huv_pos huv_le1 hδ (by omega : 1 ≤ r)
        calc |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (aff (canonicalCubeScale c_R a_lat m)
                (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
                (plaqCubeCellField s)) r y|
            ≤ C_base ^ r * (Nat.factorial r : ℝ) * (1 + δ_uv ^ (-(4 * (r : ℤ) + 3))) := h1
          _ ≤ C_base ^ r * (Nat.factorial r : ℝ) *
                ((1 + δ_uv ^ (-7 : ℤ)) ^ r * (1 + δ ^ (-(4 * (r : ℤ) + 3)))) :=
              mul_le_mul_of_nonneg_left hclamp (by positivity)
          _ = C_lin ^ r * (Nat.factorial r : ℝ) * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
              have hClin_pow : C_lin ^ r = C_base ^ r * (1 + δ_uv ^ (-7 : ℤ)) ^ r :=
                mul_pow C_base (1 + δ_uv ^ (-7 : ℤ)) r
              rw [hClin_pow]
              ring

/-- **UCOL3c (`rescaled_hoffB_linear_factorial_of_simple`):**
    Establishes the **linear-`k!` OS `(E0')` off-diagonal shell bound** across all `k : ℕ` and all
    `0 < δ < ∞` along the two-loop schedule `(twoLoopSpacing ℓ_conf M₀, twoLoopTorusSide M₀ K)`
    for any compact connected simple Lie group `(G, L)` from the 1-point origin thick-annulus
    moment bound `hann_uv` inside `0 < δ_uv ≤ 1`. -/
theorem rescaled_hoffB_linear_factorial_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio L * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha₀ : 0 < ℓ_conf / (M₀ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₀)
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ m := by
    intro m; unfold twoLoopSpacing dyadicConfBase; push_cast; ring
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  exact hoffB_all_delta_from_origin_annulus L.carrier.continuous_wilsonPlaq
    (twoLoopTorusSide M₀ K) (killingRatio_pos L) ha₀ kappaBanachUV_gt_13_20.2
    hC_ann huv_pos huv_le1 (twoLoopSpacing ℓ_conf M₀) β_lat ha_eq hIR hann_uv

/-- **UCOL3d (`rescaled_hoffB_of_simple`):**
    Immediate `(k!)^2` `RS3b` `hoffB` corollary of `rescaled_hoffB_linear_factorial_of_simple`
    (feeding `GSC4a` / `GSC4b` directly via `k! ≤ (k!)^2`). -/
theorem rescaled_hoffB_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio L * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hlin := rescaled_hoffB_linear_factorial_of_simple L hℓ hC_ann huv_pos huv_le1
    hK_top β_lat hann_uv
  refine ⟨hlin.1, fun k {δ} hδ ↦ ?_⟩
  filter_upwards [hlin.2 k hδ] with m hm y hy_sh hy_bl
  have h1 := hm y hy_sh hy_bl
  have hfac_sq : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.le_mul_self k.factorial
  have hC_nn : 0 ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
    pow_nonneg (by linarith [hlin.1]) k
  have hsh_nn : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
    linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
  calc |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (twoLoopSpacing ℓ_conf M₀ m) _ k y|
      ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k *
          (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := h1
    _ ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k *
          (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_sq hC_nn) hsh_nn

/-- **UCOL3e (`rescaled_hoffB_linear_factorial_of_simplyConnected`):**
    Simply-connected `pi1Order = 1` companion to `rescaled_hoffB_linear_factorial_of_simple`
    (preregistered signature §2, §3.2). -/
theorem rescaled_hoffB_linear_factorial_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio L * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    L.quotientDatum.pi1Order = 1 ∧
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  ⟨hsc, rescaled_hoffB_linear_factorial_of_simple L hℓ hC_ann huv_pos huv_le1
    hK_top β_lat hann_uv⟩

/-- **UCOL3f (`rescaled_hoffB_of_simplyConnected`):**
    Simply-connected `pi1Order = 1` `(k!)^2` companion to `rescaled_hoffB_of_simple`. -/
theorem rescaled_hoffB_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio L * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    L.quotientDatum.pi1Order = 1 ∧
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  ⟨hsc, rescaled_hoffB_of_simple L hℓ hC_ann huv_pos huv_le1 hK_top β_lat hann_uv⟩

/-- **UCOL3g (`faithful_rescaled_hoffB_linear_factorial_of_simple`):**
    Faithful-carrier (`F : FaithfulGaugeCarrier G d`, covering reducible `Spin(4k)` Dirac carriers
    `S_+ ⊕ S_-`) linear-`k!` `hoffB` discharge across all `k : ℕ` and all `0 < δ < ∞`. -/
theorem faithful_rescaled_hoffB_linear_factorial_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha₀ : 0 < ℓ_conf / (M₀ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₀)
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ m := by
    intro m; unfold twoLoopSpacing dyadicConfBase; push_cast; ring
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  exact hoffB_all_delta_from_origin_annulus (continuous_charPlaq G F.rep)
    (twoLoopTorusSide M₀ K) F.hc_R_pos ha₀ kappaBanachUV_gt_13_20.2
    hC_ann huv_pos huv_le1 (twoLoopSpacing ℓ_conf M₀) β_lat ha_eq hIR hann_uv

/-- **UCOL3i (`faithful_rescaled_hoffB_linear_factorial_of_simplyConnected`):**
    Topological `[SimplyConnectedSpace G]` + `F : FaithfulGaugeCarrier G d` linear-`k!` `hoffB`
    discharge (aligned with `853955e30a` §5.3 and `07aad4bdd5` §6.3, proving loop contractibility,
    unique identity vacuum `F.wilsonPlaq g = d ↔ g = 1`, and linear-`k!` `hoffB` across all `k`
    and `0 < δ < ∞`). -/
theorem faithful_rescaled_hoffB_linear_factorial_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [SimplyConnectedSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    (∀ γ : Path (1 : G) (1 : G), Path.Homotopic γ (Path.refl (1 : G))) ∧
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  ⟨fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl (1 : G)),
    faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hC_ann huv_pos huv_le1
      hK_top β_lat hann_uv⟩


/-- **UCOL3h (`faithful_rescaled_hoffB_of_simple`):**
    `(k!)^2` `RS3b` companion to `faithful_rescaled_hoffB_linear_factorial_of_simple`. -/
theorem faithful_rescaled_hoffB_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hlin := faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hC_ann huv_pos huv_le1
    hK_top β_lat hann_uv
  exact ⟨hlin.1, siteCorr_hoffB_sq_of_linear_factorial F.wilsonPlaq β_lat
    (fun m ↦ cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀)
    (fun m ↦ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4)
    (fun m ↦ faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
      (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) hlin.1 hlin.2⟩

/-- **UCOL3j (`faithful_rescaled_hoffB_of_simplyConnected`):**
    Topological `[SimplyConnectedSpace G]` + `F : FaithfulGaugeCarrier G d` `(k!)^2` `hoffB`
    companion to `faithful_rescaled_hoffB_linear_factorial_of_simplyConnected`. -/
theorem faithful_rescaled_hoffB_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [SimplyConnectedSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    (∀ γ : Path (1 : G) (1 : G), Path.Homotopic γ (Path.refl (1 : G))) ∧
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  ⟨fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl (1 : G)),
    faithful_rescaled_hoffB_of_simple F hℓ hC_ann huv_pos huv_le1 hK_top β_lat hann_uv⟩

/-- **UCOL3k (`latticeMixedSiteCorr_annulus_linear_factorial_shell_bound`):**
    Multi-channel linear-`k!` `offDiagShell4D` bound for heterogeneous scaling dimensions
    `D : Fin k → ℕ` (in particular `D i = fullChanDim4D (αs i)` in `MultiChannelWightmanAndEMT4D`):
    uses weighted thick-annulus AM-GM (`UCOL1c`, `w i = c_loc i *
        R_m^(-D i)`) to bound the `k`-point
    mixed correlation purely by single-origin `k`-th moments of `annulusCondCentred ... 0` with
    **linear `k!` growth** (`(∏ i, |c i| * c_loc i * 24^(D i)) * k! * δ^(-∑ D i) + 1`)! -/
theorem latticeMixedSiteCorr_annulus_linear_factorial_shell_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (r_max : ℕ → ℕ)
    {a₀ κ : ℝ} (ha₀ : 0 < a₀) (hκ : 0 < κ)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * a_lat m) atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {k : ℕ} (hk : 1 ≤ k)
    (c c_loc : Fin k → ℝ) (hc_loc : ∀ i : Fin k, 0 < c_loc i)
    (D : Fin k → ℕ)
    (ψ : ∀ m : ℕ, Fin k → Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hψ_cont : ∀ (m : ℕ) (i : Fin k) (z : Site4D (cube4 (N_lat m))), Continuous (ψ m i z))
    (hψ_shift : ∀ (m : ℕ) (i : Fin k) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      ψ m i (x + v) (shiftConfig v U) = ψ m i x U)
    (hψ_loc : ∀ (m : ℕ) (i : Fin k) (z : Site4D (cube4 (N_lat m)))
      (U₁ U₂ : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_max m) z e.1 →
        U₁ e = U₂ e) →
      ψ m i z U₁ = ψ m i z U₂)
    {δ : ℝ} (hδ : 0 < δ)
    (C_span : ℝ)
    (hann : ∀ᶠ m : ℕ in atTop, ∀ i : Fin k,
      let R_m := uvAnnulusRadius δ (a_lat m)
      (c_loc i * ((R_m : ℝ)⁻¹) ^ (D i))⁻¹ ^ k *
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R_m (ψ m i) 0 U| ^ k) ≤
        (Nat.factorial k : ℝ) + C_span * Real.exp (-(κ * (R_m : ℝ)))) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) k
          (fun i ↦ centredShiftScale s (c i * (a_lat m)⁻¹ ^ (D i))
            (β_lat m) (cube4 (N_lat m)) (ψ m i)) y| ≤
        (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i)) * (Nat.factorial k : ℝ) *
          δ ^ (-(∑ i : Fin k, (D i : ℤ))) + 1 := by
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]; exact div_pos ha₀ (pow_pos zero_lt_two m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)
    have hm := (tendsto_const_nhds (x := a₀)).mul hinv
    rw [mul_zero] at hm
    exact hm.congr fun m ↦ by dsimp only [Function.comp]; rw [ha m, div_eq_mul_inv]
  have hev_sep_a : ∀ᶠ m : ℕ in atTop, 16 * ((r_max m : ℝ) + 3) * a_lat m ≤ δ := by
    have hlim : Tendsto (fun m : ℕ ↦ 16 * ((r_max m : ℝ) * a_lat m) + 48 * a_lat m)
        atTop (𝓝 0) := by
      have h1 := (hr_zero.const_mul 16).add (ha_zero.const_mul 48)
      rwa [mul_zero, mul_zero, add_zero] at h1
    filter_upwards [hlim.eventually (eventually_le_nhds hδ)] with m hm
    linarith
  have hev_disj := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    N_lat r_max a_lat ha_pos ha_zero hr_zero hIR k hδ
  set D_tot : ℕ := ∑ i : Fin k, D i
  set C_p : ℝ := (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i) * δ⁻¹ ^ (D i)) * |C_span|
  have htail_lim : Tendsto
      (fun m : ℕ ↦ C_p * ((a_lat m)⁻¹ ^ 0 * Real.exp (-((κ / 24) * δ / a_lat m))))
      atTop (𝓝 0) := by
    set u : ℕ → ℝ := fun m ↦ (κ / 24) * δ / a_lat m
    have hu_top : Tendsto u atTop atTop := by
      have hc : 0 < (κ / 24) * δ / a₀ := div_pos (mul_pos (by positivity) hδ) ha₀
      refine (Tendsto.const_mul_atTop hc
        (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)).congr fun m ↦ ?_
      dsimp only [u]; rw [ha m]
      field_simp [ha₀.ne', (pow_pos (zero_lt_two : (0 : ℝ) < 2) m).ne']
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-u m)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hu_top
    have hm := hexp0.const_mul C_p
    rw [mul_zero] at hm
    exact hm.congr fun m ↦ by simp [u]
  have hev_tail : ∀ᶠ m : ℕ in atTop,
      C_p * Real.exp (-((κ / 24) * δ / a_lat m)) ≤ 1 := by
    filter_upwards [htail_lim.eventually (eventually_le_nhds one_pos)] with m hm
    simpa only [pow_zero, one_mul] using hm
  filter_upwards [hev_sep_a, hev_disj, hann, hev_tail] with m hms hmd hma hmt y hy_sh hy_bl
  have hb := uvAnnulusRadius_bounds (ha_pos m) hδ hms
  set R_m := uvAnnulusRadius δ (a_lat m)
  have hR_pos : 0 < (R_m : ℝ) :=
    lt_of_lt_of_le (div_pos hδ (mul_pos (by norm_num) (ha_pos m))) hb.2.2.2.1
  set w : Fin k → ℝ := fun i ↦ c_loc i * ((R_m : ℝ)⁻¹) ^ (D i)
  have hw_pos : ∀ i : Fin k, 0 < w i :=
    fun i ↦ mul_pos (hc_loc i) (pow_pos (inv_pos.mpr hR_pos) (D i))
  set σ : Fin k → Site4D (cube4 (N_lat m)) :=
    fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y i)
  have hsep_R : ∀ i j : Fin k, i ≠ j → 4 * R_m + 3 ≤ torusInfDist (N_lat m) (σ i) (σ j) :=
    fun i j hij ↦ hb.2.2.2.2.2 ((hmd y hy_sh hy_bl).2.2 i j hij)
  have horig := abs_ymExpect4D_centred_prod_le_weighted_annulus_origin G hs (β_lat m)
    hk hb.1 hb.2.1 σ hsep_R (ψ m) (hψ_cont m) (hψ_shift m) (hψ_loc m) hw_pos
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have havg_le : (1 / (k : ℝ)) * ∑ i : Fin k, (w i)⁻¹ ^ k *
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R_m (ψ m i) 0 U| ^ k) ≤
      (Nat.factorial k : ℝ) + |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)) := by
    have hexp_le : Real.exp (-(κ * (R_m : ℝ))) ≤ Real.exp (-((κ / 24) * δ / a_lat m)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm_lb := mul_le_mul_of_nonneg_left hb.2.2.2.1 hκ.le
      have heq : κ * (δ / (24 * a_lat m)) = (κ / 24) * δ / a_lat m := by ring
      linarith
    have hsum_le : (∑ i : Fin k, (w i)⁻¹ ^ k *
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R_m (ψ m i) 0 U| ^ k)) ≤
        ∑ _i : Fin k,
          ((Nat.factorial k : ℝ) + |C_span| * Real.exp (-((κ / 24) * δ / a_lat m))) := by
      refine Finset.sum_le_sum fun i _ ↦ (hma i).trans (add_le_add le_rfl ?_)
      calc C_span * Real.exp (-(κ * (R_m : ℝ)))
          ≤ |C_span| * Real.exp (-(κ * (R_m : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C_span) (Real.exp_pos _).le
        _ ≤ |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)) :=
            mul_le_mul_of_nonneg_left hexp_le (abs_nonneg C_span)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    calc (1 / (k : ℝ)) * ∑ i : Fin k, _
        ≤ (1 / (k : ℝ)) * ((k : ℝ) * ((Nat.factorial k : ℝ) +
            |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Nat.factorial k : ℝ) + |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)) := by
          rw [← mul_assoc, one_div_mul_cancel hk_ne, one_mul]
  have hprod_pref : (∏ i : Fin k, |c i * (a_lat m)⁻¹ ^ (D i)|) * (∏ i : Fin k, w i) ≤
      ∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i) * δ⁻¹ ^ (D i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (abs_nonneg _) (hw_pos i).le) fun i _ ↦ ?_
    have ha_m_pos := ha_pos m
    have ha_m_ne : a_lat m ≠ 0 := ha_m_pos.ne'
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha_m_pos) (D i))]
    have hR_D := hb.2.2.2.2.1 (D i)
    calc |c i| * (a_lat m)⁻¹ ^ (D i) * (c_loc i * ((R_m : ℝ)⁻¹) ^ (D i))
        ≤ |c i| * (a_lat m)⁻¹ ^ (D i) * (c_loc i * ((24 : ℝ) ^ (D i) * (a_lat m / δ) ^ (D i))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hR_D (hc_loc i).le) (by positivity)
      _ = |c i| * c_loc i * (24 : ℝ) ^ (D i) *
            (((a_lat m) ^ (D i))⁻¹ * (a_lat m) ^ (D i)) * δ⁻¹ ^ (D i) := by
          rw [inv_pow, div_eq_mul_inv, mul_pow]; ring
      _ = |c i| * c_loc i * (24 : ℝ) ^ (D i) * δ⁻¹ ^ (D i) := by
          rw [inv_mul_cancel₀ (pow_ne_zero (D i) ha_m_ne), mul_one]
  have hδ_sum : (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i) * δ⁻¹ ^ (D i)) =
      (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i)) *
        δ ^ (-(∑ i : Fin k, (D i : ℤ))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hz : ∀ S : Finset (Fin k),
        (∏ i ∈ S, δ⁻¹ ^ (D i)) = δ ^ (-(∑ i ∈ S, (D i : ℤ))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S' hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, neg_add, zpow_add₀ hδ_ne, ih,
          inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    exact hz Finset.univ
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  have hpull : ymExpect4D G s (β_lat m) (cube4 (N_lat m))
      (fun U ↦ ∏ i : Fin k, centredShiftScale s (c i * (a_lat m)⁻¹ ^ (D i))
        (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U) =
      (∏ i : Fin k, c i * (a_lat m)⁻¹ ^ (D i)) *
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U) := by
    have hpt : ∀ U, (∏ i : Fin k, centredShiftScale s (c i * (a_lat m)⁻¹ ^ (D i))
          (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U) =
        (∏ i : Fin k, c i * (a_lat m)⁻¹ ^ (D i)) *
          ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U :=
      by
      intro U
      change (∏ i : Fin k, (c i * (a_lat m)⁻¹ ^ (D i)) *
        centred s (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U) = _
      rw [Finset.prod_mul_distrib]
    simp_rw [hpt]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m) (cube4 (N_lat m)) _ _
  change |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
    (fun U ↦ ∏ i : Fin k, centredShiftScale s (c i * (a_lat m)⁻¹ ^ (D i))
      (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U)| ≤ _
  rw [hpull, abs_mul, Finset.abs_prod]
  calc (∏ i : Fin k, |c i * (a_lat m)⁻¹ ^ (D i)|) *
        |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U)|
      ≤ (∏ i : Fin k, |c i * (a_lat m)⁻¹ ^ (D i)|) *
          ((∏ i : Fin k, w i) * ((Nat.factorial k : ℝ) +
            |C_span| * Real.exp (-((κ / 24) * δ / a_lat m)))) :=
        mul_le_mul_of_nonneg_left
          (horig.trans (mul_le_mul_of_nonneg_left havg_le
            (Finset.prod_nonneg fun i _ ↦ (hw_pos i).le)))
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = ((∏ i : Fin k, |c i * (a_lat m)⁻¹ ^ (D i)|) * (∏ i : Fin k, w i)) *
          ((Nat.factorial k : ℝ) + |C_span| * Real.exp (-((κ / 24) * δ / a_lat m))) := by ring
    _ ≤ (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i) * δ⁻¹ ^ (D i)) *
          ((Nat.factorial k : ℝ) + |C_span| * Real.exp (-((κ / 24) * δ / a_lat m))) :=
        mul_le_mul_of_nonneg_right hprod_pref (by positivity)
    _ = (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i)) * (Nat.factorial k : ℝ) *
          δ ^ (-(∑ i : Fin k, (D i : ℤ))) +
        C_p * Real.exp (-((κ / 24) * δ / a_lat m)) := by
        dsimp only [C_p]
        rw [mul_add, hδ_sum]
        ring
    _ ≤ (∏ i : Fin k, |c i| * c_loc i * (24 : ℝ) ^ (D i)) * (Nat.factorial k : ℝ) *
          δ ^ (-(∑ i : Fin k, (D i : ℤ))) + 1 := add_le_add le_rfl hmt

end CompositeOpSelectionAndAnnulusHoffB

/-!
## Section 4 (`UCOL4`): Staked Foil Exclusions (Foil `F1` Abelian Dimension-2 Curvature Leak,
Uncentered `k = 1` `a_m⁻⁴` Divergence, and Coincident `δ → 0⁺` Singularity)
-/

section StakedFoils

/-- **UCOL4a (`foil1_u1_dim2_curvature_vs_simple_dim4_selection` — zero `Prop` binders):**
    Staked Foil `F1` contrast:
    1. On abelian `U(1)` (`1 × 1` skew-Hermitian matrices, `[X, Y] = 0`), `X ↦ (X 0 0).im` is a
       non-zero `Ad(U(1))`-invariant linear functional (`Λ₁ (i) = 1`), permitting dimension-2
       linear curvature `Tr F_{μν}` (`O(a_m²)` leak that blows up under `a_m⁻⁴` rescaling);
    2. On every compact connected simple Lie group `(G, L)`, `[𝔤, 𝔤] = 𝔤` forces every
       `Ad(carrierRange L)`-invariant linear functional on `lieTangent` to vanish identically! -/
theorem foil1_u1_dim2_curvature_vs_simple_dim4_selection
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∃ (Λ₁ : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℝ] ℝ) (X₀ : Matrix (Fin 1) (Fin 1) ℂ),
      X₀ᴴ = -X₀ ∧
      (∀ (u : Matrix.unitaryGroup (Fin 1) ℂ) (X : Matrix (Fin 1) (Fin 1) ℂ),
        Λ₁ (u.1 * X * u.1ᴴ) = Λ₁ X) ∧
      Λ₁ X₀ = 1) ∧
    (lieDerivedSubmodule L = lieTangent (carrierRange L) (isClosed_carrierRange L) ∧
      ∀ (Λ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →ₗ[ℝ] ℝ),
        (∀ (h : carrierRange L) (Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
          Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) →
          Λ (h.1.1 * Y * h.1.1ᴴ) = Λ Y) →
        ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), Λ X = 0) := by
  have hu1 := u1_adInvariant_linear_nonzero
  refine ⟨⟨{ toFun := fun X ↦ (X 0 0).im
             map_add' := fun X Y ↦ by simp
             map_smul' := fun c X ↦ by simp },
           Matrix.of fun _ _ ↦ Complex.I, hu1⟩,
    lieDerivedSubmodule_eq_lieTangent L, fun Λ hAd ↦ adInvariant_linear_eq_zero L Λ hAd⟩

/-- **UCOL4b (`uncentered_and_coincident_hoffB_foils` — zero `Prop` binders):**
    Combines both non-group structural foil witnesses for `UVCompositeOperatorLocalization4D`:
    1. Omitting `- fieldMean` centering (`Forged2`) causes `k = 1` `siteCorr` rescaled by
       `canonicalCubeScale` along `twoLoopBetaSchedule` to diverge to `+∞` (`m → ∞`);
    2. Letting `δ → 0⁺` (`Forged1`) causes both `δ^(-4 : ℤ)` and `ymFreeTwoPoint` on
       `![0, ![δ, 0, 0, 0]] ∈ offDiagShell4D 2 δ` to diverge to `+∞`. -/
theorem uncentered_and_coincident_hoffB_foils
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (x₁ : SpacetimeN 1) :
    (Tendsto
      (fun m : ℕ ↦
        siteCorr L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L (2 * oneLoopBetaSlope4D G L) (fun _ ↦ 0) m)
          (cube4 (N_lat m)) (twoLoopSpacing 1 1 m)
          (fun y U ↦ canonicalCubeScale 1 (twoLoopSpacing 1 1) m *
            plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁)
      atTop atTop) ∧
    (∀ B : ℝ, ¬ ∀ δ : ℝ, 0 < δ → ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0] ≤ B) :=
  ⟨(uncentered_plaqSiteField_twoLoop_diverges_zero_prop G L N_lat x₁).1,
    (coincident_twoPoint_shell_diverges_at_zero G L).2.2.2⟩


/-- Explicit 7-vertex nearest-neighbor path in `(ZMod 4) × (ZMod 4)` connecting `(1, 0)` to its
    diagonal swap `(0, 1)` without crossing `{p | p.1 = p.2}`:
    `[(1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (0, 2), (0, 1)]`. -/
def mod4DiagBypassPath : Fin 7 → ZMod 4 × ZMod 4 :=
  ![(1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (0, 2), (0, 1)]

/-- **UCOL4c (`cube4_diag_not_disconnecting_mod4` — zero `Prop` binders):**
    On the periodic torus `(ZMod 4)²`, the diagonal `{p | p.1 = p.2}` does not disconnect `(1, 0)`
    from its diagonal reflection `(0, 1)`: `mod4DiagBypassPath` starts at `(1, 0)`, ends at
    `(0, 1)`, avoids `{p | p.1 = p.2}` at all 7 vertices, and takes unit `torusCoordDist 4`
    nearest-neighbor steps at all 6 edges. -/
theorem cube4_diag_not_disconnecting_mod4 :
    mod4DiagBypassPath 0 = (1, 0) ∧
    mod4DiagBypassPath 6 = (0, 1) ∧
    (∀ i : Fin 7, (mod4DiagBypassPath i).1 ≠ (mod4DiagBypassPath i).2) ∧
    (∀ j : Fin 6,
      torusCoordDist 4 (mod4DiagBypassPath j.castSucc).1 (mod4DiagBypassPath j.succ).1 +
        torusCoordDist 4 (mod4DiagBypassPath j.castSucc).2 (mod4DiagBypassPath j.succ).2 = 1) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide

end StakedFoils

end

end Aperanton.UVCompositeOperatorLocalization4D
