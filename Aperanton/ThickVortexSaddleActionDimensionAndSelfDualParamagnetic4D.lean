/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D
import Aperanton.SwapDefectSlope4D

/-!
# Thick-Vortex Saddle-Action Dimensional Scaling, `4D U(1)` Spin-Wave Decoupling, Self-Dual Toron
  Paramagnetic Anti-Screening, and Coarse-Scale `1 / 70` Equilibration (`TVSD1`–`TVSD5`)

`W = 0`: concavity of `Real.sin` on `[0, π / 4]` (Jordan's inequality), discrete ’t Hooft link
shifts and `U ↔ U⁻¹` Haar symmetrization on `Circle`, discrete Stokes cancellation on `Site4D N`,
Nielsen–Hughes spin-1 vs orbital trace identity, and rational Padé bounds on `B_sharp`.

## What this file proves

* **`TVSD1` (`spreadSaddleAction`, `latSpreadSaddleDeficit`, `spreadSaddleAction_dim4_vs_dimGe5`,
  `latSpreadSaddleDeficit_two_sided_bracket`):**
  Spreading a center twist smoothly across a `2 L^2` plane on `(L, 2L, ..., 2L)` has continuum
  saddle action `spreadSaddleAction c_cl β d L = c_cl * β * 2^(d-3) * L^(d-4)` (`= 2 * c_cl * β`
  independent of `L` at `d = 4`, vs `≥ 4 * c_cl * β * L → +∞` for `d ≥ 5`), and exact lattice
  cosine deficit `latSpreadSaddleDeficit β d L` bracketed in
  `[spreadSaddleAction 4 β d L, spreadSaddleAction (π^2 / 2) β d L]` (`[8 β, π^2 β]` at `d = 4`,
  vs `≥ 16 β L → +∞` at `d = 5`), separating `4D` from `5D`.
* **`TVSD2` (`Zt_circle_eq_spread_ymExpect4D_and_floor`, `sum_latCurl4D_plane_eq_zero`,
  `u1_harmonic_spinWave_decoupling_and_oneLoop_zero_foil`):**
  On `G = Circle` (`4D U(1)` Wilson lattice gauge theory), an exact discrete ’t Hooft link shift
  `u1SpreadConn` rewrites `Zt / wilsonPartition4D` as a `ymExpect4D Circle` expectation of a
  uniform `π / (N 0 * N 1)` phase shift on plane `(0, 1)` and yields the unconditional `L`-uniform
  lower bound `exp(-π^2 * β) ≤ Zt / Z` on `boxHalf4D L`. Around this spread background, periodic
  curls sum to zero (`∑_x (dA)_p = 0`), so harmonic spin-wave fluctuations decouple identically
  (`u1HarmonicTwistRatio β L = exp(-π^2 * β) < 1` for `0 < β`) and `subalgebraOneLoopShift2 = 0`
  (`c_1 = 0`).
* **`TVSD3` (`selfDualToron_hessian_foil_and_nielsenHughes_pos`,
  `su2_paramag_stiffness_and_corrScale_foil`):**
  The `4 × 4` Hermitian lowest-Landau spin-1 Hessian `spin1CovHessian4D B₁ B₂` has a strictly
  negative mode `2 * (B₂ - B₁) < 0` on single-plane twists (`B₂ < B₁`), is positive semidefinite
  (`0 ≤ quadForm` for all `v`) on the orthogonal self-dual toron (`B₁ = B₂ ≥ 0`), yet retains
  strictly positive Nielsen–Hughes trace `(11 / 3) * (B₁^2 + B₂^2) > 0`. On `SU2Group`,
  `su2ParamagSlope = 11 / (12 * π^2) > 0` equals `(1 / (2 * log 2)) * oneLoopBetaShift2 SU2Group`
  and drives `effStiffness su2ParamagSlope β L ≤ β_IR` for `(L : ℝ) ≥ exp((β - β_IR) / c_1)`,
  while remaining hot (`≥ (β + β_IR) / 2`) on small boxes.
* **`TVSD4`–`TVSD5` (`bar70_fourStep_contraction_and_sixtyNine_foil`,
  `su2_cold80_at_sixteen_of_thickTwistEquilibration`, `CoarseWindowThickEquilibrationHyp`,
  `su2_unboundedCold_of_coarseWindowThickEquilibration`):**
  Welds the sharp `1 / 70` contracting bar (`F_4d_sharp (1 / 70) < 1 / 70` vs `1 / 69 < F_4d_sharp
  (1 / 69)`) with thick-sector equilibration `|R_thick a - 1| ≤ ε_thick` + Peierls remainder
  `ε_thin` at coarse scale `L ≥ d_0(β)` on compact windows `[0, B]` into `UnboundedCold` for
  `SU2Group`.

## What this file does not prove

`CoarseWindowThickEquilibrationHyp` is a conditional coarse-scale hypothesis: this file does not
prove the multi-scale block-spin RG remainder bound transporting bare `SU(2)` Wilson theory at
arbitrary `β` to `SectorCold ... 0 (1 / 140)` and `ε_thick + ε_thin ≤ 1 / 281` at scale `d_0(β)`.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang-Mills mass gap is
not proved.
-/

set_option autoImplicit false

namespace Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

noncomputable section

/-! ## Section 1 (`TVSD1`): Spread-Twist Saddle Action Dimensional Scaling (`4D` vs `5D`) -/

/-- Continuum spread-twist classical saddle action on `(L, 2L, ..., 2L)` in dimension `d`:
`c_cl * β * 2^(d - 3) * L^(d - 4)`. -/
def spreadSaddleAction (c_cl β : ℝ) (d L : ℕ) : ℝ :=
  c_cl * β * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ ((d : ℤ) - 4)

/-- Lattice spread-twist cosine action deficit across `2^(d - 1) * L^d` plaquettes of a twisted
`(0, 1)` plane of area `2 * L^2` on `(L, 2L, ..., 2L)`:
`2^(d - 1) * L^d * β * (1 - cos(π / (2 * L^2)))`. -/
def latSpreadSaddleDeficit (β : ℝ) (d L : ℕ) : ℝ :=
  (2 : ℝ) ^ (d - 1) * (L : ℝ) ^ d * β * (1 - Real.cos (Real.pi / (2 * (L : ℝ) ^ 2)))

/-- **`TVSD1a` (`spreadSaddleAction_dim4_vs_dimGe5`).** At `d = 4`, `spreadSaddleAction` equals
`2 * c_cl * β` strictly independent of `L ≥ 1`, whereas for every `d ≥ 5` (`c_cl > 0`, `β > 0`) it
is at least `4 * c_cl * β * L` and diverges to `+∞` as `L → ∞`. -/
theorem spreadSaddleAction_dim4_vs_dimGe5 {c_cl β : ℝ} (hc : 0 < c_cl) (hβ : 0 < β) :
    (∀ {L : ℕ}, L ≠ 0 → spreadSaddleAction c_cl β 4 L = 2 * c_cl * β) ∧
    (∀ {d L : ℕ}, 5 ≤ d → 1 ≤ L →
      4 * c_cl * β * (L : ℝ) ≤ spreadSaddleAction c_cl β d L) ∧
    (∀ {d : ℕ}, 5 ≤ d →
      Tendsto (fun L : ℕ ↦ spreadSaddleAction c_cl β d L) atTop atTop) := by
  refine ⟨fun {L} _ ↦ ?_, fun {d L} hd hL ↦ ?_, fun {d} hd ↦ ?_⟩
  · unfold spreadSaddleAction
    norm_num
    ring
  · unfold spreadSaddleAction
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (d - 3) := by
      have hd2 : 2 ≤ d - 3 := by omega
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (d - 3) := pow_le_pow_right₀ (by norm_num) hd2
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    have hexp : ((d : ℤ) - 4) = ((d - 4 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hLp : (L : ℝ) ^ 1 ≤ (L : ℝ) ^ (d - 4) :=
      pow_le_pow_right₀ hL1 (by omega : 1 ≤ d - 4)
    rw [pow_one] at hLp
    have hcb : 0 ≤ c_cl * β := mul_nonneg hc.le hβ.le
    calc 4 * c_cl * β * (L : ℝ)
        = (c_cl * β) * 4 * (L : ℝ) := by ring
      _ ≤ (c_cl * β) * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ (d - 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hcb) hLp (by positivity) (by positivity)
  · refine tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (M / (4 * c_cl * β)))
    refine ⟨N₀, fun L hL ↦ ?_⟩
    have hL1 : 1 ≤ L := by
      have : (1 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
      have : 1 < N₀ := Nat.one_lt_cast.mp this
      omega
    have hlow : 4 * c_cl * β * (L : ℝ) ≤ spreadSaddleAction c_cl β d L := by
      unfold spreadSaddleAction
      have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (d - 3) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (d - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hexp : ((d : ℤ) - 4) = ((d - 4 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      have hLp : (L : ℝ) ≤ (L : ℝ) ^ (d - 4) := by
        simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr hL1) (by omega : 1 ≤ d - 4)
      calc 4 * c_cl * β * (L : ℝ)
          = (c_cl * β) * 4 * (L : ℝ) := by ring
        _ ≤ (c_cl * β) * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ (d - 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hLp
              (by positivity) (by positivity)
    have hM_lt : M / (4 * c_cl * β) < (L : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hL))
    have hpos4 : 0 < 4 * c_cl * β := by positivity
    have hM_le : M ≤ 4 * c_cl * β * (L : ℝ) := by
      have := (div_lt_iff₀ hpos4).mp hM_lt
      linarith
    exact le_trans hM_le hlow

private lemma jordan_sin_pi_div_four {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 4) :
    (2 * Real.sqrt 2 / Real.pi) * u ≤ Real.sin u := by
  set c : ℝ := 2 * Real.sqrt 2 / Real.pi
  set g : ℝ → ℝ := fun t ↦ Real.sin t - c * t
  have hg0 : g 0 = 0 := by simp [g]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hg_end : g (Real.pi / 4) = 0 := by
    dsimp only [g, c]
    rw [Real.sin_pi_div_four]
    field_simp [hpi_ne]
    ring
  by_contra hlt
  push Not at hlt
  have hgu_neg : g u < 0 := by dsimp only [g, c]; linarith
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (fun h ↦ by subst h; linarith)
  have hu_lt : u < Real.pi / 4 := lt_of_le_of_ne hu1 (fun h ↦ by rw [h] at hgu_neg; linarith)
  have hd : ∀ t : ℝ, HasDerivAt g (Real.cos t - c) t := fun t ↦ by
    dsimp only [g]
    have hp : HasDerivAt (fun y : ℝ ↦ c * y) c t :=
      ((hasDerivAt_id t).const_mul c).congr_deriv (by ring)
    exact (Real.hasDerivAt_sin t).sub hp
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ Real.cos t - c) hu_pos
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ Real.cos t - c) hu_lt
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
  rw [hg0, sub_zero, sub_zero] at hc₁_eq
  rw [hg_end, zero_sub] at hc₂_eq
  have hslope1 : (Real.cos c₁ - c) < 0 := by
    rw [hc₁_eq]
    exact div_neg_of_neg_of_pos hgu_neg hu_pos
  have hslope2 : 0 < (Real.cos c₂ - c) := by
    rw [hc₂_eq]
    exact div_pos (neg_pos.mpr hgu_neg) (sub_pos.mpr hu_lt)
  have hc1_lt_c2 : c₁ ≤ c₂ := le_of_lt (hc₁_mem.2.trans hc₂_mem.1)
  have hc1_Icc : c₁ ∈ Set.Icc 0 Real.pi :=
    ⟨le_of_lt hc₁_mem.1, le_of_lt (hc₁_mem.2.trans (hu_lt.trans (by linarith [Real.pi_pos])))⟩
  have hc2_Icc : c₂ ∈ Set.Icc 0 Real.pi :=
    ⟨le_of_lt (hu_pos.trans hc₂_mem.1),
      le_of_lt (hc₂_mem.2.trans (by linarith [Real.pi_pos]))⟩
  have hanti := Real.antitoneOn_cos hc1_Icc hc2_Icc hc1_lt_c2
  linarith

/-- **`TVSD1b` (`latSpreadSaddleDeficit_two_sided_bracket`).** Two-sided exact lattice cosine
bracket across all dimensions `d ≥ 3` and sides `L ≥ 1`, proving uniform `[8 β, π^2 β]` boundedness
at `d = 4` vs linear `≥ 16 β L` divergence at `d = 5`. -/
theorem latSpreadSaddleDeficit_two_sided_bracket {β : ℝ} (hβ : 0 ≤ β) :
    (∀ {d L : ℕ}, 3 ≤ d → 1 ≤ L →
      spreadSaddleAction 4 β d L ≤ latSpreadSaddleDeficit β d L ∧
      latSpreadSaddleDeficit β d L ≤ spreadSaddleAction (Real.pi ^ 2 / 2) β d L) ∧
    (∀ {d L : ℕ}, d = 4 → 1 ≤ L →
      8 * β ≤ latSpreadSaddleDeficit β d L ∧
      latSpreadSaddleDeficit β d L ≤ Real.pi ^ 2 * β) ∧
    (∀ {L : ℕ}, 1 ≤ L → 16 * β * (L : ℝ) ≤ latSpreadSaddleDeficit β 5 L) := by
  have hmain : ∀ {d L : ℕ}, 3 ≤ d → 1 ≤ L →
      spreadSaddleAction 4 β d L ≤ latSpreadSaddleDeficit β d L ∧
      latSpreadSaddleDeficit β d L ≤ spreadSaddleAction (Real.pi ^ 2 / 2) β d L := by
    intro d L hd hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL1
    have hL2_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    set u : ℝ := Real.pi / (4 * (L : ℝ) ^ 2)
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hu1 : u ≤ Real.pi / 4 := by
      dsimp only [u]
      have h4 : (4 : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by linarith
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
    have hcos_id : 1 - Real.cos (Real.pi / (2 * (L : ℝ) ^ 2)) = 2 * Real.sin u ^ 2 := by
      have h2u : Real.pi / (2 * (L : ℝ) ^ 2) = 2 * u := by dsimp only [u]; ring
      rw [h2u, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq u]
    have hsin_lb := jordan_sin_pi_div_four hu0 hu1
    have hsin_nn : 0 ≤ (2 * Real.sqrt 2 / Real.pi) * u := by positivity
    have hsin_ub : Real.sin u ≤ u := Real.sin_le hu0
    have hsin_ge0 : 0 ≤ Real.sin u := le_trans hsin_nn hsin_lb
    have hsq_lb : (1 : ℝ) / (L : ℝ) ^ 4 ≤ 2 * Real.sin u ^ 2 := by
      have h1 := pow_le_pow_left₀ hsin_nn hsin_lb 2
      have hval : 2 * ((2 * Real.sqrt 2 / Real.pi) * u) ^ 2 = (1 : ℝ) / (L : ℝ) ^ 4 := by
        dsimp only [u]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc 2 * ((2 * Real.sqrt 2 / Real.pi) * (Real.pi / (4 * (L : ℝ) ^ 2))) ^ 2
            = 2 * (Real.sqrt 2 ^ 2 / (4 * (L : ℝ) ^ 4)) := by field_simp [hpi_ne, hL_ne]; ring
          _ = 1 / (L : ℝ) ^ 4 := by rw [hs2]; field_simp [hL_ne]; ring
      linarith
    have hsq_ub : 2 * Real.sin u ^ 2 ≤ Real.pi ^ 2 / (8 * (L : ℝ) ^ 4) := by
      have h1 := pow_le_pow_left₀ hsin_ge0 hsin_ub 2
      have hval : 2 * u ^ 2 = Real.pi ^ 2 / (8 * (L : ℝ) ^ 4) := by
        dsimp only [u]; field_simp [hL_pos.ne']; ring
      linarith
    have hd_pow : (2 : ℝ) ^ (d - 1) = 4 * (2 : ℝ) ^ (d - 3) := by
      have hd1 : d - 1 = (d - 3) + 2 := by omega
      rw [hd1, pow_add]; ring
    have hL_zpow : (L : ℝ) ^ d * ((1 : ℝ) / (L : ℝ) ^ 4) = (L : ℝ) ^ ((d : ℤ) - 4) := by
      rw [mul_one_div, ← zpow_natCast (L : ℝ) d, ← zpow_natCast (L : ℝ) 4,
        ← zpow_sub₀ hL_pos.ne']
      norm_num
    unfold latSpreadSaddleDeficit spreadSaddleAction
    rw [hcos_id, hd_pow]
    have hpref_nn : 0 ≤ 4 * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ d * β := by positivity
    refine ⟨?_, ?_⟩
    · calc 4 * β * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ ((d : ℤ) - 4)
          = 4 * (2 : ℝ) ^ (d - 3) * β * ((L : ℝ) ^ d * (1 / (L : ℝ) ^ 4)) := by
              rw [hL_zpow]; ring
        _ = (4 * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ d * β) * (1 / (L : ℝ) ^ 4) := by ring
        _ ≤ (4 * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ d * β) * (2 * Real.sin u ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_lb hpref_nn
    · calc (4 * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ d * β) * (2 * Real.sin u ^ 2)
          ≤ (4 * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ d * β) * (Real.pi ^ 2 / (8 * (L : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left hsq_ub hpref_nn
        _ = (Real.pi ^ 2 / 2) * β * (2 : ℝ) ^ (d - 3) * ((L : ℝ) ^ d * (1 / (L : ℝ) ^ 4)) := by
            ring
        _ = (Real.pi ^ 2 / 2) * β * (2 : ℝ) ^ (d - 3) * (L : ℝ) ^ ((d : ℤ) - 4) := by
            rw [hL_zpow]
  refine ⟨hmain, fun {d L} hd hL ↦ ?_, fun {L} hL ↦ ?_⟩
  · subst hd
    obtain ⟨hlb, hub⟩ := hmain (d := 4) (L := L) (by omega) hL
    unfold spreadSaddleAction at hlb hub
    simp only [Nat.cast_ofNat, sub_self, zpow_zero, mul_one] at hlb hub
    norm_num at hlb hub
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hlb, _⟩ := hmain (d := 5) (L := L) (by omega) hL
    unfold spreadSaddleAction at hlb
    norm_num at hlb
    linarith

/-! ## Section 2 (`TVSD2`): `4D U(1)` Spread-Twist `ymExpect4D` Identity & Spin-Wave Decoupling -/

/-- Standard `U(1)` (`Circle`) Wilson plaquette character `Re(u)`. -/
def u1Plaq (u : Circle) : ℝ := (u : ℂ).re

private lemma u1Plaq_exp_mul (θ : ℝ) (w : Circle) :
    u1Plaq (Circle.exp θ * w) = Real.cos θ * (w : ℂ).re - Real.sin θ * (w : ℂ).im := by
  change ((Circle.exp θ * w : Circle) : ℂ).re = _
  rw [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private lemma u1Plaq_exp_mul_inv (θ : ℝ) (w : Circle) :
    u1Plaq (Circle.exp θ * w⁻¹) = Real.cos θ * (w : ℂ).re + Real.sin θ * (w : ℂ).im := by
  change ((Circle.exp θ * w⁻¹ : Circle) : ℂ).re = _
  rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_inv_eq_conj, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Temporal `ℤ_2` twist `(-1)` on plane `(0, 1)` of `Circle`. -/
def u1Twist01 : Fin 4 → Circle := fun μ ↦ if μ = 1 then -1 else 1

private def predIdx {n : ℕ} [NeZero n] (z : ZMod n) : ℝ :=
  if z = 0 then (n : ℝ) - 1 else (z.val : ℝ) - 1

private lemma predIdx_add_one {n : ℕ} [NeZero n] (z : ZMod n) :
    predIdx (z + 1) = predIdx z + if z = 0 then 1 - (n : ℝ) else 1 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    have hz0 : z = 0 := Subsingleton.elim z 0
    have hz1 : z + 1 = 0 := Subsingleton.elim (z + 1) 0
    rw [hz1, hz0]
    simp [predIdx]
  · have : Fact (1 < n) := ⟨hn2⟩
    by_cases hz : z = 0
    · subst hz
      have h1_ne : (1 : ZMod n) ≠ 0 := one_ne_zero
      simp only [zero_add, predIdx, h1_ne, ↓reduceIte, ZMod.val_one]
      ring
    · simp only [hz, ↓reduceIte]
      have hlt : z.val < n := ZMod.val_lt z
      by_cases hwrap : z.val + 1 = n
      · have hz1_0 : z + 1 = 0 := by
          rw [← ZMod.val_eq_zero, ZMod.val_add, ZMod.val_one, hwrap, Nat.mod_self]
        simp only [predIdx, hz1_0, hz, ↓reduceIte]
        have hwR : (z.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hwrap
        linarith
      · have hlt' : z.val + 1 < n := by omega
        have hval1 : (z + 1).val = z.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt']
        have hz1_ne : z + 1 ≠ 0 := by
          intro h0
          rw [← ZMod.val_eq_zero, hval1] at h0
          omega
        simp only [predIdx, hz1_ne, hz, ↓reduceIte, hval1, Nat.cast_add, Nat.cast_one]
        ring

/-- Discrete ’t Hooft spread-twist phase `φ(x, μ)` on `Link4D N` spreading `u1Twist01` uniformly
with angle `π / (N 0 * N 1)` across all `(0, 1)` plaquettes and zero curl on all other planes. -/
def u1SpreadAngle {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e : Link4D N) : ℝ :=
  let θ₀ := Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))
  if e.2 = 1 then θ₀ * predIdx (e.1 0)
  else if e.2 = 0 then (if e.1 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (e.1 1) else 0)
  else 0

private lemma shiftSite4D_same {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ μ = x μ + 1 := by
  unfold shiftSite4D
  exact Function.update_self μ (x μ + 1) x

private lemma shiftSite4D_of_ne {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N)
    {μ ν : Fin 4} (h : ν ≠ μ) :
    shiftSite4D x μ ν = x ν := by
  unfold shiftSite4D
  exact Function.update_of_ne h (x μ + 1) x

private lemma u1SpreadAngle_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) :
    u1SpreadAngle (x, (0 : Fin 4)) =
      if x 0 = 0 then -(N 0 : ℝ) * (Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))) * predIdx (x 1) else 0 := by
  unfold u1SpreadAngle
  simp

private lemma u1SpreadAngle_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) :
    u1SpreadAngle (x, (1 : Fin 4)) =
      (Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))) * predIdx (x 0) := by
  unfold u1SpreadAngle
  simp

private lemma u1SpreadAngle_of_ne {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N)
    {μ : Fin 4} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    u1SpreadAngle (x, μ) = 0 := by
  unfold u1SpreadAngle
  simp [h0, h1]

/-- Discrete ’t Hooft spread-twist `Circle` link configuration
`Ω(e) = Circle.exp (u1SpreadAngle e)`. -/
def u1SpreadConn (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (e : Link4D N) : Circle :=
  Circle.exp (u1SpreadAngle e)

private lemma circle_exp_neg (t : ℝ) : (Circle.exp t)⁻¹ = Circle.exp (-t) := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero]

private lemma circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
  exact Complex.exp_pi_mul_I

private def linkLeftShift4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (Ω U : Link4D N → G) : Link4D N → G :=
  fun e ↦ Ω e * U e

private lemma measurePreserving_linkLeftShift4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)] (Ω : Link4D N → G) :
    MeasurePreserving (linkLeftShift4D Ω) (linkHaar4D G N) (linkHaar4D G N) := by
  have hcont : Continuous (linkLeftShift4D Ω : (Link4D N → G) → (Link4D N → G)) :=
    continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)
  have hmeas : Measurable (linkLeftShift4D Ω) := hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (linkLeftShift4D Ω) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ (fun u : G ↦ Ω e * u) ⁻¹' (s e)) := by
    ext U; simp [linkLeftShift4D]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e : MeasurePreserving (fun u : G ↦ Ω e * u) (probHaar G) (probHaar G) :=
    ⟨measurable_const_mul (Ω e), probHaar_mul_left G (Ω e)⟩
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

private def linkLeftShiftHomeo
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (Ω : Link4D N → G) : (Link4D N → G) ≃ₜ (Link4D N → G) where
  toFun := linkLeftShift4D Ω
  invFun := linkLeftShift4D (fun e ↦ (Ω e)⁻¹)
  left_inv U := by ext e; simp [linkLeftShift4D]
  right_inv U := by ext e; simp [linkLeftShift4D]
  continuous_toFun := continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)
  continuous_invFun := continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

@[simp] private lemma linkLeftShiftHomeo_apply
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (Ω U : Link4D N → G) :
    linkLeftShiftHomeo G Ω U = linkLeftShift4D Ω U := rfl

private def linkInvHomeo
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Fin 4 → ℕ) : (Link4D N → G) ≃ₜ (Link4D N → G) where
  toFun U e := (U e)⁻¹
  invFun U e := (U e)⁻¹
  left_inv U := by ext e; simp
  right_inv U := by ext e; simp
  continuous_toFun := continuous_pi fun e ↦ (continuous_apply e).inv
  continuous_invFun := continuous_pi fun e ↦ (continuous_apply e).inv

@[simp] private lemma linkInvHomeo_apply
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Fin 4 → ℕ) (U : Link4D N → G) (e : Link4D N) :
    linkInvHomeo G N U e = (U e)⁻¹ := rfl

private lemma measurePreserving_linkInv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)] :
    MeasurePreserving (linkInvHomeo G N) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (linkInvHomeo G N) := (linkInvHomeo G N).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (linkInvHomeo G N) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ Inv.inv ⁻¹' (s e)) := by
    ext U; simp [linkInvHomeo]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
    ⟨measurable_inv, probHaar_inv G⟩
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

private lemma u1SpreadConn_plaquette_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → Circle) (p : Plaquette4D N) :
    timeTwist 0 u1Twist01 p * plaquetteHolonomy4D (linkLeftShift4D (u1SpreadConn N) U) p =
      (if p.2.1.1 = 0 ∧ p.2.1.2 = 1 then
        Circle.exp (Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))) else 1) *
      plaquetteHolonomy4D U p := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  dsimp only at hμν
  have hhol : plaquetteHolonomy4D (linkLeftShift4D (u1SpreadConn N) U) (x, ⟨(μ, ν), hμν⟩) =
      (u1SpreadConn N (x, μ) * u1SpreadConn N (shiftSite4D x μ, ν) *
        (u1SpreadConn N (shiftSite4D x ν, μ))⁻¹ * (u1SpreadConn N (x, ν))⁻¹) *
      plaquetteHolonomy4D U (x, ⟨(μ, ν), hμν⟩) := by
    unfold plaquetteHolonomy4D linkLeftShift4D
    apply Subtype.ext
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul]
    ring
  rw [hhol, ← mul_assoc]
  congr 1
  unfold u1SpreadConn
  rw [circle_exp_neg, circle_exp_neg, ← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_add]
  have hN0_ne : (N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N 0))
  have hN1_ne : (N 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N 1))
  set θ₀ : ℝ := Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))
  dsimp only
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hν0 : ν ≠ 0 := (ne_of_lt hμν).symm
    have h0ν : (0 : Fin 4) ≠ ν := ne_of_lt hμν
    by_cases hν1 : ν = 1
    · subst hν1
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      have ht_rhs : (if (0 : Fin 4) = 0 ∧ (1 : Fin 4) = 1 then Circle.exp θ₀ else 1) =
          Circle.exp θ₀ := by simp
      rw [ht_rhs, timeTwist_apply]
      have ha1 : u1SpreadAngle (x, (0 : Fin 4)) =
          if x 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (x 1) else 0 :=
        u1SpreadAngle_zero x
      have ha2 : u1SpreadAngle (shiftSite4D x 0, (1 : Fin 4)) = θ₀ * predIdx (x 0 + 1) := by
        rw [u1SpreadAngle_one, shiftSite4D_same]
      have ha3 : u1SpreadAngle (shiftSite4D x 1, (0 : Fin 4)) =
          if x 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (x 1 + 1) else 0 := by
        rw [u1SpreadAngle_zero, shiftSite4D_of_ne x h01, shiftSite4D_same]
      have ha4 : u1SpreadAngle (x, (1 : Fin 4)) = θ₀ * predIdx (x 0) :=
        u1SpreadAngle_one x
      rw [ha1, ha2, ha3, ha4, predIdx_add_one (x 0), predIdx_add_one (x 1)]
      by_cases hx0 : x 0 = 0
      · by_cases hx1 : x 1 = 0
        · have htw : (if (0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x 1 = 0 then u1Twist01 1 else 1) = -1 := by
            simp [hx0, hx1, u1Twist01]
          rw [htw, ← circle_exp_pi, ← Circle.exp_add]
          simp only [hx0, hx1, ↓reduceIte]
          congr 1
          have hpi_θ : (N 0 : ℝ) * (N 1 : ℝ) * θ₀ = Real.pi := by
            dsimp only [θ₀]; field_simp [hN0_ne, hN1_ne]
          rw [← hpi_θ]
          ring
        · have htw : (if (0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x 1 = 0 then u1Twist01 1 else 1) = 1 := by
            simp [hx0, hx1]
          rw [htw, one_mul]
          simp only [hx0, hx1, ↓reduceIte]
          congr 1
          ring
      · have htw : (if (0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x 1 = 0 then u1Twist01 1 else 1) = 1 := by
          simp [hx0]
        rw [htw, one_mul]
        simp only [hx0, ↓reduceIte]
        congr 1
        ring
    · have h1ν : (1 : Fin 4) ≠ ν := fun h ↦ hν1 h.symm
      have ht_rhs : (if (0 : Fin 4) = 0 ∧ ν = 1 then Circle.exp θ₀ else 1) = 1 := by simp [hν1]
      have htw : timeTwist 0 u1Twist01 (x, ⟨(0, ν), hμν⟩) = 1 := by
        rw [timeTwist_apply]; simp [u1Twist01, hν1]
      rw [ht_rhs, htw, one_mul]
      have ha1 : u1SpreadAngle (x, (0 : Fin 4)) =
          if x 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (x 1) else 0 :=
        u1SpreadAngle_zero x
      have ha2 : u1SpreadAngle (shiftSite4D x 0, ν) = 0 :=
        u1SpreadAngle_of_ne (shiftSite4D x 0) hν0 hν1
      have ha3 : u1SpreadAngle (shiftSite4D x ν, (0 : Fin 4)) =
          if x 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (x 1) else 0 := by
        rw [u1SpreadAngle_zero, shiftSite4D_of_ne x h0ν, shiftSite4D_of_ne x h1ν]
      have ha4 : u1SpreadAngle (x, ν) = 0 :=
        u1SpreadAngle_of_ne x hν0 hν1
      rw [ha1, ha2, ha3, ha4]
      have hz : (if x 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (x 1) else 0) + 0 +
          -(if x 0 = 0 then -(N 0 : ℝ) * θ₀ * predIdx (x 1) else 0) + -0 = 0 := by ring
      rw [hz, Circle.exp_zero]
  · have htw : timeTwist 0 u1Twist01 (x, ⟨(μ, ν), hμν⟩) = 1 := timeTwist_of_space 0 u1Twist01 hμ0
    have ht_rhs : (if μ = 0 ∧ ν = 1 then Circle.exp θ₀ else 1) = 1 := by simp [hμ0]
    rw [htw, ht_rhs, one_mul]
    by_cases hμ1 : μ = 1
    · subst hμ1
      have hν0 : ν ≠ 0 := fun h ↦ by subst h; exact absurd hμν (by decide)
      have hν1 : ν ≠ 1 := (ne_of_lt hμν).symm
      have h0ν : (0 : Fin 4) ≠ ν := hν0.symm
      have ha1 : u1SpreadAngle (x, (1 : Fin 4)) = θ₀ * predIdx (x 0) :=
        u1SpreadAngle_one x
      have ha2 : u1SpreadAngle (shiftSite4D x 1, ν) = 0 :=
        u1SpreadAngle_of_ne (shiftSite4D x 1) hν0 hν1
      have ha3 : u1SpreadAngle (shiftSite4D x ν, (1 : Fin 4)) = θ₀ * predIdx (x 0) := by
        rw [u1SpreadAngle_one, shiftSite4D_of_ne x h0ν]
      have ha4 : u1SpreadAngle (x, ν) = 0 :=
        u1SpreadAngle_of_ne x hν0 hν1
      rw [ha1, ha2, ha3, ha4]
      have hz : θ₀ * predIdx (x 0) + 0 + -(θ₀ * predIdx (x 0)) + -0 = 0 := by ring
      rw [hz, Circle.exp_zero]
    · have hμ_ge2 : 2 ≤ μ.val := by
        have h0 : μ.val ≠ 0 := fun h ↦ hμ0 (Fin.ext h)
        have h1 : μ.val ≠ 1 := fun h ↦ hμ1 (Fin.ext h)
        omega
      have hlt_val : μ.val < ν.val := hμν
      have hν0 : ν ≠ 0 := fun h ↦ by subst h; simp at hlt_val
      have hν1 : ν ≠ 1 := fun h ↦ by subst h; change μ.val < 1 at hlt_val; omega
      have ha1 : u1SpreadAngle (x, μ) = 0 := u1SpreadAngle_of_ne x hμ0 hμ1
      have ha2 : u1SpreadAngle (shiftSite4D x μ, ν) = 0 :=
        u1SpreadAngle_of_ne (shiftSite4D x μ) hν0 hν1
      have ha3 : u1SpreadAngle (shiftSite4D x ν, μ) = 0 :=
        u1SpreadAngle_of_ne (shiftSite4D x ν) hμ0 hμ1
      have ha4 : u1SpreadAngle (x, ν) = 0 := u1SpreadAngle_of_ne x hν0 hν1
      rw [ha1, ha2, ha3, ha4]
      have hz : (0 : ℝ) + 0 + -0 + -0 = 0 := by ring
      rw [hz, Circle.exp_zero]

/-- **`TVSD2a` (`Zt_circle_eq_spread_ymExpect4D_and_floor`).** On `G = Circle` (`4D U(1)` Wilson
lattice gauge theory):
1. `Zt Circle u1Plaq β N u1Twist01` equals `wilsonPartition4D * ymExpect4D Circle ...` of the
   uniformly spread `(0, 1)` phase shift `Circle.exp (π / (N 0 * N 1))`;
2. On `boxHalf4D L` (`0 ≤ β`, `L ≥ 1`), `U ↔ U⁻¹` symmetrization gives the unconditional
   `L`-uniform lower bound `exp(-π^2 * β) ≤ exp(-latSpreadSaddleDeficit β 4 L) ≤ Zt / Z`
   (contrasting with `4D Z_2` `e^{-c β L^2} → 0` and `5D` `e^{-c β L} → 0`). -/
theorem Zt_circle_eq_spread_ymExpect4D_and_floor :
    (∀ (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Zt Circle u1Plaq β N u1Twist01 =
        wilsonPartition4D Circle u1Plaq β N *
          ymExpect4D Circle u1Plaq β N (fun U ↦
            Real.exp (β * ∑ p : Plaquette4D N,
              if p.2.1.1 = 0 ∧ p.2.1.2 = 1 then
                u1Plaq (Circle.exp (Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))) *
                    plaquetteHolonomy4D U p) -
                  u1Plaq (plaquetteHolonomy4D U p)
              else 0))) ∧
    (∀ {β : ℝ}, 0 ≤ β → ∀ (L : ℕ) [NeZero L],
      Real.exp (-Real.pi ^ 2 * β) ≤
        Real.exp (-latSpreadSaddleDeficit β 4 L) ∧
      Real.exp (-latSpreadSaddleDeficit β 4 L) ≤
        Zt Circle u1Plaq β (boxHalf4D L) u1Twist01 /
          wilsonPartition4D Circle u1Plaq β (boxHalf4D L)) := by
  have hu1_cont : Continuous u1Plaq := Complex.continuous_re.comp continuous_subtype_val
  have hpart1 : ∀ (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Zt Circle u1Plaq β N u1Twist01 =
        wilsonPartition4D Circle u1Plaq β N *
          ymExpect4D Circle u1Plaq β N (fun U ↦
            Real.exp (β * ∑ p : Plaquette4D N,
              if p.2.1.1 = 0 ∧ p.2.1.2 = 1 then
                u1Plaq (Circle.exp (Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))) *
                    plaquetteHolonomy4D U p) -
                  u1Plaq (plaquetteHolonomy4D U p)
              else 0)) := by
    intro β N _
    have hZ : 0 < wilsonPartition4D Circle u1Plaq β N :=
      wilsonPartition4D_pos Circle hu1_cont β N
    unfold ymExpect4D
    rw [mul_div_cancel₀ _ hZ.ne']
    unfold Zt twPartition twBoltzmann
    set me := linkLeftShiftHomeo Circle (u1SpreadConn N)
    have hmp : MeasurePreserving me (linkHaar4D Circle N) (linkHaar4D Circle N) :=
      measurePreserving_linkLeftShift4D Circle N (u1SpreadConn N)
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [me, linkLeftShiftHomeo_apply]
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [← Real.exp_add]
    congr 1
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [u1SpreadConn_plaquette_eq U p]
    split_ifs <;> simp
  refine ⟨hpart1, fun {β} hβ L _ ↦ ?_⟩
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hub := ((latSpreadSaddleDeficit_two_sided_bracket hβ).2.1 rfl hL1).2
  have hexp_lb : Real.exp (-Real.pi ^ 2 * β) ≤ Real.exp (-latSpreadSaddleDeficit β 4 L) :=
    Real.exp_le_exp.mpr (by linarith)
  refine ⟨hexp_lb, ?_⟩
  set N := boxHalf4D L
  have hZ : 0 < wilsonPartition4D Circle u1Plaq β N :=
    wilsonPartition4D_pos Circle hu1_cont β N
  rw [hpart1 β N, mul_div_cancel_left₀ _ hZ.ne']
  set θ₀ : ℝ := Real.pi / ((N 0 : ℝ) * (N 1 : ℝ))
  have hθ0 : θ₀ = Real.pi / (2 * (L : ℝ) ^ 2) := by
    dsimp only [θ₀, N, boxHalf4D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    ring
  set f : (Link4D N → Circle) → ℝ := fun U ↦
    Real.exp (β * ∑ p : Plaquette4D N,
      if p.2.1.1 = 0 ∧ p.2.1.2 = 1 then
        u1Plaq (Circle.exp θ₀ * plaquetteHolonomy4D U p) - u1Plaq (plaquetteHolonomy4D U p)
      else 0)
  -- Symmetrize under link inversion `U ↦ U⁻¹`
  set invE := linkInvHomeo Circle N
  have hmp_inv : MeasurePreserving invE (linkHaar4D Circle N) (linkHaar4D Circle N) :=
    measurePreserving_linkInv Circle N
  have hhol_inv : ∀ (U : Link4D N → Circle) (p : Plaquette4D N),
      plaquetteHolonomy4D (invE U) p = (plaquetteHolonomy4D U p)⁻¹ := by
    intro U p
    rcases p with ⟨x, ⟨⟨μ, ν⟩, _⟩⟩
    unfold plaquetteHolonomy4D
    simp only [invE, linkInvHomeo_apply]
    apply Subtype.ext
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul]
  have hu1_inv : ∀ u : Circle, u1Plaq u⁻¹ = u1Plaq u := by
    intro u
    unfold u1Plaq
    rw [Circle.coe_inv_eq_conj, Complex.conj_re]
  have hboltz_inv : ∀ U : Link4D N → Circle,
      wilsonBoltzmann4D u1Plaq β (invE U) = wilsonBoltzmann4D u1Plaq β U := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hhol_inv, hu1_inv]
  have hf_cont : Continuous f := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_))
    by_cases hp : p.2.1.1 = 0 ∧ p.2.1.2 = 1
    · simp only [hp, and_self, ↓reduceIte]
      exact (hu1_cont.comp (continuous_const.mul (continuous_plaquetteHolonomy4D Circle p))).sub
        (hu1_cont.comp (continuous_plaquetteHolonomy4D Circle p))
    · simp only [hp, ↓reduceIte]; exact continuous_const
  have hInt_f : Integrable (fun U ↦ wilsonBoltzmann4D u1Plaq β U * f U) (linkHaar4D Circle N) :=
    integrable_continuous_linkHaar4D Circle
      ((continuous_wilsonBoltzmann4D Circle hu1_cont β).mul hf_cont)
  have hInt_finv : Integrable (fun U ↦ wilsonBoltzmann4D u1Plaq β U * f (invE U))
      (linkHaar4D Circle N) :=
    integrable_continuous_linkHaar4D Circle
      ((continuous_wilsonBoltzmann4D Circle hu1_cont β).mul (hf_cont.comp invE.continuous))
  have heq_inv : (∫ U, wilsonBoltzmann4D u1Plaq β U * f U ∂(linkHaar4D Circle N)) =
      ∫ U, wilsonBoltzmann4D u1Plaq β U * f (invE U) ∂(linkHaar4D Circle N) := by
    conv_lhs => rw [← hmp_inv.map_eq, invE.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [hboltz_inv]
  -- Pointwise bound `(f U + f (invE U)) / 2 ≥ exp (-latSpreadSaddleDeficit β 4 L)`
  have hcard_01 : ((Finset.univ : Finset (Plaquette4D N)).filter
      (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1)).card = 8 * L ^ 4 := by
    have hfilt_eq : (Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1) =
        (Finset.univ : Finset (Site4D N)).map
          ⟨fun x : Site4D N ↦ (x, ⟨(0, 1), by decide⟩),
           fun x y h ↦ congrArg Prod.fst h⟩ := by
      ext ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨y, hy⟩
        cases hy
        exact ⟨rfl, rfl⟩
    rw [hfilt_eq, Finset.card_map, Finset.card_univ, card_site4D]
    simp [Fin.prod_univ_four, N, boxHalf4D]
    ring
  have hpt : ∀ U : Link4D N → Circle,
      Real.exp (-latSpreadSaddleDeficit β 4 L) ≤ (f U + f (invE U)) / 2 := by
    intro U
    set A : ℝ := β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
        (fun p ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
      (Real.cos θ₀ - 1) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re
    set B : ℝ := -β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
        (fun p ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
      Real.sin θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).im
    have hfU : f U = Real.exp (A + B) := by
      dsimp only [f, A, B]
      congr 1
      rw [← Finset.sum_filter]
      have hterm : ∀ p : Plaquette4D N,
          u1Plaq (Circle.exp θ₀ * plaquetteHolonomy4D U p) - u1Plaq (plaquetteHolonomy4D U p) =
            (Real.cos θ₀ - 1) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re -
              Real.sin θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).im := by
        intro p
        rw [u1Plaq_exp_mul]
        change Real.cos θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).re -
            Real.sin θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).im -
            ((plaquetteHolonomy4D U p : Circle) : ℂ).re = _
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
      ring
    have hfinvU : f (invE U) = Real.exp (A - B) := by
      dsimp only [f, A, B]
      congr 1
      rw [← Finset.sum_filter]
      have hterm : ∀ p : Plaquette4D N,
          u1Plaq (Circle.exp θ₀ * plaquetteHolonomy4D (invE U) p) -
              u1Plaq (plaquetteHolonomy4D (invE U) p) =
            (Real.cos θ₀ - 1) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re +
              Real.sin θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).im := by
        intro p
        rw [hhol_inv, hu1_inv, u1Plaq_exp_mul_inv]
        change Real.cos θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).re +
            Real.sin θ₀ * ((plaquetteHolonomy4D U p : Circle) : ℂ).im -
            ((plaquetteHolonomy4D U p : Circle) : ℂ).re = _
        ring
      simp_rw [hterm, Finset.sum_add_distrib, mul_add]
      ring
    have hcosh : Real.exp A ≤ (Real.exp (A + B) + Real.exp (A - B)) / 2 := by
      have hsq : 0 ≤ Real.exp (-B) * (Real.exp B - 1) ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hexp_id : Real.exp (-B) * (Real.exp B - 1) ^ 2 = Real.exp B + Real.exp (-B) - 2 := by
        have h1 : Real.exp (-B) * Real.exp B = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have h2 : Real.exp (-B) * (Real.exp B * Real.exp B) = Real.exp B := by
          rw [← mul_assoc, h1, one_mul]
        calc Real.exp (-B) * (Real.exp B - 1) ^ 2
            = Real.exp (-B) * (Real.exp B * Real.exp B) - 2 * (Real.exp (-B) * Real.exp B) +
                Real.exp (-B) := by ring
          _ = Real.exp B + Real.exp (-B) - 2 := by rw [h2, h1]; ring
      have hb2 : 2 ≤ Real.exp B + Real.exp (-B) := by linarith
      rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, ← mul_add]
      have hA_pos : 0 ≤ Real.exp A := (Real.exp_pos A).le
      nlinarith
    have hA_lb : -latSpreadSaddleDeficit β 4 L ≤ A := by
      have hcos_le1 : Real.cos θ₀ ≤ 1 := Real.cos_le_one θ₀
      have h1_sub_nn : 0 ≤ 1 - Real.cos θ₀ := by linarith
      have hre_le1 : ∀ p : Plaquette4D N, ((plaquetteHolonomy4D U p : Circle) : ℂ).re ≤ 1 :=
        fun p ↦ by
          have hnorm : ‖((plaquetteHolonomy4D U p : Circle) : ℂ)‖ = 1 :=
            Circle.norm_coe (plaquetteHolonomy4D U p)
          linarith [Complex.re_le_norm ((plaquetteHolonomy4D U p : Circle) : ℂ)]
      have hsum_ge : ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
            (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
          (Real.cos θ₀ - 1) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re ≥
          (8 * (L : ℝ) ^ 4) * (Real.cos θ₀ - 1) := by
        have hle : ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
              (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
            (1 - Real.cos θ₀) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re ≤
            ∑ _p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
              (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
            (1 - Real.cos θ₀) :=
          Finset.sum_le_sum fun p _ ↦ by
            simpa using mul_le_mul_of_nonneg_left (hre_le1 p) h1_sub_nn
        rw [Finset.sum_const, hcard_01, nsmul_eq_mul] at hle
        push_cast at hle
        have hneg : ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
              (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
            (Real.cos θ₀ - 1) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re =
          -∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
              (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1),
            (1 - Real.cos θ₀) * ((plaquetteHolonomy4D U p : Circle) : ℂ).re := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have hdef_eq : -latSpreadSaddleDeficit β 4 L =
          β * ((8 * (L : ℝ) ^ 4) * (Real.cos θ₀ - 1)) := by
        unfold latSpreadSaddleDeficit
        rw [← hθ0]
        norm_num
        ring
      rw [hdef_eq]
      exact mul_le_mul_of_nonneg_left hsum_ge hβ
    rw [hfU, hfinvU]
    exact le_trans (Real.exp_le_exp.mpr hA_lb) hcosh
  -- Integrate `hpt` against `wilsonBoltzmann4D / Z`
  unfold ymExpect4D
  rw [le_div_iff₀ hZ]
  have hhalf_int : (∫ U, wilsonBoltzmann4D u1Plaq β U * f U ∂(linkHaar4D Circle N)) =
      ∫ U, wilsonBoltzmann4D u1Plaq β U * ((f U + f (invE U)) / 2) ∂(linkHaar4D Circle N) := by
    have hfun : (fun U ↦ wilsonBoltzmann4D u1Plaq β U * ((f U + f (invE U)) / 2)) =
        fun U ↦ (1 / 2 : ℝ) * (wilsonBoltzmann4D u1Plaq β U * f U +
          wilsonBoltzmann4D u1Plaq β U * f (invE U)) := by
      funext U; ring
    rw [hfun, integral_const_mul, integral_add hInt_f hInt_finv, ← heq_inv]
    ring
  rw [hhalf_int]
  have hconst_int : Real.exp (-latSpreadSaddleDeficit β 4 L) * wilsonPartition4D Circle u1Plaq β N =
      ∫ U, wilsonBoltzmann4D u1Plaq β U * Real.exp (-latSpreadSaddleDeficit β 4 L)
        ∂(linkHaar4D Circle N) := by
    unfold wilsonPartition4D
    rw [mul_comm, ← integral_mul_const]
  rw [hconst_int]
  refine integral_mono_ae
    ((integrable_continuous_linkHaar4D Circle
      (continuous_wilsonBoltzmann4D Circle hu1_cont β)).mul_const _)
    (((hInt_f.add hInt_finv).const_mul (1 / 2 : ℝ)).congr
      (Filter.Eventually.of_forall fun U ↦ by simp only [Pi.add_apply]; ring))
    (Filter.Eventually.of_forall fun U ↦
      mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos u1Plaq β U).le)

/-- Discrete lattice 1-form curl `(dA)_p` on `Plaquette4D N`. -/
def latCurl4D {N : Fin 4 → ℕ} (A : Link4D N → ℝ) (p : Plaquette4D N) : ℝ :=
  A (p.1, p.2.1.1) + A (shiftSite4D p.1 p.2.1.1, p.2.1.2) -
    A (shiftSite4D p.1 p.2.1.2, p.2.1.1) - A (p.1, p.2.1.2)

/-- **`TVSD2b` (`sum_latCurl4D_plane_eq_zero`).** Discrete Stokes cancellation on the 4-torus: for
every periodic potential `A : Link4D N → ℝ` and every plane `(μ, ν)`, the sum of `latCurl4D A` over
all sites `x : Site4D N` vanishes identically. -/
theorem sum_latCurl4D_plane_eq_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A : Link4D N → ℝ)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (∑ x : Site4D N, latCurl4D A (x, ⟨(μ, ν), hμν⟩)) = 0 := by
  let shiftEquiv (α : Fin 4) : Site4D N ≃ Site4D N :=
    { toFun := fun x ↦ shiftSite4D x α
      invFun := fun x ↦ Function.update x α (x α - 1)
      left_inv := fun x ↦ by
        ext γ; unfold shiftSite4D
        by_cases h : γ = α
        · subst h; simp
        · simp [h]
      right_inv := fun x ↦ by
        ext γ; unfold shiftSite4D
        by_cases h : γ = α
        · subst h; simp
        · simp [h] }
  unfold latCurl4D
  dsimp only
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ x : Site4D N, A (shiftSite4D x μ, ν)) = ∑ x : Site4D N, A (x, ν) :=
    Equiv.sum_comp (shiftEquiv μ) (fun y ↦ A (y, ν))
  have hs2 : (∑ x : Site4D N, A (shiftSite4D x ν, μ)) = ∑ x : Site4D N, A (x, μ) :=
    Equiv.sum_comp (shiftEquiv ν) (fun y ↦ A (y, μ))
  rw [hs1, hs2]
  ring

/-- Harmonic `4D U(1)` spin-wave twist ratio `exp(-π^2 * β)` on `boxHalf4D L` (`8 L^4` plaquettes,
spread angle `π / (2 L^2)`). -/
def u1HarmonicTwistRatio (β : ℝ) (_L : ℕ) : ℝ :=
  Real.exp (-Real.pi ^ 2 * β)

/-- **`TVSD2c` (`u1_harmonic_spinWave_decoupling_and_oneLoop_zero_foil`).** Around the `4D` spread
twist `θ₀ = π / (2 * L^2)` on `boxHalf4D L`, the quadratic harmonic spin-wave action decouples
identically from every periodic fluctuation `A : Link4D (boxHalf4D L) → ℝ`, leaving the `A`- and
`L`-independent Boltzmann ratio `u1HarmonicTwistRatio β L = exp(-π^2 * β) < 1` (`0 < β`),
paired with `subalgebraOneLoopShift2 = 0` (`c_1 = 0`) on every commutative Lie subalgebra. -/
theorem u1_harmonic_spinWave_decoupling_and_oneLoop_zero_foil :
    (∀ (β : ℝ) (L : ℕ) [NeZero L] (A : Link4D (boxHalf4D L) → ℝ),
      let θ₀ := Real.pi / (2 * (L : ℝ) ^ 2)
      Real.exp (-(β / 2) * ∑ x : Site4D (boxHalf4D L),
          (θ₀ + latCurl4D A (x, ⟨(0, 1), by decide⟩)) ^ 2) /
        Real.exp (-(β / 2) * ∑ x : Site4D (boxHalf4D L),
          (latCurl4D A (x, ⟨(0, 1), by decide⟩)) ^ 2) =
        u1HarmonicTwistRatio β L) ∧
    (∀ {β : ℝ}, 0 < β → ∀ L : ℕ, u1HarmonicTwistRatio β L < 1) ∧
    (∀ {d k : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      (∀ X ∈ V, ∀ Y ∈ V, X * Y = Y * X) →
      ∀ (e : Fin k → V) {X : Matrix (Fin d) (Fin d) ℂ}, X ∈ V →
        subalgebraOneLoopShift2 V e X = 0) := by
  refine ⟨fun β L _ A ↦ ?_, fun {β} hβ L ↦ ?_,
    (abelian_vs_simple_oneLoopShift_foil SU2Group su2IsCompactConnectedSimpleLieGroup).1⟩
  · intro θ₀
    rw [← Real.exp_sub]
    unfold u1HarmonicTwistRatio
    congr 1
    have hcard_nat : Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
      rw [card_site4D]
      simp [Fin.prod_univ_four, boxHalf4D]
      ring
    have hcard : (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
      exact_mod_cast hcard_nat
    have hexp : (∑ x : Site4D (boxHalf4D L),
          (θ₀ + latCurl4D A (x, ⟨(0, 1), by decide⟩)) ^ 2) =
        (8 * (L : ℝ) ^ 4) * θ₀ ^ 2 + 2 * θ₀ *
          (∑ x : Site4D (boxHalf4D L), latCurl4D A (x, ⟨(0, 1), by decide⟩)) +
        ∑ x : Site4D (boxHalf4D L), (latCurl4D A (x, ⟨(0, 1), by decide⟩)) ^ 2 := by
      have hpt : ∀ x : Site4D (boxHalf4D L),
          (θ₀ + latCurl4D A (x, ⟨(0, 1), by decide⟩)) ^ 2 =
            θ₀ ^ 2 + 2 * θ₀ * latCurl4D A (x, ⟨(0, 1), by decide⟩) +
              (latCurl4D A (x, ⟨(0, 1), by decide⟩)) ^ 2 := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hcard]
    rw [hexp, sum_latCurl4D_plane_eq_zero, mul_zero, add_zero]
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    dsimp only [θ₀]
    field_simp [hL_ne]
    ring
  · unfold u1HarmonicTwistRatio
    rw [Real.exp_lt_one_iff]
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    nlinarith

/-! ## Section 3 (`TVSD3`): Self-Dual Toron Non-Negative Hessian Foil & Paramagnetic Stiffness -/

/-- `4 × 4` Hermitian lowest-Landau spin-1 Hessian matrix on `ℂ^4` in orthogonal color-magnetic
fluxes `(B₁, B₂)` on planes `(0, 1)` and `(2, 3)`. -/
def spin1CovHessian4D (B₁ B₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((B₁ + B₂ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (((2 * B₁ : ℝ) : ℂ) * Complex.I) • (lorentzSpin1Gen 0 1).map Complex.ofReal +
    (((2 * B₂ : ℝ) : ℂ) * Complex.I) • (lorentzSpin1Gen 2 3).map Complex.ofReal

/-- **`TVSD3a` (`selfDualToron_hessian_foil_and_nielsenHughes_pos`).**
1. Orthogonal spin-1 generators commute trivially: `lorentzSpin1Gen 0 1 * lorentzSpin1Gen 2 3 = 0`,
   and `spin1CovHessian4D B₁ B₂` is Hermitian;
2. Exact sum-of-squares polarization formula for `(star v ⬝ᵥ (spin1CovHessian4D B₁ B₂ *ᵥ v)).re`;
3. **Single-plane instability (`B₂ < B₁`):** `v = ![1, Complex.I, 0, 0]` has quadratic form
   `2 * (B₂ - B₁) < 0` (Savvidy chromomagnetic saddle, `§9AN.4` / `58.6 (F4)`);
4. **Orthogonal self-dual toron (`B₁ = B₂ ≥ 0`, `n_{01} = n_{23} = 1`):** `0 ≤ quadForm` for
   **every** `v : Fin 4 → ℂ` (`§9AO.2`, zero negative Hessian modes!);
5. **Nielsen–Hughes paramagnetic anti-screening:** `-(1/2) Tr((2 B₁ J^{01} + 2 B₂ J^{23})^2) -
   (1/3)(B₁^2 + B₂^2) = (11 / 3) * (B₁^2 + B₂^2)`, strictly positive at `B₁ = B₂ = B > 0`. -/
theorem selfDualToron_hessian_foil_and_nielsenHughes_pos :
    lorentzSpin1Gen 0 1 * lorentzSpin1Gen 2 3 = 0 ∧
    (∀ B₁ B₂ : ℝ, (spin1CovHessian4D B₁ B₂).IsHermitian) ∧
    (∀ (B₁ B₂ : ℝ) (v : Fin 4 → ℂ),
      (star v ⬝ᵥ (spin1CovHessian4D B₁ B₂ *ᵥ v)).re =
        (B₂ - B₁) * (Complex.normSq (v 0 - Complex.I * v 1) / 2) +
        (B₁ - B₂) * (Complex.normSq (v 2 - Complex.I * v 3) / 2) +
        (3 * B₁ + B₂) * (Complex.normSq (v 0 + Complex.I * v 1) / 2) +
        (B₁ + 3 * B₂) * (Complex.normSq (v 2 + Complex.I * v 3) / 2)) ∧
    (∀ {B₁ B₂ : ℝ}, B₂ < B₁ →
      ∃ v : Fin 4 → ℂ, (star v ⬝ᵥ (spin1CovHessian4D B₁ B₂ *ᵥ v)).re < 0) ∧
    (∀ {B : ℝ}, 0 ≤ B → ∀ v : Fin 4 → ℂ,
      0 ≤ (star v ⬝ᵥ (spin1CovHessian4D B B *ᵥ v)).re) ∧
    (∀ B₁ B₂ : ℝ,
      -(1 / 2 : ℝ) * Matrix.trace
          ((((2 * B₁ : ℝ) • lorentzSpin1Gen 0 1 + (2 * B₂ : ℝ) • lorentzSpin1Gen 2 3) *
            ((2 * B₁ : ℝ) • lorentzSpin1Gen 0 1 + (2 * B₂ : ℝ) • lorentzSpin1Gen 2 3))) -
        (1 / 3 : ℝ) * (B₁ ^ 2 + B₂ ^ 2) =
        (11 / 3 : ℝ) * (B₁ ^ 2 + B₂ ^ 2)) := by
  have horth : lorentzSpin1Gen 0 1 * lorentzSpin1Gen 2 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, lorentzSpin1Gen]
  have hherm : ∀ B₁ B₂ : ℝ, (spin1CovHessian4D B₁ B₂).IsHermitian := by
    intro B₁ B₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spin1CovHessian4D, Matrix.conjTranspose_apply, lorentzSpin1Gen]
  have hquad : ∀ (B₁ B₂ : ℝ) (v : Fin 4 → ℂ),
      (star v ⬝ᵥ (spin1CovHessian4D B₁ B₂ *ᵥ v)).re =
        (B₂ - B₁) * (Complex.normSq (v 0 - Complex.I * v 1) / 2) +
        (B₁ - B₂) * (Complex.normSq (v 2 - Complex.I * v 3) / 2) +
        (3 * B₁ + B₂) * (Complex.normSq (v 0 + Complex.I * v 1) / 2) +
        (B₁ + 3 * B₂) * (Complex.normSq (v 2 + Complex.I * v 3) / 2) := by
    intro B₁ B₂ v
    have hm0 : (spin1CovHessian4D B₁ B₂ *ᵥ v) 0 =
        ((B₁ + B₂ : ℝ) : ℂ) * v 0 + ((2 * B₁ : ℝ) : ℂ) * Complex.I * v 1 := by
      simp only [mulVec, dotProduct, spin1CovHessian4D, lorentzSpin1Gen, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.of_apply, smul_eq_mul]
      norm_num
    have hm1 : (spin1CovHessian4D B₁ B₂ *ᵥ v) 1 =
        -(((2 * B₁ : ℝ) : ℂ) * Complex.I * v 0) + ((B₁ + B₂ : ℝ) : ℂ) * v 1 := by
      simp only [mulVec, dotProduct, spin1CovHessian4D, lorentzSpin1Gen, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.of_apply, smul_eq_mul]
      norm_num
    have hm2 : (spin1CovHessian4D B₁ B₂ *ᵥ v) 2 =
        ((B₁ + B₂ : ℝ) : ℂ) * v 2 + ((2 * B₂ : ℝ) : ℂ) * Complex.I * v 3 := by
      simp only [mulVec, dotProduct, spin1CovHessian4D, lorentzSpin1Gen, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.of_apply, smul_eq_mul]
      norm_num
    have hm3 : (spin1CovHessian4D B₁ B₂ *ᵥ v) 3 =
        -(((2 * B₂ : ℝ) : ℂ) * Complex.I * v 2) + ((B₁ + B₂ : ℝ) : ℂ) * v 3 := by
      simp only [mulVec, dotProduct, spin1CovHessian4D, lorentzSpin1Gen, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.of_apply, smul_eq_mul]
      norm_num
    rw [dotProduct, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    simp only [Pi.star_apply, Complex.star_def, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨horth, hherm, hquad, fun {B₁ B₂} hlt ↦ ?_, fun {B} hB v ↦ ?_, fun B₁ B₂ ↦ ?_⟩
  · refine ⟨![1, Complex.I, 0, 0], ?_⟩
    rw [hquad B₁ B₂ ![1, Complex.I, 0, 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]
    linarith
  · rw [hquad B B v]
    have hn1 : 0 ≤ Complex.normSq (v 0 + Complex.I * v 1) := Complex.normSq_nonneg _
    have hn2 : 0 ≤ Complex.normSq (v 2 + Complex.I * v 3) := Complex.normSq_nonneg _
    nlinarith
  · have htr : Matrix.trace
        ((((2 * B₁ : ℝ) • lorentzSpin1Gen 0 1 + (2 * B₂ : ℝ) • lorentzSpin1Gen 2 3) *
          ((2 * B₁ : ℝ) • lorentzSpin1Gen 0 1 + (2 * B₂ : ℝ) • lorentzSpin1Gen 2 3))) =
        -8 * (B₁ ^ 2 + B₂ ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, lorentzSpin1Gen, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_four,
        Fin.isValue, and_self, ↓reduceIte]
      norm_num
      ring
    rw [htr]
    ring

/-- One-loop `SU(2)` paramagnetic stiffness slope `11 / (12 * π^2)` (`DOSSIER_F` §3.2). -/
def su2ParamagSlope : ℝ := 11 / (12 * Real.pi ^ 2)

/-- Effective scale-dependent stiffness `β - c₁ * log L` at side `L`. -/
def effStiffness (c₁ β : ℝ) (L : ℕ) : ℝ := β - c₁ * Real.log (L : ℝ)

/-- **`TVSD3b` (`su2_paramag_stiffness_and_corrScale_foil`).**
1. `0 < su2ParamagSlope` and `su2ParamagSlope * Real.log 2 = (1 / 2) * oneLoopBetaShift2 SU2Group
   su2IsCompactConnectedSimpleLieGroup`;
2. `U(1)` (`c₁ = 0`): `effStiffness 0 β L = β` for all `L`;
3. `SU(2)` (`c₁ = su2ParamagSlope`): for `(L : ℝ) ≥ exp((β - β_IR) / su2ParamagSlope)` (`1 ≤ L`),
   `effStiffness su2ParamagSlope β L ≤ β_IR`, whereas in the small-box regime
   `1 ≤ (L : ℝ) ≤ exp((β - β_IR) / (2 * su2ParamagSlope))` (`β_IR < β`),
   `effStiffness su2ParamagSlope β L ≥ (β + β_IR) / 2 > β_IR`. -/
theorem su2_paramag_stiffness_and_corrScale_foil :
    0 < su2ParamagSlope ∧
    su2ParamagSlope * Real.log 2 =
      (1 / 2 : ℝ) * oneLoopBetaShift2 SU2Group su2IsCompactConnectedSimpleLieGroup ∧
    (∀ β : ℝ, ∀ L : ℕ, effStiffness 0 β L = β) ∧
    (∀ {β β_IR : ℝ} {L : ℕ}, 1 ≤ L →
      Real.exp ((β - β_IR) / su2ParamagSlope) ≤ (L : ℝ) →
      effStiffness su2ParamagSlope β L ≤ β_IR) ∧
    (∀ {β β_IR : ℝ} {L : ℕ}, β_IR < β → 1 ≤ L →
      (L : ℝ) ≤ Real.exp ((β - β_IR) / (2 * su2ParamagSlope)) →
      (β + β_IR) / 2 ≤ effStiffness su2ParamagSlope β L ∧
      β_IR < effStiffness su2ParamagSlope β L) := by
  have hc1_pos : 0 < su2ParamagSlope := by unfold su2ParamagSlope; positivity
  refine ⟨hc1_pos, ?_, fun β L ↦ by simp [effStiffness],
    fun {β β_IR L} _ hL_ge ↦ ?_, fun {β β_IR L} hlt hL1 hL_le ↦ ?_⟩
  · unfold su2ParamagSlope oneLoopBetaShift2
    rw [killingRatio_su2_eq_kappaFund.1]
    ring
  · unfold effStiffness
    have hlog := Real.log_le_log (Real.exp_pos _) hL_ge
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hc1_pos.le
    rw [mul_div_cancel₀ _ hc1_pos.ne'] at hmul
    linarith
  · unfold effStiffness
    have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hL1)
    have hlog := Real.log_le_log hL_pos hL_le
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hc1_pos.le
    have hval : su2ParamagSlope * ((β - β_IR) / (2 * su2ParamagSlope)) = (β - β_IR) / 2 := by
      field_simp [hc1_pos.ne']
    rw [hval] at hmul
    exact ⟨by linarith, by linarith⟩

/-! ## Section 4 (`TVSD4`–`TVSD5`): Sharp `1 / 70` Bar & Coarse-Scale `SU(2)` `(UNB)` Weld -/

private lemma F_4d_sharp_le_of_le_rat {A b u1 u2 u3 u4 : ℝ}
    (hA0 : 0 ≤ A) (hAb : A ≤ b)
    (hb_ub : b ≤ 2 / 5) (hu1 : SwapDefectChain.B_rat_ub b ≤ u1)
    (hq2_ub : 2 * b + u1 ≤ 2 / 5) (hu2 : SwapDefectChain.B_rat_ub (2 * b + u1) ≤ u2)
    (hq1_ub : 2 * (2 * b + u1) + (2 * u1 + u2) ≤ 2 / 5)
    (hu3 : SwapDefectChain.B_rat_ub (2 * (2 * b + u1) + (2 * u1 + u2)) ≤ u3)
    (hq0_ub : 2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3) ≤ 2 / 5)
    (hu4 : SwapDefectChain.B_rat_ub
      (2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3)) ≤ u4) :
    SwapDefectChain.q0_4d A ≤ 2 / 5 ∧
    SwapDefectChain.q0_4d A ≤ Real.log 2 ∧
    SwapDefectSpine.F_4d_sharp A ≤ 2 * (2 * (2 * u1 + u2) + u3) + u4 := by
  have hb_step : ∀ {x r u : ℝ}, 0 ≤ x → x ≤ r → r ≤ 2 / 5 →
      SwapDefectChain.B_rat_ub r ≤ u → SwapDefectSpine.B_sharp x ≤ u := by
    intro x r u hx0 hxr hr25 hru
    have hr_log2 : r ≤ Real.log 2 := le_trans hr25 SwapDefectChain.two_fifths_lt_log_two.le
    exact le_trans (SwapDefectSpine.B_sharp_mono hx0 hxr hr_log2)
      (le_trans (SwapDefectChain.B_sharp_le_B_rat_ub (le_trans hx0 hxr) hr25) hru)
  have h1 : SwapDefectSpine.B_sharp A ≤ u1 := hb_step hA0 hAb hb_ub hu1
  have hq2_nn : 0 ≤ SwapDefectChain.q2_2d A := by
    unfold SwapDefectChain.q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg A]
  have hq2 : SwapDefectChain.q2_2d A ≤ 2 * b + u1 := by
    unfold SwapDefectChain.q2_2d; linarith
  have h2 : SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) ≤ u2 :=
    hb_step hq2_nn hq2 hq2_ub hu2
  set c1 := 2 * u1 + u2
  have hc1 : SwapDefectChain.F_2d_sharp A ≤ c1 := by
    unfold SwapDefectChain.F_2d_sharp; linarith
  have hq1_nn : 0 ≤ SwapDefectChain.q1_3d A := by
    unfold SwapDefectChain.q1_3d SwapDefectChain.F_2d_sharp
    linarith [hq2_nn, SwapDefectSpine.B_sharp_nonneg A,
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A)]
  have hq1 : SwapDefectChain.q1_3d A ≤ 2 * (2 * b + u1) + c1 := by
    unfold SwapDefectChain.q1_3d; linarith
  have h3 : SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d A) ≤ u3 :=
    hb_step hq1_nn hq1 hq1_ub hu3
  set c2 := 2 * c1 + u3
  have hc2 : SwapDefectChain.F_3d_sharp A ≤ c2 := by
    unfold SwapDefectChain.F_3d_sharp; linarith
  have hq0_nn : 0 ≤ SwapDefectChain.q0_4d A := by
    unfold SwapDefectChain.q0_4d SwapDefectChain.F_3d_sharp SwapDefectChain.F_2d_sharp
    linarith [hq1_nn, SwapDefectSpine.B_sharp_nonneg A,
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A),
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d A)]
  have hq0 : SwapDefectChain.q0_4d A ≤ 2 * (2 * (2 * b + u1) + c1) + c2 := by
    unfold SwapDefectChain.q0_4d; linarith
  have h4 : SwapDefectSpine.B_sharp (SwapDefectChain.q0_4d A) ≤ u4 :=
    hb_step hq0_nn hq0 hq0_ub hu4
  have hq0_25 : SwapDefectChain.q0_4d A ≤ 2 / 5 := le_trans hq0 hq0_ub
  refine ⟨hq0_25, le_trans hq0_25 SwapDefectChain.two_fifths_lt_log_two.le, ?_⟩
  rw [← SwapDefectChain.F_4d_sharp_eq_step]
  linarith

private def B_rat_lb (x : ℝ) : ℝ :=
  let y := x + x ^ 2 / 2
  let p := y / (2 - y ^ 2 / 2)
  let z := p ^ 2
  2 * (z - z ^ 2 / 2)

private lemma B_rat_lb_le_B_sharp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 5) :
    B_rat_lb x ≤ SwapDefectSpine.B_sharp x := by
  unfold B_rat_lb SwapDefectSpine.B_sharp
  set y := x + x ^ 2 / 2
  set η := Real.exp x - 1
  have hy0 : 0 ≤ y := by positivity
  have hy_le_eta : y ≤ η := by
    have hq := Real.quadratic_le_exp_of_nonneg hx0
    dsimp only [y, η]; linarith
  have heta_le1 : η ≤ 1 := by
    have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
    have habs := (abs_sub_le_iff.mp (Real.exp_bound hx_abs (n := 4) (by decide))).1
    rw [abs_of_nonneg hx0] at habs
    have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) +
        x ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    have hx2 : x ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have hx3 : x ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
    have hx4 : x ^ 4 ≤ (2 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
    dsimp only [η]; linarith
  have hy_le : y ≤ 12 / 25 := by
    have hx2 : x ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    dsimp only [y]; linarith
  have hy2_le : y ^ 2 ≤ (12 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hy_le 2
  have hsqrt_le : Real.sqrt (1 - y ^ 2) ≤ 1 - y ^ 2 / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hsq4 : 0 ≤ (y ^ 2) ^ 2 := sq_nonneg (y ^ 2)
    have hid : (1 - y ^ 2 / 2) ^ 2 - (1 - y ^ 2) = (y ^ 2) ^ 2 / 4 := by ring
    linarith
  have hden_pos : 0 < 1 + Real.sqrt (1 - y ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hp_le_psi_y : y / (2 - y ^ 2 / 2) ≤ SwapDefectSpine.psi y := by
    unfold SwapDefectSpine.psi
    exact div_le_div_of_nonneg_left hy0 hden_pos (by linarith)
  have hpsi_mono : SwapDefectSpine.psi y ≤ SwapDefectSpine.psi η :=
    SwapDefectSpine.psi_mono hy0 hy_le_eta heta_le1
  set p := y / (2 - y ^ 2 / 2)
  have hp0 : 0 ≤ p := div_nonneg hy0 (by linarith)
  have hp_le_psi : p ≤ SwapDefectSpine.psi η := le_trans hp_le_psi_y hpsi_mono
  have hp_small : p ≤ 3 / 10 := by
    have h1 : y / (2 - y ^ 2 / 2) ≤ y / (1178 / 625) :=
      div_le_div_of_nonneg_left hy0 (by norm_num) (by linarith)
    have h2 : y / (1178 / 625) ≤ (12 / 25) / (1178 / 625) :=
      div_le_div_of_nonneg_right hy_le (by norm_num)
    dsimp only [p]; linarith
  set z := p ^ 2
  have hz0 : 0 ≤ z := sq_nonneg p
  have hz_le : z ≤ (SwapDefectSpine.psi η) ^ 2 := pow_le_pow_left₀ hp0 hp_le_psi 2
  have hz_small : z ≤ 9 / 100 := by
    have h := pow_le_pow_left₀ hp0 hp_small 2
    dsimp only [z]; linarith
  have hlog_ge : z - z ^ 2 / 2 ≤ Real.log (1 + z) := by
    set w := z - z ^ 2 / 2
    have hz2_z : z ^ 2 ≤ (9 / 100 : ℝ) * z := by
      have h := mul_le_mul_of_nonneg_right hz_small hz0
      simpa only [sq] using h
    have hz2_nn : 0 ≤ z ^ 2 := sq_nonneg z
    have hw0 : 0 ≤ w := by dsimp only [w]; linarith
    have hw1 : |w| ≤ 1 := by rw [abs_of_nonneg hw0]; dsimp only [w]; linarith
    have hexp_w_le : Real.exp w ≤ 1 + z := by
      have hbw := (abs_sub_le_iff.mp (Real.exp_bound hw1 (n := 3) (by decide))).1
      rw [abs_of_nonneg hw0] at hbw
      have hsum3 : (∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℝ)) +
          w ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) =
          1 + w + w ^ 2 / 2 + (2 / 9) * w ^ 3 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]; ring
      have hdiff : (1 + z) - (1 + w + w ^ 2 / 2 + (2 / 9) * w ^ 3) =
          z ^ 3 * (20 + 15 * z - 12 * z ^ 2 + 2 * z ^ 3) / 72 := by
        dsimp only [w]; ring
      have hz2_le : z ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz_small 2
      have hz3_nn : 0 ≤ z ^ 3 := pow_nonneg hz0 3
      have hfac : 0 ≤ 20 + 15 * z - 12 * z ^ 2 + 2 * z ^ 3 := by linarith
      have hnn : 0 ≤ z ^ 3 * (20 + 15 * z - 12 * z ^ 2 + 2 * z ^ 3) / 72 :=
        div_nonneg (mul_nonneg hz3_nn hfac) (by norm_num)
      linarith
    exact (Real.log_exp w).symm.trans_le (Real.log_le_log (Real.exp_pos w) hexp_w_le)
  have hlog_mono : Real.log (1 + z) ≤ Real.log (1 + (SwapDefectSpine.psi η) ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

/-- **`TVSD4a` (`bar70_fourStep_contraction_and_sixtyNine_foil`).** Pure-`HEAD` proof of the sharp
`1 / 70` vs `1 / 69` bracket: `F_4d_sharp (1 / 70) < 1 / 70`, `1 / 69 < F_4d_sharp (1 / 69)`, and
`swapDefect4D G (charPlaq G R) β N ≤ 1 / 70 → swapDefect4D G (charPlaq G R) β (16 * N) ≤ 1 / 80`.
-/
theorem bar70_fourStep_contraction_and_sixtyNine_foil :
    SwapDefectSpine.F_4d_sharp (1 / 70) < 1 / 70 ∧
    (1 / 69 : ℝ) < SwapDefectSpine.F_4d_sharp (1 / 69) ∧
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G]
        {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ),
      swapDefect4D G (charPlaq G R) β N ≤ 1 / 70 →
      swapDefect4D G (charPlaq G R) β (16 * N) ≤ 1 / 80) := by
  have h70 := F_4d_sharp_le_of_le_rat (A := 1 / 70) (b := 1 / 70) (by norm_num) le_rfl
    (u1 := 10352 / 100000000) (u2 := 42325 / 100000000)
    (u3 := 178409 / 100000000) (u4 := 803400 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h69 : (1 / 69 : ℝ) < SwapDefectSpine.F_4d_sharp (1 / 69) := by
    have hb_lb : ∀ {x q blo : ℝ}, 0 ≤ q → q ≤ x → x ≤ 2 / 5 →
        blo ≤ B_rat_lb q → blo ≤ SwapDefectSpine.B_sharp x := by
      intro x q blo hq0 hqx hx25 hblo
      have hx_log2 : x ≤ Real.log 2 := le_trans hx25 SwapDefectChain.two_fifths_lt_log_two.le
      exact le_trans hblo (le_trans (B_rat_lb_le_B_sharp hq0 (le_trans hqx hx25))
        (SwapDefectSpine.B_sharp_mono hq0 hqx hx_log2))
    have hub69 := F_4d_sharp_le_of_le_rat (A := 1 / 69) (b := 1 / 69) (by norm_num) le_rfl
      (u1 := 10658 / 100000000) (u2 := 43600 / 100000000)
      (u3 := 184000 / 100000000) (u4 := 831000 / 100000000)
      (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
      (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
      (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
      (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    have hq0_25 : SwapDefectChain.q0_4d (1 / 69) ≤ 2 / 5 := hub69.1
    have hq2_nn : 0 ≤ SwapDefectChain.q2_2d (1 / 69) := by
      unfold SwapDefectChain.q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg (1 / 69)]
    have hq2_le_q1 : SwapDefectChain.q2_2d (1 / 69) ≤ SwapDefectChain.q1_3d (1 / 69) := by
      unfold SwapDefectChain.q1_3d SwapDefectChain.F_2d_sharp
      linarith [hq2_nn, SwapDefectSpine.B_sharp_nonneg (1 / 69),
        SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d (1 / 69))]
    have hq1_nn : 0 ≤ SwapDefectChain.q1_3d (1 / 69) := le_trans hq2_nn hq2_le_q1
    have hq1_le_q0 : SwapDefectChain.q1_3d (1 / 69) ≤ SwapDefectChain.q0_4d (1 / 69) := by
      unfold SwapDefectChain.q0_4d SwapDefectChain.F_3d_sharp SwapDefectChain.F_2d_sharp
      linarith [hq1_nn, SwapDefectSpine.B_sharp_nonneg (1 / 69),
        SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d (1 / 69)),
        SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d (1 / 69))]
    have hl1 : (1065 / 10000000 : ℝ) ≤ SwapDefectSpine.B_sharp (1 / 69) :=
      hb_lb (q := 1 / 69) (by norm_num) le_rfl (by norm_num) (by norm_num [B_rat_lb])
    set lq2 : ℝ := 2 * (1 / 69) + 1065 / 10000000
    have hlq2 : lq2 ≤ SwapDefectChain.q2_2d (1 / 69) := by
      unfold SwapDefectChain.q2_2d; linarith
    have hl2 : (435 / 1000000 : ℝ) ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d (1 / 69)) :=
      hb_lb (q := lq2) (by dsimp only [lq2]; norm_num) hlq2
        (le_trans hq2_le_q1 (le_trans hq1_le_q0 hq0_25))
        (by dsimp only [lq2]; norm_num [B_rat_lb])
    set lc1 : ℝ := 2 * (1065 / 10000000) + 435 / 1000000
    have hlc1 : lc1 ≤ SwapDefectChain.F_2d_sharp (1 / 69) := by
      unfold SwapDefectChain.F_2d_sharp; linarith
    set lq1 : ℝ := 2 * lq2 + lc1
    have hlq1 : lq1 ≤ SwapDefectChain.q1_3d (1 / 69) := by
      unfold SwapDefectChain.q1_3d; linarith
    have hl3 : (1835 / 1000000 : ℝ) ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d (1 / 69)) :=
      hb_lb (q := lq1) (by dsimp only [lq1, lq2, lc1]; norm_num) hlq1
        (le_trans hq1_le_q0 hq0_25)
        (by dsimp only [lq1, lq2, lc1]; norm_num [B_rat_lb])
    set lc2 : ℝ := 2 * lc1 + 1835 / 1000000
    have hlc2 : lc2 ≤ SwapDefectChain.F_3d_sharp (1 / 69) := by
      unfold SwapDefectChain.F_3d_sharp; linarith
    set lq0 : ℝ := 2 * lq1 + lc2
    have hlq0 : lq0 ≤ SwapDefectChain.q0_4d (1 / 69) := by
      unfold SwapDefectChain.q0_4d; linarith
    have hl4 : (824 / 100000 : ℝ) ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q0_4d (1 / 69)) :=
      hb_lb (q := lq0) (by dsimp only [lq0, lq1, lq2, lc1, lc2]; norm_num) hlq0 hq0_25
        (by dsimp only [lq0, lq1, lq2, lc1, lc2]; norm_num [B_rat_lb])
    rw [← SwapDefectChain.F_4d_sharp_eq_step]
    have hfinal : (1 / 69 : ℝ) < 2 * lc2 + 824 / 100000 := by
      dsimp only [lc2, lc1]; norm_num
    linarith
  refine ⟨by linarith [h70.2.2], h69, fun G _ _ _ _ _ _ _ _ {d} R β N hN70 ↦ ?_⟩
  have hnn : ∀ M : ℕ, 0 ≤ swapDefect4D G (charPlaq G R) β M :=
    fun M ↦ (interfaceICrit_swapDefect4D_char G R).hA_nonneg β M
  have hs1 := F_4d_sharp_le_of_le_rat (hnn N) hN70
    (u1 := 10352 / 100000000) (u2 := 42325 / 100000000)
    (u3 := 178409 / 100000000) (u4 := 803400 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h2N : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1413 / 100000 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β N hs1.2.1
    linarith [hs1.2.2]
  have hs2 := F_4d_sharp_le_of_le_rat (hnn (2 * N)) h2N
    (u1 := 10128 / 100000000) (u2 := 41400 / 100000000)
    (u3 := 174400 / 100000000) (u4 := 784500 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h4N : swapDefect4D G (charPlaq G R) β (4 * N) ≤ 1383 / 100000 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β (2 * N) hs2.2.1
    have hmul4 : 2 * (2 * N) = 4 * N := by omega
    rw [hmul4] at hd
    linarith [hs2.2.2]
  have hs3 := F_4d_sharp_le_of_le_rat (hnn (4 * N)) h4N
    (u1 := 9701 / 100000000) (u2 := 39635 / 100000000)
    (u3 := 166800 / 100000000) (u4 := 748800 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h8N : swapDefect4D G (charPlaq G R) β (8 * N) ≤ 1 / 75 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β (4 * N) hs3.2.1
    have hmul8 : 2 * (4 * N) = 8 * N := by omega
    rw [hmul8] at hd
    linarith [hs3.2.2]
  have h16 := Aperanton.Klitys.swapDefect4D_double_of_le_seventy_five G R β (8 * N) h8N
  have hmul16 : 2 * (8 * N) = 16 * N := by omega
  rwa [hmul16] at h16

/-- **`TVSD4b` (`su2_cold80_at_sixteen_of_thickTwistEquilibration`).** On `SU2Group` at `0 ≤ β`,
if `SectorCold ... 0 (1 / 140)` holds at `L` and the `SU(2)` twisted partition ratios decompose into
a thick topological sector ratio `R_thick a` (`|R_thick a - 1| ≤ ε_thick`) up to a monopole/thin
Peierls remainder `ε_thin` with `ε_thick + ε_thin ≤ 1 / 281`, then `swapDefect4D ... β L ≤ 1 / 70`,
`fluxSum ... (boxHalf4D L) ≤ 1 / 280`, and `swapDefect4D ... β (16 * L) ≤ 1 / 80`. -/
theorem su2_cold80_at_sixteen_of_thickTwistEquilibration
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (R_thick : SU2Twists → ℝ) {ε_thick ε_thin : ℝ}
    (hε_tk : 0 ≤ ε_thick) (hε_tn : 0 ≤ ε_thin)
    (hy : ε_thick + ε_thin ≤ 1 / 281)
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 140))
    (hthick : ∀ a : SU2Twists, |R_thick a - 1| ≤ ε_thick)
    (hthin : ∀ a : SU2Twists,
      |Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a) /
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) -
        R_thick a| ≤ ε_thin) :
    fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ≤ 1 / 280 ∧
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L ≤ 1 / 70 ∧
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (16 * L) ≤
      1 / 80 := by
  set y : ℝ := ε_thick + ε_thin
  have hy0 : 0 ≤ y := add_nonneg hε_tk hε_tn
  have hy1 : y < 1 := by dsimp only [y]; linarith
  have hZ : 0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) :=
    wilsonPartition4D_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) β (boxHalf4D L)
  have hrat : ∀ a : SU2Twists,
      (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) ≤
        Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a) := by
    intro a
    have h1 := (abs_le.mp (hthick a)).1
    have h2 := (abs_le.mp (hthin a)).1
    have hge : 1 - y ≤ Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a) /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) := by
      dsimp only [y]; linarith
    exact (le_div_iff₀ hZ).mp hge
  have hflux_y := fluxSum_le_of_twistRatio_ge SU2Group (continuous_charPlaq SU2Group su2FundRep)
    β (boxHalf4D L) su2Twist su2Twist_zero hy1 hrat
  have hy_div : y / (1 - y) ≤ 1 / 280 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - y)]
    dsimp only [y]; linarith
  have hflux : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ≤
      1 / 280 := le_trans hflux_y hy_div
  have hdef_y := su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge hβ L hy0 hy1 hB hrat
  have hneg_log : -Real.log (1 - y) ≤ 1 / 280 := by
    have h1y_pos : 0 < 1 - y := by linarith
    have hinv_le : (1 - y)⁻¹ ≤ 281 / 280 := by
      rw [inv_eq_one_div, div_le_iff₀ h1y_pos]
      dsimp only [y]; linarith
    have hlog_inv : -Real.log (1 - y) = Real.log ((1 - y)⁻¹) := (Real.log_inv (1 - y)).symm
    rw [hlog_inv]
    have hmono := Real.log_le_log (inv_pos.mpr h1y_pos) hinv_le
    have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 281 / 280)
    linarith
  have hdef70_char : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ 1 / 70 := by
    linarith
  have hdef80_char := bar70_fourStep_contraction_and_sixtyNine_foil.2.2 SU2Group su2FundRep β L
    hdef70_char
  rw [wilsonPlaq_eq_charPlaq]
  exact ⟨hflux, hdef70_char, hdef80_char⟩

/-- Coarse-scale thick-vortex equilibration hypothesis on compact coupling windows `[0, B]`
(`DOSSIER_F` §3.2 `KT4` + neutral `1 / 140` coldness at `L ≥ exp((β - β_IR) / su2ParamagSlope)`). -/
def CoarseWindowThickEquilibrationHyp (β_IR : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ β ∈ Set.Icc 0 B,
    ∃ (L : ℕ) (hL : NeZero L) (R_thick : SU2Twists → ℝ) (ε_thick ε_thin : ℝ),
      Real.exp ((β - β_IR) / su2ParamagSlope) ≤ (L : ℝ) ∧
      0 ≤ ε_thick ∧ 0 ≤ ε_thin ∧ ε_thick + ε_thin ≤ 1 / 281 ∧
      (letI := hL
       SectorCold (secH SU2Group su2FundRep β L su2Twist)
         (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 140)) ∧
      (∀ a : SU2Twists, |R_thick a - 1| ≤ ε_thick) ∧
      (letI := hL
       ∀ a : SU2Twists,
         |Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a) /
             wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) -
           R_thick a| ≤ ε_thin)

/-- **`TVSD5` (`su2_unboundedCold_of_coarseWindowThickEquilibration`).** Conditional weld on
`SU2Group`: `CoarseWindowThickEquilibrationHyp β_IR` implies that every `β ≥ 0` attains
`effStiffness su2ParamagSlope β L ≤ β_IR` and `swapDefect4D ... β (16 * L) ≤ 1 / 80`, discharging
`UnboundedCold` for `SU2Group` and `Tendsto (lastColdOf SU2Group ...) atTop atTop`. -/
theorem su2_unboundedCold_of_coarseWindowThickEquilibration {β_IR : ℝ}
    (hcoarse : CoarseWindowThickEquilibrationHyp β_IR) :
    (∀ {β : ℝ}, 0 ≤ β →
      ∃ L : ℕ, 0 < L ∧
        effStiffness su2ParamagSlope β L ≤ β_IR ∧
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (16 * L) ≤
          1 / 80) ∧
    UnboundedCold (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) ∧
    Tendsto (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup) atTop atTop := by
  have hall : ∀ {β : ℝ}, 0 ≤ β →
      ∃ L : ℕ, 0 < L ∧
        effStiffness su2ParamagSlope β L ≤ β_IR ∧
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (16 * L) ≤
          1 / 80 := by
    intro β hβ
    obtain ⟨L, hL, R_thick, ε_tk, ε_tn, hL_exp, htk, htn, hy, hB, hR, hZ⟩ :=
      hcoarse β hβ β ⟨hβ, le_rfl⟩
    let _ : NeZero L := hL
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL.ne
    have heff : effStiffness su2ParamagSlope β L ≤ β_IR :=
      su2_paramag_stiffness_and_corrScale_foil.2.2.2.1 hL_pos hL_exp
    have h80 := (su2_cold80_at_sixteen_of_thickTwistEquilibration hβ L R_thick htk htn hy
      hB hR hZ).2.2
    exact ⟨L, hL_pos, heff, h80⟩
  have hunb : UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
    intro B
    set β := max B 0
    obtain ⟨L, hL_pos, _, h80⟩ := hall (le_max_right B 0)
    exact ⟨β, le_max_left B 0, 16 * L, by omega, h80⟩
  have hunb_char : UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
    rwa [← wilsonPlaq_eq_charPlaq]
  exact ⟨hall, hunb, hunb_char,
    (unboundedCold_iff_tendsto_lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup).mp hunb⟩

/-- **`TVSD5b` (`su2_uniform_side_cold_on_Icc_of_coarseWindow`).** Compact-window uniform-side
upgrade (`DOSSIER_G` §G2): by continuity of `swapDefect4D` in `β`, `carrier_far`, and
`isCompact_Icc.elim_finite_subcover`, `CoarseWindowThickEquilibrationHyp` produces for every
`B ≥ 0` a **single common box side `M_B > 0`** satisfying `swapDefect4D ... β M_B ≤ 1 / 700`
simultaneously across all `β ∈ Set.Icc 0 B`. -/
theorem su2_uniform_side_cold_on_Icc_of_coarseWindow {β_IR B : ℝ} (_hB : 0 ≤ B)
    (hcoarse : CoarseWindowThickEquilibrationHyp β_IR) :
    ∃ M_B : ℕ, 0 < M_B ∧ ∀ β ∈ Set.Icc 0 B,
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β M_B ≤
        1 / 700 := by
  classical
  have hall : ∀ {β : ℝ}, 0 ≤ β → ∃ L : ℕ, 0 < L ∧
      effStiffness su2ParamagSlope β L ≤ β_IR ∧
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (16 * L) ≤
        1 / 80 :=
    (su2_unboundedCold_of_coarseWindowThickEquilibration hcoarse).1
  have hex : ∀ x : Set.Icc (0 : ℝ) B, ∃ N : ℕ, 0 < N ∧
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x.1 (32 * N) <
        1 / 80 := by
    intro x
    obtain ⟨L, hL_pos, _, h80⟩ := hall x.2.1
    have h16 : 0 < 16 * L := by omega
    have hfar := (carrier_far
      su2IsCompactConnectedSimpleLieGroup.carrier x.1 h16 h80 (le_refl (32 * (16 * L)))).2
    exact ⟨16 * L, h16, by linarith⟩
  choose N_fn hN_pos hN_lt using hex
  let U : Set.Icc (0 : ℝ) B → Set ℝ := fun x ↦
    {b : ℝ | swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      b (32 * N_fn x) < 1 / 80}
  have hU_open : ∀ x, IsOpen (U x) := fun x ↦
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq (32 * N_fn x))
      continuous_const
  have hcover : Set.Icc (0 : ℝ) B ⊆ ⋃ x : Set.Icc (0 : ℝ) B, U x := by
    intro β hβ
    exact Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, hN_lt ⟨β, hβ⟩⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U hU_open hcover
  set M_B : ℕ := 32 * (1 + ∑ x ∈ s, 32 * N_fn x)
  refine ⟨M_B, by positivity, fun β hβ ↦ ?_⟩
  have hmem := hs hβ
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨x, hxs, hβU⟩ := hmem
  have h32_pos : 0 < 32 * N_fn x := by have := hN_pos x; omega
  have hle_sum : 32 * N_fn x ≤ 1 + ∑ y ∈ s, 32 * N_fn y := by
    have hsub := Finset.single_le_sum (f := fun y : Set.Icc (0 : ℝ) B ↦ 32 * N_fn y)
      (fun _ _ ↦ Nat.zero_le _) hxs
    omega
  have hM_ge : 32 * (32 * N_fn x) ≤ M_B := Nat.mul_le_mul_left 32 hle_sum
  exact (carrier_far
    su2IsCompactConnectedSimpleLieGroup.carrier β h32_pos (le_of_lt hβU) hM_ge).2

end

end Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D
