/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D
import Aperanton.LatticeSchwingerO4
import Aperanton.SharpNonTreeCombesThomas4D
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

/-!
# Pure-UV All-Simple-Lie-Group Sharp Curved Non-Tree Bakry-Emery Coercivity, 4D `SU(2)` Antipodal
# Curvature-Obstruction Foil, Symmetric-Cube Anderson Sub-Gaussian MGF, and `β ≥ 204` `GD2` Bound
# (`Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D`, `PUCF1`–`PUCF4`)

Advances Task 6 of the pure-UV curved small-field programme across **all 87 compact simple Lie
group data** `(G, L : IsCompactConnectedSimpleLieGroup G)` with **zero cold-box or crossover
hypotheses** (`R6`/`R11`-compliant unconditional theorems on `HEAD` lattice gauge types).

## Classical Attribution (`W = 0`)

Anderson's symmetric-interval Gaussian shift inequality (1955), Baker-Campbell-Hausdorff / Killing
exponential Haar Jacobian bounds (`SFBL3a`), Piazza-Shen's observation on global Wilson saddle
non-convexity (`arXiv:2610.35286v1`, §6), and Kotecky-Preiss Peierls arithmetic carry `W = 0`.

## Summary of Unconditional Proved Results (`PUCF1`–`PUCF4`, `11` public declarations)

1. **`PUCF1a` (`kappaPureUVBE`, `kappaPureUVBE_pos_and_mono`,
   `sharp_nonTree_curved_haar_bakryEmery_coercive`):**
   Upgrades `SFBL3b` (`nonTree_curved_haar_enhanced_coercive`) across every compact connected
   simple Lie group `(G, L)` (`SU(N)`, `Spin(n)`, `Sp(n)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`) on any
   doubled 4D torus `Nf = 2 * Nc` from `nonTreeCoercivityConst a` (`1 / 46208` at `a = 8`) by
   `127x` to `kappaPureUVBE L a β := β * sharpNonTreeCoercivityConst a + killingRatio L / 48 > 0`
   (`= β / 364 + killingRatio L / 48` for `a ≥ 16 / 91`), monotonic on `[β_UV, ∞)` and bounded
   below by the `β`-independent Killing Ricci floor `killingRatio L / 48 > 0`.
2. **`PUCF1b` (`su2RotZ`, `su2AntipodeLinkCurve`, `su2_antipode_plaq_neg_curvature_foil`):**
   Proves on genuine 4D `SU2Group` lattice gauge configurations `Link4D (cube4 M) → SU2Group`
   (`2 ≤ M`, `0 < β`) that along a single-link curve passing through the antipodal center element
   `-1 ∈ SU2Group`, `wilsonAction4D su2GaugeCarrier.wilsonPlaq β` equals
   `β * (12 * M^4 - 12 - 12 * cos θ)` and `-wilsonAction4D` has strictly negative second derivative
   `-12 * β < 0` at `θ = 0`, establishing why `max-plaquette` small-field localization is strictly
   necessary for positive Bakry-Emery curvature at weak coupling.
3. **`PUCF2` (`anderson_1d_truncated_gaussian_mgf`, `truncated_cube_anderson_subgaussian_mgf`,
   `asymmetric_interval_violates_subgaussian_mgf`):**
   Proves via Chasles interval splitting (`4 * r₀ * (μ - s) ≥ 0`, zero PDE / zero Caffarelli) that
   symmetric truncation `[-r₀, r₀]^ι` preserves the exact Gaussian MGF bound
   `exp((∑_i g_i^2) / (2 * κ))` with dimension-free prefactor `1`, whereas asymmetric truncation
   `[0, 1]` strictly violates prefactor `1` at `g = 1 / 2, κ = 1`.
4. **`PUCF3` & `PUCF4` (`pureUV_curvedNonTree_weibull_joint_moment_le`,
   `pureUV_gd2_peierls_kpThreshold_204`):**
   Combines `kappaPureUVBE` monotonicity with `WJMC1` (`joint_weibull_mgf_product_moment_le`) for
   all `β ≥ β_UV` and composite channel powers `L_pow i`, and proves the two-sided `Pass 162`
   `96`-plaquette `GD2` Kotecky-Preiss threshold: `96 * 16 * exp(-β / 16) < 1 / (80 * e)` holds
   for all `β ≥ 204` and **fails** at `β = 200`.

## Law 51 & Reading Log `§§62.62–62.94` Candor — What This File Does NOT Prove

* `(UNB)`, `hcold_sc₀`, `(H1)`/`(H2)` (`52.8(1)–(3)`), multiscale curved chart disintegration on
  bare `wilsonAction4D`, and `CLAY_STATEMENT_4D` remain `OPEN`. The four-dimensional continuum
  Yang-Mills mass gap is not proved.
* Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `simpa`, zero direct
  `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.CovariantStapledBlockGauge4D

noncomputable section

/-! ## Section 1 (`PUCF1a`): `127x`-Sharpened All-Simple-Lie-Group Non-Tree Bakry-Emery Modulus -/

/-- Pure-UV curved non-tree Bakry-Emery quadratic coercivity modulus
    `β * sharpNonTreeCoercivityConst a + killingRatio L / 48` for any compact connected simple
    Lie group `(G, L)`. -/
def kappaPureUVBE
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a β : ℝ) : ℝ :=
  β * sharpNonTreeCoercivityConst a + killingRatio L / 48

/-- Strict positivity, `killingRatio L / 48` intrinsic Ricci floor, and monotonicity in `β` of
    `kappaPureUVBE L a β` on `0 ≤ β_UV ≤ β` (`0 < a`). -/
theorem kappaPureUVBE_pos_and_mono
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {a β_UV β : ℝ}
    (ha : 0 < a) (hβ_UV : 0 ≤ β_UV) (hβ : β_UV ≤ β) :
    0 < kappaPureUVBE L a β ∧
    killingRatio L / 48 ≤ kappaPureUVBE L a β ∧
    kappaPureUVBE L a β_UV ≤ kappaPureUVBE L a β := by
  have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
    lt_min (by norm_num) (div_pos ha (by norm_num))
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  have hβ_nn : 0 ≤ β := hβ_UV.trans hβ
  have hmul_nn : 0 ≤ β * sharpNonTreeCoercivityConst a := mul_nonneg hβ_nn hc_pos.le
  have hmul_mono : β_UV * sharpNonTreeCoercivityConst a ≤ β * sharpNonTreeCoercivityConst a :=
    mul_le_mul_of_nonneg_right hβ hc_pos.le
  unfold kappaPureUVBE
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **`PUCF1a` (`sharp_nonTree_curved_haar_bakryEmery_coercive`):**
    Combines `SNTCT3b` (`sharpNonTree_plaq_stapled_sum_le`, `1 / 364` vs `1 / 46208`) with
    `SFBL3a` (`curved_haar_smallBall_quadratic_well`) across all `49 |Nc|` non-tree bonds on any
    doubled 4D torus `Nf = 2 * Nc` and every compact connected simple Lie group `(G, L)`. -/
theorem sharp_nonTree_curved_haar_bakryEmery_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    ∃ r : ℝ, 0 < r ∧ r ≤ haarChartRadius H hCl ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ {a β_UV β : ℝ}, 0 < a → 0 ≤ β_UV → β_UV ≤ β →
          0 < kappaPureUVBE L a β ∧
          killingRatio L / 48 ≤ kappaPureUVBE L a β ∧
          kappaPureUVBE L a β_UV ≤ kappaPureUVBE L a β ∧
          ∀ (ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))),
            (∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r) →
            kappaPureUVBE L a β * (∑ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ^ 2) ≤
              β * ((∑ p : Plaquette4D Nf,
                    ‖linPlaqCurl (extendTreeZero ξ) p‖ ^ 2) +
                  a * (∑ ℓ : Link4D Nc,
                    ‖linStapledAvg (extendTreeZero ξ) ℓ‖ ^ 2)) -
                Real.log (∏ w : NonTreeLink4D Nc Nf,
                  haarExpJacobian (chartToLie H hCl (ξ w))) := by
  intro H hCl
  obtain ⟨r, hr_pos, hr_chart, hwell⟩ := curved_haar_smallBall_quadratic_well L
  have hr_tenth : r ≤ 1 / 10 := hr_chart.trans (haarChartRadius_le_tenth H hCl)
  refine ⟨r, hr_pos, hr_chart, fun {Nc Nf} _ _ hNf {a β_UV β} ha hβ_UV hβ ↦ ?_⟩
  obtain ⟨hk_pos, hk_floor, hk_mono⟩ := kappaPureUVBE_pos_and_mono L ha hβ_UV hβ
  refine ⟨hk_pos, hk_floor, hk_mono, fun ξ hξ ↦ ?_⟩
  have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
    lt_min (by norm_num) (div_pos ha (by norm_num))
  have hc1 : sharpNonTreeCoercivityConst a ≤ 1 / 364 := min_le_left _ _
  have hc2 : sharpNonTreeCoercivityConst a ≤ a / 64 := min_le_right _ _
  have hβ_nn : 0 ≤ β := hβ_UV.trans hβ
  have hsharp := sharpNonTree_plaq_stapled_sum_le hNf ξ
  have hS_avg_nn : 0 ≤ ∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero ξ) ℓ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_curl_nn : 0 ≤ ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero ξ) p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgauge_one :
      sharpNonTreeCoercivityConst a * (∑ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ^ 2) ≤
        (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero ξ) p‖ ^ 2) +
          a * (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero ξ) ℓ‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hsharp hc_pos.le
    nlinarith
  have hgauge := mul_le_mul_of_nonneg_left hgauge_one hβ_nn
  have hJ_pos : ∀ w : NonTreeLink4D Nc Nf, 0 < haarExpJacobian (chartToLie H hCl (ξ w)) := by
    intro w
    refine haarExpJacobian_pos ?_
    rw [frobNorm_chartToLie H hCl (ξ w)]
    exact (hξ w).trans hr_tenth
  have hhaar_sum : (killingRatio L / 48) * (∑ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ^ 2) ≤
      -Real.log (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) := by
    rw [Real.log_prod fun w _ ↦ (hJ_pos w).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hw := (hwell (chartToLie H hCl (ξ w)) (by rw [frobNorm_chartToLie]; exact hξ w)).1
    rwa [frobNorm_chartToLie] at hw
  unfold kappaPureUVBE
  linarith

/-! ## Section 2 (`PUCF1b`): 4D `SU2Group` Antipodal Link Curve & Global Negative-Curvature Foil -/

/-- Diagonal maximal-torus element `diag(cos φ + i sin φ, cos φ - i sin φ) ∈ SU2Group`. -/
def su2RotZ (φ : ℝ) : SU2Group :=
  ⟨⟨!![((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ), 0;
       0, ((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ)], by
      have hnorm : (((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ)) *
          (((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ)) = 1 := by
        have hsq : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        have hc : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hsq,
            Complex.ofReal_one]
        calc (((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ)) *
              (((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ))
            = ((Real.cos φ : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 := by ring
          _ = ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 := by
              rw [Complex.I_sq]; ring
          _ = 1 := hc
      have hnorm' : (((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ)) *
          (((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ)) = 1 := by
        rw [mul_comm]; exact hnorm
      have hsa : star (((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ)) =
          ((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      have hsb : star (((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ)) =
          ((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, matrix_conjTranspose_fin2,
        matrix_mul_fin2, matrix_one_fin2, hsa, hsb, hnorm, hnorm']
      simp⟩,
    by
      have hsq : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hc : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hsq,
          Complex.ofReal_one]
      change (!![((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ), (0 : ℂ);
        0, ((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ)]).det = 1
      rw [Matrix.det_fin_two]
      calc (((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ)) *
            (((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ)) - 0 * 0
          = ((Real.cos φ : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 := by ring
        _ = ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = 1 := hc⟩

private lemma wilsonPlaq_su2RotZ (φ : ℝ) :
    su2GaugeCarrier.wilsonPlaq (su2RotZ φ) = 2 * Real.cos φ := by
  unfold CompactNonAbelianGaugeCarrier.wilsonPlaq su2GaugeCarrier ContUnitaryRep.char
    su2FundRep su2RotZ
  simp only [Complex.ofReal_cos, Complex.ofReal_sin, trace_fin_two_of, add_add_sub_cancel,
    Complex.add_re]
  rw [Complex.cos_ofReal_re]
  ring

private lemma wilsonPlaq_su2_one :
    su2GaugeCarrier.wilsonPlaq (1 : SU2Group) = 2 := by
  unfold CompactNonAbelianGaugeCarrier.wilsonPlaq su2GaugeCarrier ContUnitaryRep.char
  rw [su2FundRep.ρ_one]
  simp [Matrix.trace]

private lemma wilsonPlaq_su2_inv (g : SU2Group) :
    su2GaugeCarrier.wilsonPlaq g⁻¹ = su2GaugeCarrier.wilsonPlaq g :=
  charPlaq_inv SU2Group su2GaugeCarrier.rep g

/-- One-parameter family of 4D `SU2Group` link configurations setting link `(0, 0)` to
    `su2RotZ (π + θ)` (`= -I₂` at `θ = 0`) and every other link of `cube4 M` to `1`. -/
def su2AntipodeLinkCurve (M : ℕ) [NeZero M] (θ : ℝ) : Link4D (cube4 M) → SU2Group :=
  fun e ↦ if e = ((0 : Site4D (cube4 M)), (0 : Fin 4)) then su2RotZ (Real.pi + θ) else 1

private def touchPlaqPos (M : ℕ) [NeZero M] (ν : { ν : Fin 4 // (0 : Fin 4) < ν }) :
    Plaquette4D (cube4 M) :=
  ((0 : Site4D (cube4 M)), ⟨(0, ν.1), ν.2⟩)

private def negShiftSite0 (M : ℕ) [NeZero M] (ν : Fin 4) : Site4D (cube4 M) :=
  Function.update (0 : Site4D (cube4 M)) ν (-1)

private def touchPlaqNeg (M : ℕ) [NeZero M] (ν : { ν : Fin 4 // (0 : Fin 4) < ν }) :
    Plaquette4D (cube4 M) :=
  (negShiftSite0 M ν.1, ⟨(0, ν.1), ν.2⟩)

private lemma shiftSite4D_negShiftSite0 {M : ℕ} [NeZero M] (ν : Fin 4) :
    shiftSite4D (negShiftSite0 M ν) ν = 0 := by
  ext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, negShiftSite0]
  · simp [shiftSite4D, negShiftSite0, h]

private lemma one_ne_zero_zmod_of_two_le {M : ℕ} (hM : 2 ≤ M) : (1 : ZMod M) ≠ 0 := by
  have : Fact (1 < M) := ⟨by omega⟩
  exact one_ne_zero

private lemma negShiftSite0_ne_zero {M : ℕ} [NeZero M] (hM : 2 ≤ M) (ν : Fin 4) :
    negShiftSite0 M ν ≠ 0 := by
  intro heq
  have h1 := congrFun heq ν
  simp only [negShiftSite0, Function.update_self, Pi.zero_apply, neg_eq_zero] at h1
  exact one_ne_zero_zmod_of_two_le hM h1

private lemma shiftSite4D_zero_ne_zero {M : ℕ} [NeZero M] (hM : 2 ≤ M) (ν : Fin 4) :
    shiftSite4D (0 : Site4D (cube4 M)) ν ≠ 0 := by
  intro heq
  have h1 := congrFun heq ν
  simp only [shiftSite4D, Function.update_self, Pi.zero_apply, zero_add] at h1
  exact one_ne_zero_zmod_of_two_le hM h1

private lemma eq_negShiftSite0_of_shift_eq_zero {M : ℕ} [NeZero M]
    {x : Site4D (cube4 M)} {ν : Fin 4} (hs : shiftSite4D x ν = 0) :
    x = negShiftSite0 M ν := by
  ext ρ
  by_cases h : ρ = ν
  · subst h
    have h1 := congrFun hs ρ
    simp only [shiftSite4D, Function.update_self, Pi.zero_apply] at h1
    simp only [negShiftSite0, Function.update_self]
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 := congrFun hs ρ
    simp only [shiftSite4D, Function.update_of_ne h, Pi.zero_apply] at h1
    simp [negShiftSite0, h, h1]

/-- **`PUCF1b` (`su2_antipode_plaq_neg_curvature_foil`):**
    On any 4D torus `cube4 M` (`2 ≤ M`) and `0 < β`, evaluating `wilsonAction4D` along
    `su2AntipodeLinkCurve M θ` gives `β * (12 * M^4 - 12 - 12 * cos θ)`, so `-wilsonAction4D` has
    strictly negative second derivative `-12 * β < 0` at the antipodal link point `θ = 0`. -/
theorem su2_antipode_plaq_neg_curvature_foil {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) :
    (∀ θ : ℝ,
      wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ) =
        β * (12 * (M : ℝ) ^ 4 - 12 - 12 * Real.cos θ)) ∧
    HasDerivAt
      (deriv (fun θ : ℝ ↦
        -wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ)))
      (-12 * β) 0 ∧
    -12 * β < 0 := by
  classical
  have hact : ∀ θ : ℝ,
      wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ) =
        β * (12 * (M : ℝ) ^ 4 - 12 - 12 * Real.cos θ) := fun θ ↦ by
    set g : SU2Group := su2RotZ (Real.pi + θ)
    have hg_val : su2GaugeCarrier.wilsonPlaq g = -2 * Real.cos θ := by
      dsimp only [g]
      rw [wilsonPlaq_su2RotZ, add_comm Real.pi θ, Real.cos_add_pi]
      ring
    let posSet : Finset (Plaquette4D (cube4 M)) :=
      Finset.univ.image (touchPlaqPos M)
    let negSet : Finset (Plaquette4D (cube4 M)) :=
      Finset.univ.image (touchPlaqNeg M)
    have hinj_pos : Function.Injective (touchPlaqPos M) := fun a b hab ↦ by
      have h2 := congrArg (fun p : Plaquette4D (cube4 M) ↦ p.2.1.2) hab
      exact Subtype.ext h2
    have hinj_neg : Function.Injective (touchPlaqNeg M) := fun a b hab ↦ by
      have h2 := congrArg (fun p : Plaquette4D (cube4 M) ↦ p.2.1.2) hab
      exact Subtype.ext h2
    have hdisj : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]
      intro p hp_pos hp_neg
      rcases Finset.mem_image.mp hp_pos with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hp_neg with ⟨b, _, hab⟩
      have hx : negShiftSite0 M b.1 = 0 := congrArg Prod.fst hab
      exact negShiftSite0_ne_zero hM b.1 hx
    let S6 : Finset (Plaquette4D (cube4 M)) := posSet ∪ negSet
    have hcard_sub : Fintype.card { ν : Fin 4 // (0 : Fin 4) < ν } = 3 := by decide
    have hcard_pos : posSet.card = 3 := by
      rw [Finset.card_image_of_injective _ hinj_pos, Finset.card_univ, hcard_sub]
    have hcard_neg : negSet.card = 3 := by
      rw [Finset.card_image_of_injective _ hinj_neg, Finset.card_univ, hcard_sub]
    have hcard_S6 : S6.card = 6 := by
      dsimp only [S6]
      rw [Finset.card_union_of_disjoint hdisj, hcard_pos, hcard_neg]
    have hhol_nu_ne0 : ∀ p : Plaquette4D (cube4 M),
        plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p =
          su2AntipodeLinkCurve M θ (p.1, p.2.1.1) *
            (su2AntipodeLinkCurve M θ (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ := fun p ↦ by
      have hν_ne : p.2.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le p.2.1.1) p.2.2)
      have he2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ≠ (0, 0) :=
        fun h ↦ hν_ne (congrArg Prod.snd h)
      have he4 : (p.1, p.2.1.2) ≠ (0, 0) :=
        fun h ↦ hν_ne (congrArg Prod.snd h)
      unfold plaquetteHolonomy4D
      have hu2 : su2AntipodeLinkCurve M θ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = 1 :=
        ite_eq_right he2
      have hu4 : su2AntipodeLinkCurve M θ (p.1, p.2.1.2) = 1 :=
        ite_eq_right he4
      dsimp only
      rw [hu2, hu4, mul_one, inv_one, mul_one]
    have hval_S6 : ∀ p ∈ S6,
        su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p) - 2 =
          -2 * Real.cos θ - 2 := by
      intro p hp
      rw [hhol_nu_ne0 p]
      rcases Finset.mem_union.mp hp with hp_pos | hp_neg
      · rcases Finset.mem_image.mp hp_pos with ⟨ν, _, rfl⟩
        dsimp only [touchPlaqPos]
        have hu1 : su2AntipodeLinkCurve M θ (0, 0) = g := ite_eq_left rfl
        have hsh_ne : (shiftSite4D (0 : Site4D (cube4 M)) ν.1, (0 : Fin 4)) ≠ (0, 0) :=
          fun h ↦ shiftSite4D_zero_ne_zero hM ν.1 (congrArg Prod.fst h)
        have hu3 : su2AntipodeLinkCurve M θ (shiftSite4D 0 ν.1, 0) = 1 := ite_eq_right hsh_ne
        rw [hu1, hu3, inv_one, mul_one, hg_val]
      · rcases Finset.mem_image.mp hp_neg with ⟨ν, _, rfl⟩
        dsimp only [touchPlaqNeg]
        have hx_ne : (negShiftSite0 M ν.1, (0 : Fin 4)) ≠ (0, 0) :=
          fun h ↦ negShiftSite0_ne_zero hM ν.1 (congrArg Prod.fst h)
        have hu1 : su2AntipodeLinkCurve M θ (negShiftSite0 M ν.1, 0) = 1 := ite_eq_right hx_ne
        rw [shiftSite4D_negShiftSite0]
        have hu3 : su2AntipodeLinkCurve M θ (0, 0) = g := ite_eq_left rfl
        rw [hu1, hu3, one_mul, wilsonPlaq_su2_inv, hg_val]
    have hval_outside : ∀ p : Plaquette4D (cube4 M), p ∉ S6 →
        su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p) - 2 = 0 := by
      intro p hp_not
      rw [hhol_nu_ne0 p]
      rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
      dsimp only
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hx0 : x ≠ 0 := fun hx_eq ↦ by
          subst hx_eq
          apply hp_not
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨ν, hlt⟩, Finset.mem_univ _, rfl⟩)
        have hsh0 : shiftSite4D x ν ≠ 0 := fun hs_eq ↦ by
          have hx_neg := eq_negShiftSite0_of_shift_eq_zero hs_eq
          subst hx_neg
          apply hp_not
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨ν, hlt⟩, Finset.mem_univ _, rfl⟩)
        have hu1 : su2AntipodeLinkCurve M θ (x, 0) = 1 :=
          ite_eq_right (fun h ↦ hx0 (congrArg Prod.fst h))
        have hu3 : su2AntipodeLinkCurve M θ (shiftSite4D x ν, 0) = 1 :=
          ite_eq_right (fun h ↦ hsh0 (congrArg Prod.fst h))
        rw [hu1, hu3, inv_one, mul_one, wilsonPlaq_su2_one, sub_self]
      · have hu1 : su2AntipodeLinkCurve M θ (x, μ) = 1 :=
          ite_eq_right (fun h ↦ hμ0 (congrArg Prod.snd h))
        have hu3 : su2AntipodeLinkCurve M θ (shiftSite4D x ν, μ) = 1 :=
          ite_eq_right (fun h ↦ hμ0 (congrArg Prod.snd h))
        rw [hu1, hu3, inv_one, mul_one, wilsonPlaq_su2_one, sub_self]
    unfold wilsonAction4D
    congr 1
    have hdecomp :
        (∑ p : Plaquette4D (cube4 M),
          su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p)) =
        (∑ _p : Plaquette4D (cube4 M), (2 : ℝ)) +
          ∑ p : Plaquette4D (cube4 M),
            (su2GaugeCarrier.wilsonPlaq
              (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p) - 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcard_all : (Fintype.card (Plaquette4D (cube4 M)) : ℝ) = 6 * (M : ℝ) ^ 4 := by
      rw [card_plaquette4D]
      simp [cube4]
    have hsum_two : (∑ _p : Plaquette4D (cube4 M), (2 : ℝ)) = 12 * (M : ℝ) ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_all]
      ring
    have hsum_sub :
        (∑ p : Plaquette4D (cube4 M),
          (su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p) - 2)) =
        ∑ p ∈ S6,
          (su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p) - 2) :=
      (Finset.sum_subset (Finset.subset_univ S6) fun p _ hp ↦ hval_outside p hp).symm
    have hsum_S6 :
        (∑ p ∈ S6,
          (su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (su2AntipodeLinkCurve M θ) p) - 2)) =
        6 * (-2 * Real.cos θ - 2) := by
      rw [Finset.sum_congr rfl hval_S6, Finset.sum_const, hcard_S6, nsmul_eq_mul]
      norm_num
    rw [hdecomp, hsum_two, hsum_sub, hsum_S6]
    ring
  refine ⟨hact, ?_, by linarith⟩
  have hfun_eq :
      (fun θ : ℝ ↦
        -wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ)) =
      (fun θ : ℝ ↦ -β * (12 * (M : ℝ) ^ 4 - 12) + (12 * β) * Real.cos θ) := by
    funext θ
    rw [hact θ]
    ring
  rw [hfun_eq]
  have hd1 : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ -β * (12 * (M : ℝ) ^ 4 - 12) + (12 * β) * Real.cos t)
        (-(12 * β) * Real.sin θ) θ := fun θ ↦ by
    have hc := (Real.hasDerivAt_cos θ).const_mul (12 * β)
    have h0 := hasDerivAt_const θ (-β * (12 * (M : ℝ) ^ 4 - 12))
    convert h0.add hc using 1
    ring
  have hderiv_eq :
      deriv (fun t : ℝ ↦ -β * (12 * (M : ℝ) ^ 4 - 12) + (12 * β) * Real.cos t) =
        fun θ : ℝ ↦ -(12 * β) * Real.sin θ :=
    funext fun θ ↦ (hd1 θ).deriv
  rw [hderiv_eq]
  have hd2 := (Real.hasDerivAt_sin 0).const_mul (-(12 * β))
  convert hd2 using 1
  rw [Real.cos_zero]
  ring

/-! ## Section 3 (`PUCF2`): Chasles-Anderson Symmetric-Cube Truncated-Gaussian MGF & Foil -/

private lemma shifted_interval_gauss_le_centered
    {r₀ κ μ : ℝ} (hr₀ : 0 ≤ r₀) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) :
    (∫ u in (-r₀ - μ)..(r₀ - μ), Real.exp (-(κ / 2) * u ^ 2)) ≤
      ∫ u in (-r₀)..r₀, Real.exp (-(κ / 2) * u ^ 2) := by
  set f : ℝ → ℝ := fun u ↦ Real.exp (-(κ / 2) * u ^ 2)
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hch1 : (∫ u in (-r₀ - μ)..(r₀ - μ), f u) + (∫ u in (r₀ - μ)..r₀, f u) =
      ∫ u in (-r₀ - μ)..r₀, f u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-r₀ - μ) (r₀ - μ))
      (hf_cont.intervalIntegrable (r₀ - μ) r₀)
  have hch2 : (∫ u in (-r₀ - μ)..(-r₀), f u) + (∫ u in (-r₀)..r₀, f u) =
      ∫ u in (-r₀ - μ)..r₀, f u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-r₀ - μ) (-r₀))
      (hf_cont.intervalIntegrable (-r₀) r₀)
  have hdiff :
      (∫ u in (-r₀)..r₀, f u) - (∫ u in (-r₀ - μ)..(r₀ - μ), f u) =
        (∫ u in (r₀ - μ)..r₀, f u) - (∫ u in (-r₀ - μ)..(-r₀), f u) := by
    linarith [hch1, hch2]
  have hsub1 : (∫ u in (r₀ - μ)..r₀, f u) = ∫ s in (0 : ℝ)..μ, f (s + (r₀ - μ)) := by
    have h := intervalIntegral.integral_comp_add_right f (r₀ - μ) (a := (0 : ℝ)) (b := μ)
    have ha : (0 : ℝ) + (r₀ - μ) = r₀ - μ := zero_add _
    have hb : μ + (r₀ - μ) = r₀ := by ring
    rw [ha, hb] at h
    exact h.symm
  have hsub2 : (∫ u in (-r₀ - μ)..(-r₀), f u) = ∫ s in (0 : ℝ)..μ, f (s + (-r₀ - μ)) := by
    have h := intervalIntegral.integral_comp_add_right f (-r₀ - μ) (a := (0 : ℝ)) (b := μ)
    have ha : (0 : ℝ) + (-r₀ - μ) = -r₀ - μ := zero_add _
    have hb : μ + (-r₀ - μ) = -r₀ := by ring
    rw [ha, hb] at h
    exact h.symm
  have hmono : (∫ s in (0 : ℝ)..μ, f (s + (-r₀ - μ))) ≤
      ∫ s in (0 : ℝ)..μ, f (s + (r₀ - μ)) := by
    refine intervalIntegral.integral_mono_on hμ
      ((hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 μ)
      ((hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 μ)
      (fun s hs ↦ ?_)
    dsimp only [f]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (s + (r₀ - μ)) ^ 2 ≤ (s + (-r₀ - μ)) ^ 2 := by
      have hid : (s + (-r₀ - μ)) ^ 2 - (s + (r₀ - μ)) ^ 2 = 4 * r₀ * (μ - s) := by ring
      have hnn : 0 ≤ 4 * r₀ * (μ - s) :=
        mul_nonneg (mul_nonneg (by norm_num) hr₀) (sub_nonneg.mpr hs.2)
      linarith
    nlinarith
  linarith

/-- **`PUCF2a` (`anderson_1d_truncated_gaussian_mgf`):**
    1D symmetric-interval truncated-Gaussian sub-Gaussian MGF bound (`0 < r₀`, `0 < κ`, `g : ℝ`):
    `∫_{-r₀}^{r₀} exp(g x - (κ/2) x²) dx ≤ exp(g² / (2 κ)) * ∫_{-r₀}^{r₀} exp(-(κ/2) x²)`. -/
theorem anderson_1d_truncated_gaussian_mgf {r₀ κ : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ) (g : ℝ) :
    (∫ x in (-r₀)..r₀, Real.exp (g * x - (κ / 2) * x ^ 2)) ≤
      Real.exp (g ^ 2 / (2 * κ)) * (∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) := by
  have hwlog : ∀ t : ℝ, 0 ≤ t →
      (∫ x in (-r₀)..r₀, Real.exp (t * x - (κ / 2) * x ^ 2)) ≤
        Real.exp (t ^ 2 / (2 * κ)) * (∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) := by
    intro t ht
    set μ : ℝ := t / κ
    have hμ_nn : 0 ≤ μ := div_nonneg ht hκ.le
    have hcomp : ∀ x : ℝ,
        Real.exp (t * x - (κ / 2) * x ^ 2) =
          Real.exp (t ^ 2 / (2 * κ)) * Real.exp (-(κ / 2) * (x - μ) ^ 2) := fun x ↦ by
      rw [← Real.exp_add]
      congr 1
      dsimp only [μ]
      field_simp [hκ.ne']
      ring
    simp_rw [hcomp]
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hshift :
        (∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * (x - μ) ^ 2)) =
          ∫ u in (-r₀ - μ)..(r₀ - μ), Real.exp (-(κ / 2) * u ^ 2) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ Real.exp (-(κ / 2) * u ^ 2)) μ (a := -r₀) (b := r₀)
      exact h
    rw [hshift]
    exact shifted_interval_gauss_le_centered hr₀.le hκ.le hμ_nn
  rcases le_total 0 g with hg | hg
  · exact hwlog g hg
  · have hneg := hwlog (-g) (neg_nonneg.mpr hg)
    have hsq : (-g) ^ 2 = g ^ 2 := neg_sq g
    rw [hsq] at hneg
    have hrefl :
        (∫ x in (-r₀)..r₀, Real.exp (g * x - (κ / 2) * x ^ 2)) =
          ∫ x in (-r₀)..r₀, Real.exp ((-g) * x - (κ / 2) * x ^ 2) := by
      have h := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ Real.exp (g * u - (κ / 2) * u ^ 2)) (a := -r₀) (b := r₀)
      rw [neg_neg] at h
      refine h.symm.trans (intervalIntegral.integral_congr fun x _ ↦ ?_)
      congr 1
      ring
    rwa [hrefl]

private lemma interval_gauss_nonneg {r₀ κ : ℝ} (hr₀ : 0 < r₀) (g : ℝ) :
    0 ≤ ∫ x in (-r₀)..r₀, Real.exp (g * x - (κ / 2) * x ^ 2) :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le

/-- **`PUCF2a'` (`truncated_cube_anderson_subgaussian_mgf`):**
    Multi-coordinate product-cube tensorization across any `[Fintype ι]` (`such as NonTreeLink4D ×
    Fin d_G`) with dimension-free prefactor `1`. -/
theorem truncated_cube_anderson_subgaussian_mgf {ι : Type*} [Fintype ι]
    {r₀ κ : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ) (g : ι → ℝ) :
    (∏ i : ι, ∫ x in (-r₀)..r₀, Real.exp (g i * x - (κ / 2) * x ^ 2)) ≤
      Real.exp ((∑ i : ι, (g i) ^ 2) / (2 * κ)) *
        (∏ _i : ι, ∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) := by
  calc (∏ i : ι, ∫ x in (-r₀)..r₀, Real.exp (g i * x - (κ / 2) * x ^ 2))
      ≤ ∏ i : ι,
          (Real.exp ((g i) ^ 2 / (2 * κ)) *
            (∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2))) :=
        Finset.prod_le_prod₀ (fun i _ ↦ interval_gauss_nonneg hr₀ (g i))
          (fun i _ ↦ anderson_1d_truncated_gaussian_mgf hr₀ hκ (g i))
    _ = (∏ i : ι, Real.exp ((g i) ^ 2 / (2 * κ))) *
          (∏ i : ι, ∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) :=
        Finset.prod_mul_distrib
    _ = Real.exp ((∑ i : ι, (g i) ^ 2) / (2 * κ)) *
          (∏ i : ι, ∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) := by
        rw [← Real.exp_sum, Finset.sum_div]

/-- **`PUCF2b` (`asymmetric_interval_violates_subgaussian_mgf`):**
    On the asymmetric interval `[0, 1]` at `g = 1 / 2, κ = 1`, `∫_0^1 exp(x/2 - x^2/2) dx`
    strictly exceeds `exp((1/2)^2 / 2) * ∫_0^1 exp(-x^2 / 2) dx`, proving symmetry `[-r₀, r₀]` in
    `truncated_cube_anderson_subgaussian_mgf` cannot be dropped. -/
theorem asymmetric_interval_violates_subgaussian_mgf :
    Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2 / 2))) <
      ∫ x in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * x - x ^ 2 / 2) := by
  set f : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 2))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg)
  have hcomp : ∀ x : ℝ,
      Real.exp ((1 / 2 : ℝ) * x - x ^ 2 / 2) =
        Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * f (x - 1 / 2) := fun x ↦ by
    dsimp only [f]
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hcomp]
  rw [intervalIntegral.integral_const_mul]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hshift : (∫ x in (0 : ℝ)..1, f (x - 1 / 2)) = ∫ u in (-(1 / 2 : ℝ))..(1 / 2), f u := by
    have h := intervalIntegral.integral_comp_sub_right f (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1)
    have ha : (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) := by ring
    have hb : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rwa [ha, hb] at h
  rw [hshift]
  have hch1 : (∫ u in (-(1 / 2 : ℝ))..0, f u) + (∫ u in (0 : ℝ)..(1 / 2), f u) =
      ∫ u in (-(1 / 2 : ℝ))..(1 / 2), f u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-(1 / 2 : ℝ)) 0)
      (hf_cont.intervalIntegrable 0 (1 / 2 : ℝ))
  have hch2 : (∫ u in (0 : ℝ)..(1 / 2), f u) + (∫ u in (1 / 2 : ℝ)..1, f u) =
      ∫ u in (0 : ℝ)..1, f u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (1 / 2 : ℝ))
      (hf_cont.intervalIntegrable (1 / 2 : ℝ) 1)
  have hsub_l : (∫ u in (-(1 / 2 : ℝ))..0, f u) = ∫ s in (0 : ℝ)..(1 / 2), f (s - 1 / 2) := by
    have h := intervalIntegral.integral_comp_sub_right f (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    have ha : (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) := by ring
    have hb : (1 / 2 : ℝ) - 1 / 2 = 0 := by ring
    rw [ha, hb] at h
    exact h.symm
  have hsub_r : (∫ u in (1 / 2 : ℝ)..1, f u) = ∫ s in (0 : ℝ)..(1 / 2), f (s + 1 / 2) := by
    have h := intervalIntegral.integral_comp_add_right f (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    have ha : (0 : ℝ) + 1 / 2 = 1 / 2 := by ring
    have hb : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    rw [ha, hb] at h
    exact h.symm
  have hdiff_int :
      (∫ s in (0 : ℝ)..(1 / 2), f (s - 1 / 2)) - (∫ s in (0 : ℝ)..(1 / 2), f (s + 1 / 2)) =
        ∫ s in (0 : ℝ)..(1 / 2), (f (s - 1 / 2) - f (s + 1 / 2)) :=
    (intervalIntegral.integral_sub
      ((hf_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 (1 / 2))
      ((hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / 2))).symm
  have hg_cont : Continuous (fun s : ℝ ↦ f (s - 1 / 2) - f (s + 1 / 2)) :=
    (hf_cont.comp (continuous_id.sub continuous_const)).sub
      (hf_cont.comp (continuous_id.add continuous_const))
  have hg_nn : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ f (s - 1 / 2) - f (s + 1 / 2) := by
    intro s hs
    have hle : f (s + 1 / 2) ≤ f (s - 1 / 2) := by
      dsimp only [f]
      refine Real.exp_le_exp.mpr ?_
      have hid : (s + 1 / 2) ^ 2 - (s - 1 / 2) ^ 2 = 2 * s := by ring
      linarith [hs.1]
    linarith
  set δ₀ : ℝ := Real.exp (-(1 / 32 : ℝ)) - Real.exp (-(9 / 32 : ℝ))
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    have hlt : Real.exp (-(9 / 32 : ℝ)) < Real.exp (-(1 / 32 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hg_floor : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), δ₀ ≤ f (s - 1 / 2) - f (s + 1 / 2) := by
    intro s hs
    have h1 : Real.exp (-(1 / 32 : ℝ)) ≤ f (s - 1 / 2) := by
      dsimp only [f]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (s - 1 / 2) ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith [hs.1, hs.2]
      linarith
    have h2 : f (s + 1 / 2) ≤ Real.exp (-(9 / 32 : ℝ)) := by
      dsimp only [f]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (9 / 16 : ℝ) ≤ (s + 1 / 2) ^ 2 := by nlinarith [hs.1]
      linarith
    dsimp only [δ₀]
    linarith
  have hsplit_half :
      (∫ s in (0 : ℝ)..(1 / 4), (f (s - 1 / 2) - f (s + 1 / 2))) +
        (∫ s in (1 / 4 : ℝ)..(1 / 2), (f (s - 1 / 2) - f (s + 1 / 2))) =
      ∫ s in (0 : ℝ)..(1 / 2), (f (s - 1 / 2) - f (s + 1 / 2)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / 4))
      (hg_cont.intervalIntegrable (1 / 4) (1 / 2))
  have hint_l : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4), (f (s - 1 / 2) - f (s + 1 / 2)) :=
    intervalIntegral.integral_nonneg (by norm_num) hg_nn
  have hint_r : (1 / 4 : ℝ) * δ₀ ≤
      ∫ s in (1 / 4 : ℝ)..(1 / 2), (f (s - 1 / 2) - f (s + 1 / 2)) := by
    have hconst : (∫ _s in (1 / 4 : ℝ)..(1 / 2), δ₀) = (1 / 4 : ℝ) * δ₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable (1 / 4) (1 / 2))
      (hg_cont.intervalIntegrable (1 / 4) (1 / 2))
      hg_floor
  have hint_pos : 0 < ∫ s in (0 : ℝ)..(1 / 2), (f (s - 1 / 2) - f (s + 1 / 2)) := by
    rw [← hsplit_half]
    have hq_pos : 0 < (1 / 4 : ℝ) * δ₀ := mul_pos (by norm_num) hδ₀_pos
    linarith
  linarith [hch1, hch2, hsub_l, hsub_r, hdiff_int, hint_pos]

/-! ## Section 4 (`PUCF3` & `PUCF4`): Pure-UV Weibull Moment Weld & `β ≥ 204` `GD2` Threshold -/

/-- **`PUCF3` (`pureUV_curvedNonTree_weibull_joint_moment_le`):**
    Pure-UV (`∀ β ≥ β_UV`, zero cold-box hypothesis) multi-channel joint Weibull product moment
    bound across every compact connected simple Lie group `(G, L)`: combines monotonicity of
    `kappaPureUVBE L a β` on `[β_UV, ∞)` with `WJMC1` (`joint_weibull_mgf_product_moment_le`). -/
theorem pureUV_curvedNonTree_weibull_joint_moment_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E_good : Set Ω) (hE : MeasurableSet E_good)
    {k R : ℕ} (L_pow : Fin k → ℕ) (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i)
    {a β_UV β M_mgf : ℝ} (ha : 0 < a) (hβ_UV : 0 ≤ β_UV) (hβ : β_UV ≤ β) (hM : 0 ≤ M_mgf)
    (X Y : Fin k → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hY_nn : ∀ i ω, ω ∈ E_good → 0 ≤ Y i ω)
    (hmaj : ∀ i ω, ω ∈ E_good →
      |X i ω| ≤
        (c i / kappaPureUVBE L a β ^ (L_pow i)) * ((R : ℝ)⁻¹) ^ (4 * L_pow i) *
          (Y i ω) ^ (L_pow i))
    (hexp_int : Integrable
      (fun ω ↦ E_good.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω) μ)
    (hexp_le :
      ∫ ω, E_good.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω ∂μ ≤ M_mgf ^ k) :
    ∫ ω, E_good.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤
      (∏ i : Fin k,
        ((c i / kappaPureUVBE L a β_UV ^ (L_pow i)) * M_mgf *
          (L_pow i : ℝ) ^ (L_pow i)) * ((R : ℝ)⁻¹) ^ (4 * L_pow i)) *
        (Nat.factorial k : ℝ) ^ 2 := by
  obtain ⟨hk_uv_pos, _, _⟩ := kappaPureUVBE_pos_and_mono L ha hβ_UV le_rfl
  obtain ⟨_, _, hk_mono⟩ := kappaPureUVBE_pos_and_mono L ha hβ_UV hβ
  let c_uv : Fin k → ℝ := fun i ↦ c i / kappaPureUVBE L a β_UV ^ (L_pow i)
  have hc_uv_nn : ∀ i : Fin k, 0 ≤ c_uv i := fun i ↦
    div_nonneg (hc i) (pow_pos hk_uv_pos (L_pow i)).le
  have hmaj_uv : ∀ (i : Fin k) (ω : Ω), ω ∈ E_good →
      |X i ω| ≤ c_uv i * ((R : ℝ)⁻¹) ^ (4 * L_pow i) * (Y i ω) ^ (L_pow i) := by
    intro i ω hω
    have hpow_le : kappaPureUVBE L a β_UV ^ (L_pow i) ≤ kappaPureUVBE L a β ^ (L_pow i) :=
      pow_le_pow_left₀ hk_uv_pos.le hk_mono (L_pow i)
    have hdiv_le : c i / kappaPureUVBE L a β ^ (L_pow i) ≤ c_uv i :=
      div_le_div_of_nonneg_left (hc i) (pow_pos hk_uv_pos (L_pow i)) hpow_le
    have hrhs_nn : 0 ≤ ((R : ℝ)⁻¹) ^ (4 * L_pow i) * (Y i ω) ^ (L_pow i) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) _)
        (pow_nonneg (hY_nn i ω hω) _)
    calc |X i ω|
        ≤ (c i / kappaPureUVBE L a β ^ (L_pow i)) * ((R : ℝ)⁻¹) ^ (4 * L_pow i) *
            (Y i ω) ^ (L_pow i) := hmaj i ω hω
      _ = (c i / kappaPureUVBE L a β ^ (L_pow i)) *
            (((R : ℝ)⁻¹) ^ (4 * L_pow i) * (Y i ω) ^ (L_pow i)) := mul_assoc _ _ _
      _ ≤ c_uv i * (((R : ℝ)⁻¹) ^ (4 * L_pow i) * (Y i ω) ^ (L_pow i)) :=
          mul_le_mul_of_nonneg_right hdiv_le hrhs_nn
      _ = c_uv i * ((R : ℝ)⁻¹) ^ (4 * L_pow i) * (Y i ω) ^ (L_pow i) :=
          (mul_assoc _ _ _).symm
  exact (joint_weibull_mgf_product_moment_le μ E_good hE L_pow c_uv hc_uv_nn hM
    X Y hX hY_nn hmaj_uv hexp_int hexp_le).2

/-- **`PUCF4` (`pureUV_gd2_peierls_kpThreshold_204`):**
    Two-sided `Pass 162` quantitative pure-UV `96`-plaquette `GD2` Kotecky-Preiss threshold:
    1. At `β = 200`, `96 * 16 * exp(-200 / 16) > 1 / (80 * exp 1)` (`β = 200` fails);
    2. For all `β ≥ 204`, `96 * 16 * exp(-β / 16) < 1 / (80 * exp 1)` (`strictly inside the
       Kotecky-Preiss cell convergence threshold`). -/
theorem pureUV_gd2_peierls_kpThreshold_204 :
    (1 / (80 * Real.exp 1) < 96 * 16 * Real.exp (-(200 : ℝ) / 16)) ∧
    (∀ β : ℝ, 204 ≤ β → 96 * 16 * Real.exp (-β / 16) < 1 / (80 * Real.exp 1)) := by
  have h80e_pos : 0 < 80 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  constructor
  · have hstep_32 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 32 : ℝ))
      linarith
    have hexp_inv32 : Real.exp (1 / 32 : ℝ) ≤ 32 / 31 := by
      rw [show (1 / 32 : ℝ) = -(-(1 / 32 : ℝ)) by ring, Real.exp_neg]
      calc (Real.exp (-(1 / 32 : ℝ)))⁻¹
          ≤ (31 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hstep_32
        _ = 32 / 31 := by norm_num
    have hexp_11_5 : Real.exp (23 / 2 : ℝ) ≤ (32 / 31 : ℝ) ^ 368 := by
      have heq : (23 / 2 : ℝ) = (368 : ℕ) * (1 / 32 : ℝ) := by norm_num
      rw [heq, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_inv32 368
    have hnum_lt : (32 / 31 : ℝ) ^ 368 < 122880 := by
      have h46 : (32 / 31 : ℝ) ^ 46 < 431 / 100 := by norm_num
      have h46_nn : (0 : ℝ) ≤ (32 / 31 : ℝ) ^ 46 := by positivity
      have h368 : (368 : ℕ) = 46 * 2 * 4 := by norm_num
      calc (32 / 31 : ℝ) ^ 368 = (((32 / 31 : ℝ) ^ 46) ^ 2) ^ 4 := by
            rw [h368, pow_mul, pow_mul]
        _ ≤ (((431 / 100 : ℝ)) ^ 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ h46_nn h46.le 2) 4
        _ < 122880 := by norm_num
    have hexp_lt : Real.exp (23 / 2 : ℝ) < 122880 := hexp_11_5.trans_lt hnum_lt
    have hprod_gt : 1 < (96 * 16 * Real.exp (-(200 : ℝ) / 16)) * (80 * Real.exp 1) := by
      have heq : (96 * 16 * Real.exp (-(200 : ℝ) / 16)) * (80 * Real.exp 1) =
          122880 * Real.exp (-(23 / 2 : ℝ)) := by
        have hexp_eq : Real.exp (-(200 : ℝ) / 16) * Real.exp 1 = Real.exp (-(23 / 2 : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
        calc (96 * 16 * Real.exp (-(200 : ℝ) / 16)) * (80 * Real.exp 1)
            = 122880 * (Real.exp (-(200 : ℝ) / 16) * Real.exp 1) := by ring
          _ = 122880 * Real.exp (-(23 / 2 : ℝ)) := by rw [hexp_eq]
      rw [heq, Real.exp_neg]
      exact (lt_mul_inv_iff₀ (Real.exp_pos _)).mpr (by rw [one_mul]; exact hexp_lt)
    exact (div_lt_iff₀ h80e_pos).mpr hprod_gt
  · intro β hβ
    have he_lb : (685 / 252 : ℝ) ≤ Real.exp 1 := by
      have h8 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 8
      have hsum : (∑ k ∈ Finset.range 8, (1 : ℝ) ^ k / (Nat.factorial k : ℝ)) = 685 / 252 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rwa [hsum] at h8
    have hpow47 : (122880 : ℝ) ^ 4 < (685 / 252 : ℝ) ^ 47 := by norm_num
    have hexp47 : (685 / 252 : ℝ) ^ 47 ≤ Real.exp 47 := by
      have heq : Real.exp 47 = (Real.exp 1) ^ 47 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [heq]
      exact pow_le_pow_left₀ (by norm_num) he_lb 47
    have h4_lt : (122880 : ℝ) ^ 4 < (Real.exp (47 / 4 : ℝ)) ^ 4 := by
      have heq : (Real.exp (47 / 4 : ℝ)) ^ 4 = Real.exp 47 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [heq]
      exact hpow47.trans_le hexp47
    have hexp_11_75 : (122880 : ℝ) < Real.exp (47 / 4 : ℝ) := by
      by_contra hle
      push Not at hle
      have hp := pow_le_pow_left₀ (Real.exp_pos _).le hle 4
      linarith
    have hmono : Real.exp (-β / 16) ≤ Real.exp (-(204 : ℝ) / 16) :=
      Real.exp_le_exp.mpr (by linarith)
    have h204_lt : 96 * 16 * Real.exp (-(204 : ℝ) / 16) < 1 / (80 * Real.exp 1) := by
      rw [lt_div_iff₀ h80e_pos]
      have heq : (96 * 16 * Real.exp (-(204 : ℝ) / 16)) * (80 * Real.exp 1) =
          122880 * Real.exp (-(47 / 4 : ℝ)) := by
        have hexp_eq : Real.exp (-(204 : ℝ) / 16) * Real.exp 1 = Real.exp (-(47 / 4 : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
        calc (96 * 16 * Real.exp (-(204 : ℝ) / 16)) * (80 * Real.exp 1)
            = 122880 * (Real.exp (-(204 : ℝ) / 16) * Real.exp 1) := by ring
          _ = 122880 * Real.exp (-(47 / 4 : ℝ)) := by rw [hexp_eq]
      rw [heq, Real.exp_neg]
      exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
    calc 96 * 16 * Real.exp (-β / 16)
        ≤ 96 * 16 * Real.exp (-(204 : ℝ) / 16) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ < 1 / (80 * Real.exp 1) := h204_lt

end
end Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
