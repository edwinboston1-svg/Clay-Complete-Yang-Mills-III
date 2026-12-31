/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
import Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D
import Aperanton.SiteReflectionSchwarz4D
import Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D

/-!
# Upper curvature from the Wilson defect on the same box

For nearby layers, carry a closed slab of width N from the short circle
of length 2N to the long circle of length 4N. The second moment of its
likelihood ratio uses the comparison at 2N itself. For the far pairs
on the long circle the same comparison controls decay up to one step
short of the antipode. At that last point reflection positivity gives
the required sign. On the short circle use a layer reflection at even
separation and a site reflection at odd separation. Both estimates
retain an eighth power of N.
-/

namespace Aperanton.SameSideWilsonCurvature4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.SiteReflectionSchwarz4D (site_refl_var_nonneg not_isNegHalfLink_of_time)
open Aperanton.SlabPolynomialAlgebra4D (shift0Conf_reflLinkConfig0)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
  (pairAt ymExpect4D_slab_eq_pairAt)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
  (pullConfig carried_local continuous_pullConfig slabTwoSliceFn_pullConfig)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D
  (sq_layMean_le_layPair)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.Klitys (actionVariance)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift signed_variance)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "C" => su2GaugeCarrier
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ

variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * (2 * N))
local notation "P" => cons4 H M
local notation "Q" => cons4 L M
local notation "Ω" => (Link4D P → G)
local notation "Ξ" => (Link3D M → G)
local notation "copySlab" => pullConfig (Ms := M) (0 : ZMod H) (0 : ZMod L)

/-- The exact second moment of the likelihood ratio controls every bounded
continuous observable of the closed half slab. Gauge invariance is unnecessary. -/
theorem slab_shift {t : ℝ} (ht : 0 ≤ t) {F : Ω → ℝ} (hf : Continuous F)
    (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed (0 : ZMod H) N e → U e = V e) → F U = F V)
    {B : ℝ} (hb : ∀ U, |F U| ≤ B) :
    |E t Q (fun U ↦ F (copySlab U)) - E t P F| ≤
      B * Real.sqrt (Real.exp (A t H) - 1) := by
  have hn := NeZero.pos N
  let m := N - 1
  have hm : m + 1 = N := by unfold m; omega
  have hh : H = m + m + 1 + 1 := by omega
  have hc := continuous_charPlaq G R
  have hl' : ∀ U V : Ω, (∀ e : Link4D P, slabClosed (0 : ZMod H) (m+1) e → U e = V e) →
      F U = F V := by rwa [hm]
  let φ := slabTwoSliceFn G χ t (0 : ZMod H) (m+1) F
  let f := fun p : Ξ × Ξ ↦ φ p.1 p.2
  have hf' : Continuous f := continuous_slabTwoSliceFn G hc t (0 : ZMod H) (m+1) hf
  have hcopy : Continuous (fun U : Link4D Q → G ↦ F (copySlab U)) :=
    hf.comp (continuous_pullConfig (0 : ZMod H) (0 : ZMod L))
  have heq : slabTwoSliceFn G χ t (0 : ZMod L) (m+1) (fun U ↦ F (copySlab U)) = φ := by
    funext x y
    exact slabTwoSliceFn_pullConfig G χ t _ _ (by omega) (by omega) (by omega) hl' x y
  rw [ymExpect4D_slab_eq_pairAt G hc t (0 : ZMod L) (n := m) (by omega) hcopy
      (carried_local _ (by omega) hl'),
    ymExpect4D_slab_eq_pairAt G hc t (0 : ZMod H) (n := m) (by omega) hf hl', heq]
  let D := contrast C t M m H
  let Y := fun U : Ω ↦ f (cuts M m H U)
  have hD : Continuous D := contrast_cont C t M m H
  have hY : Continuous Y := hf'.comp
    ((continuous_sliceAt (0 : ZMod H)).prodMk (continuous_sliceAt ((m+1 : ℕ) : ZMod H)))
  have he : E t P (fun U ↦ D U * Y U) =
      E t Q (pairAt φ m 0) - E t P (pairAt φ m 0) := by
    have hpair (k : ℕ) [NeZero k] :
        pairAt φ m (0 : ZMod k) = fun U ↦ f (cuts M m k U) := by
      funext U
      simp only [pairAt, zero_add, f, cuts]
    rw [hpair L, hpair H]
    exact contrast_integral C t M m H hh (F := f) hf'
  rw [← he]
  have hcs := ymExpect4D_cauchy_schwarz_sq hc t hD hY
  have hv : E t P (fun U ↦ D U ^ 2) ≤ Real.exp (A t H) - 1 := by
    refine (contrast_bound C t M m H hh).trans (sub_le_sub ?_ le_rfl)
    apply Real.exp_le_exp.mpr
    have hpos := axisLoss_nonneg C t M m H hh
    have hpos' := axisLoss_nonneg C t M (H-1) L (by omega)
    rw [(kernel_box_facts G R ht N).1]
    change _ ≤ axisLoss C t M H
    linarith only [hpos,hpos']
  have hy : E t P (fun U ↦ Y U ^ 2) ≤ B ^ 2 := by
    refine (ymExpect4D_mono G hc t P (hY.pow 2) (continuous_const (y := B ^ 2)) ?_).trans_eq
      (ymExpect4D_const G hc t P _)
    intro U
    exact sq_le_sq.mpr ((abs_slabTwoSliceFn_le G hc t (0 : ZMod H) (m+1) hf hb
      (cuts M m H U).1 (cuts M m H U).2).trans (le_abs_self B))
  have h0 : 0 ≤ Real.exp (A t H) - 1 :=
    (ymExpect4D_nonneg G hc t P (fun U ↦ sq_nonneg (D U))).trans hv
  have hb0 := (abs_nonneg _).trans (hb (fun _ ↦ 1))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt h0, mul_comm (B ^ 2)]
  exact hcs.trans (mul_le_mul hv hy (ymExpect4D_nonneg G hc t P fun _ ↦ sq_nonneg _) h0)

private theorem lay_copy (t : ℝ) (i : ℕ) (hi : i < N) (U : Link4D Q → G) :
    lay G R t H M (i : ZMod H) (copySlab U) = lay G R t L M (i : ZMod L) U := by
  simpa only [zero_add] using
    lay_pullConfig G R t (Ms := M) (0 : ZMod H) (0 : ZMod L) (k := i) (by omega) U

private theorem lay_local (t : ℝ) (i : ℕ) (hi : i < N) (U V : Ω)
    (h : ∀ e : Link4D P, slabClosed (0 : ZMod H) N e → U e = V e) :
    lay G R t H M (i : ZMod H) U = lay G R t H M (i : ZMod H) V := by
  simpa only [zero_add] using lay_congr_of_slabClosed G R t (0 : ZMod H) N i hi h

private theorem mean_shift {t : ℝ} (ht : 0 ≤ t) :
    |layMean G R t L M - layMean G R t H M| ≤
      layC t 2 M * Real.sqrt (Real.exp (A t H) - 1) := by
  have h0 := NeZero.pos N
  have hl := lay_local N t 0 h0
  have he := lay_copy N t 0 h0
  simp only [Nat.cast_zero] at hl he
  have hs := slab_shift N ht (continuous_lay G R t (0 : ZMod H)) hl
    (fun U ↦ abs_lay_le G R ht 0 U)
  simp_rw [he] at hs
  exact hs

private theorem pair_shift {t : ℝ} (ht : 0 ≤ t) (i : ℕ) (hi : i < N) :
    |layPair G R t L M (i : ZMod L) - layPair G R t H M (i : ZMod H)| ≤
      layC t 2 M ^ 2 * Real.sqrt (Real.exp (A t H) - 1) := by
  have h0 := NeZero.pos N
  have hl := lay_local N t 0 h0
  have he := lay_copy N t 0 h0
  simp only [Nat.cast_zero] at hl he
  have hf : Continuous (fun U : Ω ↦ lay G R t H M 0 U * lay G R t H M (i : ZMod H) U) :=
    (continuous_lay G R t _).mul (continuous_lay G R t _)
  have hs := slab_shift N ht hf
    (fun U V h ↦ congrArg₂ (· * ·) (hl U V h) (lay_local N t i hi U V h))
    (B := layC t 2 M ^ 2) (fun U ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_lay_le G R ht 0 U) (abs_lay_le G R ht _ U)
        (abs_nonneg _) (layC_nonneg ht 2))
  simp_rw [he,lay_copy N t i hi] at hs
  exact hs

private def cov (t : ℝ) (k : ℕ) [NeZero k] (i : ℕ) :=
  layPair G R t k M (i : ZMod k) - layMean G R t k M ^ 2

private theorem cov_flip (t : ℝ) (k : ℕ) [NeZero k] (i j : ℕ) (h : i + j = k) :
    cov N t k i = cov N t k j := by
  have he : (i : ZMod k) = -(j : ZMod k) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, h, ZMod.natCast_self]
  unfold cov
  rw [he, layPair_neg G R t]

private theorem near {t : ℝ} (ht : 0 ≤ t) (i : ℕ) (hi : i < N) :
    |cov N t H i - cov N t L i| ≤
      3 * layC t 2 M ^ 2 * Real.sqrt (Real.exp (A t H) - 1) := by
  have h := mean_shift N ht
  have hh := layMean_bounds G R ht H (Ms := M)
  have hf := layMean_bounds G R ht L (Ms := M)
  obtain ⟨hs,hs'⟩ := abs_le.mp (pair_shift N ht i hi)
  have hm := mul_le_mul h
    (show layMean G R t L M + layMean G R t H M ≤ 2 * layC t 2 M by linarith only [hh.2,hf.2])
    (add_nonneg hf.1 hh.1) (mul_nonneg (layC_nonneg ht 2) (Real.sqrt_nonneg _))
  rw [← abs_of_nonneg (add_nonneg hf.1 hh.1), ← abs_mul] at hm
  obtain ⟨ha,hb⟩ := abs_le.mp hm
  unfold cov
  exact abs_le.mpr (by constructor <;> linarith only [hs,hs',ha,hb])

/-- Site reflection exchanges the layers at k and −1−k. These are opposite
when N = 2k+1. At even N the reflected word inequality supplies the sign. -/
private theorem antipode (hN : 4 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cov N t H N := by
  rcases Nat.even_or_odd N with ⟨k,hk⟩|⟨k,hk⟩
  · have hpos := sq_layMean_le_layPair G R ht (Ms := M) (k-1) (k-1) H (by omega)
    rw [show 2 * (k-1) + 2 = N by omega] at hpos
    exact sub_nonneg.mpr hpos
  have hn := NeZero.pos N
  have hL : (cons4 H M) 0 = 2 * N := rfl
  have hl (U V : Ω) (hu : ∀ e : Link4D P, ¬ isNegHalfLink N e → U e = V e) :
      lay G R t H M (k : ZMod H) U = lay G R t H M (k : ZMod H) V := by
    apply lay_local N t k (by omega) U V
    intro e he
    apply hu
    obtain ⟨j,hj,heq,htl⟩ : ∃ j : ℕ, j ≤ N ∧ linkTime e = (j : ZMod H) ∧
        (e.2 = 0 → j < N) := by
      rcases he with ⟨_,j,hj,heq⟩|⟨hs,j,hj,heq⟩
      · exact ⟨j,hj.le,by simpa only [zero_add] using heq,fun _ ↦ hj⟩
      · exact ⟨j,by omega,by simpa only [zero_add] using heq,fun h ↦ (hs h).elim⟩
    apply not_isNegHalfLink_of_time hL hn (m := (j : ℤ)) (by omega) (by omega)
    · rw [Int.cast_natCast]
      exact heq
    · intro h
      exact_mod_cast htl h
  have hmirror (U : Ω) :
      lay G R t H M (k : ZMod H) (reflLinkConfig0 U) =
        lay G R t H M (-1 + -(k : ZMod H)) U := by
    have he := lay_shift0Conf G R t (k : ℤ) (0 : ZMod H) (reflLinkConfig0 U)
    rw [zero_add,Int.cast_natCast,shift0Conf_reflLinkConfig0,lay_reflLinkConfig0,
      lay_shift0Conf,Int.cast_neg,Int.cast_natCast] at he
    exact he.symm
  have hp := site_refl_var_nonneg hL hn (continuous_charPlaq G R)
    (charPlaq_conj G R) (charPlaq_inv G R) t (continuous_lay G R t (k : ZMod H)) hl
  have hg : (k : ZMod H) - (-1 + -(k : ZMod H)) = (N : ZMod H) := by
    have h : 2 * k + 1 = N := by omega
    calc
      _ = ((2 * k + 1 : ℕ) : ZMod H) := by push_cast; ring
      _ = _ := congrArg (fun n : ℕ ↦ (n : ZMod H)) h
  simp_rw [hmirror] at hp
  rw [expect_lay_mul_lay,expect_lay,hg] at hp
  exact hp

private def powerLoss (t : ℝ) := (Real.exp (A t H) - 1) ^ (((N : ℝ) - 4) / (2 * (N : ℝ)))

omit [NeZero N] in
private theorem controls (hN : 4 ≤ N) {t : ℝ} (hA : A t H < Real.log 2) :
    0 ≤ Real.exp (A t H) - 1 ∧ Real.exp (A t H) - 1 ≤ 1 ∧
    Real.exp (A t H) - 1 ≤ powerLoss N t ∧
    Real.sqrt (Real.exp (A t H) - 1) ≤ powerLoss N t := by
  have h0 : 0 ≤ A t H := (interfaceICrit_swapDefect4D_char G R).hA_nonneg _ _
  have he : 0 ≤ Real.exp (A t H) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h0)
  have hu : Real.exp (A t H) - 1 ≤ 1 := by
    linarith only [Real.exp_lt_exp.mpr hA, Real.exp_log two_pos]
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < 2 * (N : ℝ) := by linarith
  have hd := div_nonneg (sub_nonneg.mpr hn) hp.le
  have hl : ((N : ℝ) - 4) / (2 * (N : ℝ)) ≤ 1 / 2 :=
    (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨he,hu,?_,?_⟩
  · simpa only [Real.rpow_one,powerLoss] using
      Real.rpow_le_rpow_of_exponent_ge' he hu hd (hl.trans (by norm_num : (1 : ℝ)/2 ≤ 1))
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' he hu hd hl

private theorem far (hN : 4 ≤ N) {t : ℝ} (ht : 0 ≤ t) (hA : A t H < Real.log 2)
    (i : ℕ) (hi : 2 ≤ i) (hn : N ≤ i + 2) (hu : i < H) :
    |cov N t L i| ≤ 13 * layC t 2 M ^ 2 * powerLoss N t := by
  obtain ⟨he,he',heρ,-⟩ := controls N hN hA
  have hd := (kernel_box_facts G R ht N).1
  have h0 : 0 ≤ A t H := (interfaceICrit_swapDefect4D_char G R).hA_nonneg _ _
  have key := layPair_cluster G R ht H L (Ms := M) (h0.trans_eq hd) (hd.symm.trans_lt hA)
    (i - 2) (4 * N - 2 - i) (by omega) (by omega)
  rw [show i - 2 + 2 = i by omega, ← hd, Nat.cast_mul, Nat.cast_ofNat] at key
  have hp : 0 < 2 * (N : ℝ) := by positivity
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (Real.exp (A t H) - 1) ^ (((i-2 : ℕ) : ℝ) / (2 * (N : ℝ))) ≤ powerLoss N t := by
    apply Real.rpow_le_rpow_of_exponent_ge' he he' (div_nonneg (sub_nonneg.mpr h4) hp.le)
    apply div_le_div_of_nonneg_right _ hp.le
    rw [sub_le_iff_le_add]
    exact_mod_cast (show N ≤ i - 2 + 4 by omega)
  have h2 : (Real.exp (A t H) - 1) ^ ((4 * N - 2 - i + 1) / H) ≤ powerLoss N t :=
    (pow_le_of_le_one he he' (Nat.div_pos (by omega) (by omega : 0 < H)).ne').trans heρ
  exact key.trans ((add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring))

/-- At distance 2N the complementary slab is a step too short for the
decay bound. The reflected pair has nonnegative covariance. Its upper
bound follows by reflection from the pair at distance 2N−2. -/
private theorem far_abs (hN : 4 ≤ N) {t : ℝ} (ht : 0 ≤ t) (hA : A t H < Real.log 2)
    (i : ℕ) (hi : N ≤ i) (hj : i ≤ 3 * N) :
    |cov N t L i| ≤ 13 * layC t 2 M ^ 2 * powerLoss N t := by
  rcases lt_trichotomy i H with h|h|h
  · exact far N hN ht hA i (by omega) (by omega) h
  · have hpos := sq_layMean_le_layPair G R ht (Ms := M) (N-1) (N-1) L (by omega)
    rw [show 2 * (N-1) + 2 = i by omega] at hpos
    rw [abs_of_nonneg (show 0 ≤ cov N t L i from sub_nonneg.mpr hpos), h]
    have he : cov N t L H ≤ cov N t L (2 * (N-2) + 2) :=
      sub_le_sub (layPair_antipodal_le G R ht (Ms := M) H (N-2) (by omega)) le_rfl
    exact he.trans ((le_abs_self _).trans (far N hN ht hA _ (by omega) (by omega) (by omega)))
  · rw [cov_flip N t L i (L-i) (by omega)]
    exact far N hN ht hA _ (by omega) (by omega) (by omega)

omit [NeZero N] in
private lemma signed_le (σ x : ℝ) (hs : |σ| ≤ 1) : σ * x ≤ |x| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

private theorem sum_bound (hN : 4 ≤ N) {t : ℝ} (ht : 0 ≤ t) (hA : A t H < Real.log 2)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    σ * ((∑ i ∈ Finset.range H, cov N t H i) - (∑ i ∈ Finset.range L, cov N t L i)) ≤
      (44 * (N : ℝ) + 35) * layC t 2 M ^ 2 * powerLoss N t := by
  have hs := (controls N hN hA).2.2.2
  have hρ := (Real.sqrt_nonneg _).trans hs
  have hb (i : ℕ) (hi : i < N) :
      |cov N t H i - cov N t L i| ≤ 9 * layC t 2 M ^ 2 * powerLoss N t := by
    refine (near N ht i hi).trans (mul_le_mul ?_ hs (Real.sqrt_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h1 (i : ℕ) (hi : i < N) :
      σ * cov N t H i - σ * cov N t L i ≤ 9 * layC t 2 M ^ 2 * powerLoss N t := by
    rw [← mul_sub]
    exact (signed_le σ _ hσ).trans (hb i hi)
  have h2 (i : ℕ) (hi : N + 1 ≤ i) (hj : i < H) :
      σ * cov N t H i - σ * cov N t L (i + H) ≤ 9 * layC t 2 M ^ 2 * powerLoss N t := by
    rw [cov_flip N t H i (H-i) (by omega), cov_flip N t L (i+H) (H-i) (by omega)]
    exact h1 _ (by omega)
  have h3 : σ * cov N t H N ≤
      13 * layC t 2 M ^ 2 * powerLoss N t + 9 * layC t 2 M ^ 2 * powerLoss N t := by
    rcases lt_or_ge σ 0 with hn|hp
    · exact (mul_nonpos_of_nonpos_of_nonneg hn.le (antipode N hN ht)).trans (by positivity)
    · let g := 2 * ((N - 3) / 2) + 2
      have hanti : cov N t H N ≤ cov N t H g :=
        sub_le_sub (layPair_antipodal_le G R ht (Ms := M) N ((N-3)/2) (by omega)) le_rfl
      have hg := h1 g (by unfold g; omega)
      have hf := (signed_le σ _ hσ).trans (far N hN ht hA g (by unfold g; omega)
        (by unfold g; omega) (by unfold g; omega))
      linarith only [mul_le_mul_of_nonneg_left hanti hp,hg,hf]
  have h4 (i : ℕ) (hi : N ≤ i) (hj : i ≤ 3 * N) :
      -(σ * cov N t L i) ≤ 13 * layC t 2 M ^ 2 * powerLoss N t := by
    rw [← neg_mul]
    exact (signed_le (-σ) _ (by rwa [abs_neg])).trans (far_abs N hN ht hA i hi hj)
  have hsum := sum_half_sub_sum_full_le N (by omega) (fun i ↦ σ * cov N t H i)
    (fun i ↦ σ * cov N t L i)
    («A» := 9 * layC t 2 M ^ 2 * powerLoss N t) (B := 13 * layC t 2 M ^ 2 * powerLoss N t)
    (by positivity) (by positivity) h1 h2 h3 h4
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub] at hsum
  exact hsum.trans_eq (by ring)

private theorem variance (t : ℝ) (k : ℕ) [NeZero k] :
    t ^ 2 * actionVariance χ t (cons4 k M) =
      (k : ℝ) * ∑ i ∈ Finset.range k, cov N t k i := by
  simp only [sq_mul_actionVariance_eq_sum_layPair G R t k (Ms := M), sum_zmod_eq_sum_range, cov]

private theorem weighted (hN : 4 ≤ N) {t : ℝ} (ht : 0 < t)
    (hA : swapDefect4D G su2GaugeCarrier.wilsonPlaq t H < Real.log 2)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    σ * weightedShift N t ≤ 589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (2 : ℝ) + 1) ^ 2 *
      (Real.exp (swapDefect4D G su2GaugeCarrier.wilsonPlaq t H) - 1) ^
        (((N : ℝ) - 4) / (2 * (N : ℝ))) := by
  have he : t ^ 2 * weightedShift N t =
      4 * (N : ℝ) * ((∑ i ∈ Finset.range H, cov N t H i) -
        ∑ i ∈ Finset.range L, cov N t L i) := by
    rw [signed_variance]
    change t ^ 2 * Klitys.defectCurvature χ t H = _
    rw [defectCurvature_eq_two_mul_actionVariance_sub G R ht N, mul_sub,
      mul_left_comm (t ^ 2) 2,variance N t H,variance N t L]
    push_cast
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [mul_left_comm (t ^ 2) σ, he, mul_left_comm σ (4 * (N : ℝ))]
  refine (mul_le_mul_of_nonneg_left (sum_bound N hN ht.le hA σ hσ)
    (show 0 ≤ 4 * (N : ℝ) by positivity)).trans_eq ?_
  rw [layC_slice4]
  unfold powerLoss
  change _ = t ^ 2 * (589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (2 : ℝ) + 1) ^ 2 *
      (Real.exp (A t H) - 1) ^ (((N : ℝ) - 4) / (2 * (N : ℝ))))
  ring

/-- Upper bound for the actual signed covariance. Only the defect whose
second derivative is being bounded appears on the right. -/
theorem upper (hN : 4 ≤ N) {t : ℝ} (ht : 0 < t)
    (hA : swapDefect4D G su2GaugeCarrier.wilsonPlaq t H < Real.log 2) :
    weightedShift N t ≤ 589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (2 : ℝ) + 1) ^ 2 *
      (Real.exp (swapDefect4D G su2GaugeCarrier.wilsonPlaq t H) - 1) ^
        (((N : ℝ) - 4) / (2 * (N : ℝ))) := by
  simpa only [one_mul] using weighted N hN ht hA 1 (by norm_num)

/-- The same estimate holds in absolute value at both parities. -/
theorem abs_upper (hN : 4 ≤ N) {t : ℝ} (ht : 0 < t)
    (hA : swapDefect4D G su2GaugeCarrier.wilsonPlaq t H < Real.log 2) :
    |weightedShift N t| ≤ 589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (2 : ℝ) + 1) ^ 2 *
      (Real.exp (swapDefect4D G su2GaugeCarrier.wilsonPlaq t H) - 1) ^
        (((N : ℝ) - 4) / (2 * (N : ℝ))) := by
  refine abs_le.mpr ⟨neg_le.mp ?_,upper N hN ht hA⟩
  simpa only [neg_one_mul] using weighted N hN ht hA (-1) (by norm_num)

end
end Aperanton.SameSideWilsonCurvature4D
