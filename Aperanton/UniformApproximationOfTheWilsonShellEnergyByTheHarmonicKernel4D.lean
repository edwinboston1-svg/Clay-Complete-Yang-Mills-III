/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D

/-!
# A uniform comparison of Wilson shell energy with the lattice harmonic kernel

Take the outer average at radius t^36, with a chart of radius six
times that. The estimates for the signed pair and the insertion have
an error of order t^(-36) before taking square roots. Two summations
over the residual support cost order t^8. The exterior refresh and
interior projection fit the same error bound after scaling the coupling.
The resulting inverse tenth power bound applies simultaneously to
every shell of radius at most t. All constants are independent of
the torus and coupling.
-/

namespace Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (amplitude)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (edges)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (freeError projectionPrice)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw)
open Aperanton.ContinuumO4Restoration4D Aperanton.Peristrophe

set_option autoImplicit false
noncomputable section

/-- The comparison constant is the price at unit radius. -/
structure Scale (t : ℕ) (e : ℤ) (x c : ℝ) : Prop where
  one : (1 : ℝ) ≤ t
  nn : 0 ≤ x
  ref : 0 ≤ c
  bound : x ≤ c * (t : ℝ) ^ e

variable {t : ℕ} {β : ℝ}

namespace Scale

variable {e f : ℤ} {x y c d : ℝ}

theorem fixed (ht : 1 ≤ t) (hc : 0 ≤ c) : Scale t 0 c c :=
  ⟨by exact_mod_cast ht, hc, hc, by simp⟩

theorem radius (ht : 1 ≤ t) : Scale t 1 t 1 :=
  ⟨by exact_mod_cast ht, by positivity, zero_le_one, by simp⟩

theorem up (h : Scale t e x c) (f : ℤ) (hef : e ≤ f) : Scale t f x c :=
  ⟨h.one,h.nn,h.ref,h.bound.trans
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ h.one hef) h.ref)⟩

theorem add (h : Scale t e x c) (k : Scale t e y d) : Scale t e (x + y) (c + d) :=
  ⟨h.one,add_nonneg h.nn k.nn,add_nonneg h.ref k.ref,
    (add_le_add h.bound k.bound).trans_eq (add_mul _ _ _).symm⟩

theorem mul (h : Scale t e x c) (k : Scale t f y d) : Scale t (e + f) (x * y) (c * d) := by
  have ht : 0 < (t : ℝ) := zero_lt_one.trans_le h.one
  refine ⟨h.one,mul_nonneg h.nn k.nn,mul_nonneg h.ref k.ref,
    (mul_le_mul h.bound k.bound k.nn (h.nn.trans h.bound)).trans_eq ?_⟩
  rw [zpow_add₀ ht.ne']
  ring

theorem pow (h : Scale t e x c) (n : ℕ) : Scale t (e * n) (x ^ n) (c ^ n) := by
  refine ⟨h.one,pow_nonneg h.nn _,pow_nonneg h.ref _,
    (pow_le_pow_left₀ h.nn h.bound n).trans_eq ?_⟩
  rw [mul_pow,zpow_mul, zpow_natCast]

theorem div (h : Scale t e x c) (d : ℝ) (hd : 0 ≤ d) : Scale t e (x / d) (c / d) := by
  have k := h.mul (fixed (show 1 ≤ t by exact_mod_cast h.one) (inv_nonneg.mpr hd))
  simpa only [add_zero,div_eq_mul_inv] using k

theorem left (h : Scale t e x c) (d : ℝ) (hd : 0 ≤ d) : Scale t e (d * x) (d * c) := by
  simpa only [zero_add] using (fixed (show 1 ≤ t by exact_mod_cast h.one) hd).mul h

theorem root (h : Scale t (e * 2) x c) : Scale t e (Real.sqrt x) (Real.sqrt c) := by
  refine ⟨h.one,Real.sqrt_nonneg _,Real.sqrt_nonneg _,(Real.sqrt_le_sqrt h.bound).trans_eq ?_⟩
  have ht : 0 < (t : ℝ) := zero_lt_one.trans_le h.one
  rw [Real.sqrt_mul h.ref,zpow_mul,zpow_ofNat, Real.sqrt_sq (by positivity)]

theorem inv (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) : Scale t (-300) β⁻¹ 1 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  refine ⟨ht',by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat]
  exact inv_anti₀ (by positivity) hb

end Scale

def outer (t : ℕ) := t ^ 36
def reach (t : ℕ) := 6 * outer t

private theorem outer_scale (ht : 1 ≤ t) : Scale t 36 (outer t) 1 := by
  have h := (Scale.radius ht).pow 36
  rw [one_pow,one_mul] at h
  rw [outer,Nat.cast_pow]
  exact h

private theorem width_scale (ht : 1 ≤ t) : Scale t 36 (width (reach t)) 16 := by
  have h := (((outer_scale ht).left 6 (by norm_num)).left 2 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 4 by norm_num)).up 36 (by decide))
  unfold width reach
  push_cast
  rw [show (16 : ℝ) = 2 * (6 * 1) + 4 by norm_num]
  exact h

private theorem len_scale (ht : 1 ≤ t) :
    Scale t 36 (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width (reach t)))
      (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 16) := by
  unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
  push_cast
  exact ((width_scale ht).left 4 (by norm_num)).add ((Scale.fixed ht zero_le_one).up 36 (by decide))

private theorem flux_length (ht : 1 ≤ t) :
    Scale t 36 (lengthBound (width (reach t))) (lengthBound 16) := by
  unfold lengthBound
  push_cast
  exact ((width_scale ht).left 8 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 5 by norm_num)).up 36 (by decide))

private theorem flux_scale' (ht : 1 ≤ t) :
    Scale t 72 (fluxBound (width (reach t))) (fluxBound 16) :=
  (((flux_length ht).pow 2).left 9216 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)

private theorem div_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (divCost β (width (reach t))) (divCost 1 16) := by
  have h := Scale.inv ht hb
  have h₁ := ((flux_scale' ht).left 2 (by norm_num)).mul h
  have h₂ := ((h.pow 2).left (128 / Real.exp 1 ^ 2) (by positivity)).up (-228) (by decide)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [show divCost β (width (reach t)) = 2 * fluxBound (width (reach t)) * β⁻¹ +
        128 / Real.exp 1 ^ 2 * (β⁻¹) ^ 2 by unfold divCost; field_simp,
      show divCost 1 16 = 2 * fluxBound 16 * 1 + 128 / Real.exp 1 ^ 2 * 1 ^ 2 by
        unfold divCost; ring]
  exact h₁.add h₂

private theorem cycle_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (cycleCost β (width (reach t))) (cycleCost 1 16) := by
  have h : Scale t 72 (bianchiCost (width (reach t))) (bianchiCost 16) :=
    ((Scale.fixed ht (show (0 : ℝ) ≤ 1440 by norm_num)).up 72 (by decide)).add
      ((((len_scale ht).pow 2).left 16 (by norm_num)).left 596 (by norm_num))
  unfold cycleCost
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((h.left 4 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)).mul (Scale.inv ht hb))

theorem mark_nn : 0 ≤ markPrice := by
  unfold markPrice secondPrice
  positivity

private theorem product_nn : 0 ≤ productPrice := by
  unfold productPrice secondPrice
  positivity

private theorem wick_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (wickPrice β (width (reach t))) (wickPrice 1 16) := by
  have h := Scale.inv ht hb
  have k := cycle_scale ht hb
  have hf : Scale t (-228) (fluxBound (width (reach t)) / β) (fluxBound 16 / 1) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact (flux_scale' ht).mul h
  have hb' : Scale t (-228) (markPrice * secondPrice / β ^ 2)
      (markPrice * secondPrice / 1 ^ 2) := by
    simp only [div_eq_mul_inv,← inv_pow,inv_one]
    exact ((h.pow 2).left _ (mul_nonneg mark_nn (by unfold secondPrice; positivity))).up _
      (by decide)
  have hg : Scale t (-228) (changePrice (width (reach t)) / β) (changePrice 16 / 1) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact ((((flux_length ht).pow 2).left 256 (by norm_num)).mul
      (Scale.fixed ht thirdBound_nn)).mul h
  have hq := div_nonneg product_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have ha : Scale t (-228) (divPrice β (width (reach t))) (divPrice 1 16) :=
    ((((hf.left _ mark_nn).add hb').add hg).add ((div_scale ht hb).left _ hq)).left 4
      (by norm_num)
  have hc : Scale t (-228) (cycPrice β (width (reach t))) (cycPrice 1 16) :=
    ((k.left _ mark_nn).add (k.left _ hq)).left 2 (by norm_num)
  exact (ha.left 32 (by norm_num)).add (hc.left 128 (by norm_num))

private theorem reciprocal (ht : 1 ≤ t) : Scale t (-36) (outer t : ℝ)⁻¹ 1 := by
  refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat,outer,Nat.cast_pow]

private theorem smooth_scale (ht : 1 ≤ t) {x c : ℝ} (h : Scale t (-228) x c) :
    Scale t (-36) (smoothingCost (outer t) x) (smoothingCost 1 c) := by
  unfold smoothingCost
  rw [Nat.cast_one]
  exact (((((outer_scale ht).pow 2).div 2 (by norm_num)).pow 2).mul h).up _ (by decide)

theorem contact_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-36) (contactPrice β (reach t) (outer t)) (contactPrice 1 6 1) := by
  have h : 0 ≤ tailConstant := by
    have h₁ := product_nn
    have h₂ := mark_nn
    unfold tailConstant mixConstant
    positivity
  unfold contactPrice
  rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((reciprocal ht).left _ h).add (smooth_scale ht (wick_scale ht hb))).left 2 (by norm_num)

theorem free_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-36) (freeError β (reach t) (outer t)) (freeError 1 6 1) := by
  have h : Scale t (-228) (projectionPrice β (width (reach t))) (projectionPrice 1 16) :=
    ((div_scale ht hb).left 32 (by norm_num)).add ((cycle_scale ht hb).left 128 (by norm_num))
  have h₁ : Scale t (-36) (mixConstant / outer t) (mixConstant / (1 : ℕ)) := by
    rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact (reciprocal ht).left _ (Real.sqrt_nonneg _)
  have h₂ : Scale t (-36) (64 / (outer t : ℝ) ^ 4) (64 / ((1 : ℕ) : ℝ) ^ 4) := by
    simp only [Nat.cast_one,div_eq_mul_inv,← inv_pow,inv_one]
    exact (((reciprocal ht).pow 4).left 64 (by norm_num)).up _ (by decide)
  exact ((h₁.add (h₂.left 4 (by norm_num))).left 4 (by norm_num)).add
    ((smooth_scale ht h).left 2 (by norm_num))

variable {s : ℕ}

private theorem shifted_scale (ht : 1 ≤ t) (hs : s ≤ t) (a : ℕ) :
    Scale t 1 ((s + a : ℕ) : ℝ) ((1 + a : ℕ) : ℝ) := by
  push_cast
  have h : Scale t 1 s 1 :=
    ⟨by exact_mod_cast ht,by positivity,zero_le_one,by simpa using (Nat.cast_le (α := ℝ)).mpr hs⟩
  exact h.add ((Scale.fixed ht (Nat.cast_nonneg a)).up _ (by decide))

private theorem faces_scale (ht : 1 ≤ t) (hs : s ≤ t) :
    Scale t 4 (faces (s + 1)).card (faces (1 + 1)).card := by
  rw [faces_count,faces_count]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  have h := (((shifted_scale ht hs 1).left (↑(2 : ℕ)) (by norm_num)).add
    ((Scale.fixed ht (Nat.cast_nonneg 1)).up 1 (by decide))).pow 4
  simp only [Nat.cast_add] at h
  exact h.mul (Scale.fixed ht (Nat.cast_nonneg 6))

private theorem edges_scale (ht : 1 ≤ t) (hs : s ≤ t) (a : ℕ) :
    Scale t 4 (edges (s + a)).card (edges (1 + a)).card := by
  rw [edges_count,edges_count]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  have h := (((shifted_scale ht hs a).left (↑(2 : ℕ)) (by norm_num)).add
    ((Scale.fixed ht (Nat.cast_nonneg 1)).up 1 (by decide))).pow 4
  simp only [Nat.cast_add] at h
  exact h.mul (Scale.fixed ht (Nat.cast_nonneg 4))

private theorem compare_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-10) (comparePrice β (reach t) s (outer t)) (comparePrice 1 6 1 1) := by
  have h := faces_scale ht hs
  have hc := Scale.root (e := -18) (contact_scale ht hb)
  have hf := Scale.root (e := -18) (free_scale ht hb)
  have hp := (h.mul (Scale.fixed ht (Real.sqrt_nonneg productPrice))).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 2 by norm_num)).up 4 (by decide))
  exact ((h.pow 2).mul hc).add (((h.mul hf).mul hp).div 2 (by norm_num))

private theorem model_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-20) (modelPrice β (reach t) s) (modelPrice 1 6 1) := by
  have h := shifted_scale ht hs 1
  have ha : Scale t 2 (amplitude (s + 1)) (amplitude (1 + 1)) :=
    ((h.left 16 (by norm_num)).add ((Scale.fixed ht (show (0 : ℝ) ≤ 3 by norm_num)).up _
      (by decide))).mul (h.left 2 (by norm_num))
  have hf : Scale t (-20) (fourthPrice β) (fourthPrice 1) := by
    unfold fourthPrice
    rw [div_eq_mul_inv _ (β ^ 2),div_eq_mul_inv _ ((1 : ℝ) ^ 2),← inv_pow,← inv_pow,inv_one]
    exact (((Scale.inv ht hb).pow 2).left _ (by positivity)).up _ (by decide)
  have h₁ : Scale t (-216) (onePrice β (reach t) s) (onePrice 1 6 1) :=
    ((edges_scale ht hs 0).pow 2).mul ((ha.pow 2).mul (div_scale ht hb))
  have h₂ : Scale t (-208) (twoPrice β (reach t) s) (twoPrice 1 6 1) :=
    ((faces_scale ht hs).pow 2).mul (h₁.left 4 (by norm_num))
  exact ((((h₂.up (-20) (by decide)).left 9 (by norm_num)).add hf).div 32 (by norm_num))

private theorem power_scale (ht : 1 ≤ t) (hs : s ≤ t) :
    Scale t 9 (powerPrice (s + 1)) (powerPrice (1 + 1)) := by
  have h := faces_scale ht hs
  have he : Scale t 1 (edgeFactor (s + 1 + 2)) (edgeFactor (1 + 1 + 2)) :=
    ((((shifted_scale ht hs 3).left 8 (by norm_num)).add
      ((Scale.fixed ht zero_le_one).up _ (by decide))).left 8 (by norm_num))
  have h₁ := (h.mul (Scale.fixed ht (show (0 : ℝ) ≤ 24 by norm_num))).up 5 (by decide)
  have h₂ := (edges_scale ht hs 2).mul (he.left 8 (by norm_num))
  exact (h.left 48 (by norm_num)).mul (h₁.add h₂)

private theorem refresh_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-20) (refreshPrice β (reach t) s) (refreshPrice 1 6 1) := by
  have h : Scale t 76 (weightBudget (reach t) s) (weightBudget 6 1) :=
    (edges_scale ht hs 3).mul ((len_scale ht).pow 2)
  have p := ((power_scale ht hs).pow 2).mul ((h.pow 3).mul (Scale.fixed ht thirdBound_nn))
  unfold refreshPrice
  rw [← div_div _ 8 β,← div_div _ 8 (1 : ℝ)]
  rw [div_eq_mul_inv _ β,div_eq_mul_inv _ (1 : ℝ),inv_one]
  exact (((p.div 8 (by norm_num)).mul (Scale.inv ht hb))).up _ (by decide)

theorem price_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    (t : ℝ) ^ 10 * totalPrice β (reach t) s (outer t) ≤ totalPrice 1 6 1 1 := by
  have h : Scale t (-20) (predictionPrice β (reach t) s) (predictionPrice 1 6 1) :=
    ((model_scale ht hs hb).add (refresh_scale ht hs hb)).left 2 (by norm_num)
  have hp := Scale.root (e := -10) (h.left _ (div_nonneg mark_nn (by norm_num : (0 : ℝ) ≤ 4)))
  have hc : Scale t (-10) (totalPrice β (reach t) s (outer t)) (totalPrice 1 6 1 1) :=
    hp.add ((compare_scale ht hs hb).left (3 / 16) (by norm_num))
  have hh := hc.bound
  rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

theorem chart_sizes {M : ℕ} (ht : 2 ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    width (reach t) ≤ M ∧ 1 ≤ outer t ∧ 2 * (4 * t) + 2 * outer t + 1 < reach t ∧
    32 * (lineLength (outer t) : ℝ) ^ 3 ≤ β := by
  have hk : 4 * t ≤ outer t := by
    have h : 4 ≤ t ^ 2 := (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_left ht 2)
    refine (Nat.mul_le_mul_right t h).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide : 2 + 1 ≤ 36)
  have hr : 2 * (4 * t) + 2 * outer t + 1 < reach t := by unfold reach; omega
  have hs : width (reach t) ≤ M := by unfold width reach; unfold outer at hk; unfold outer; omega
  have hc : 32 * (lineLength (outer t) : ℝ) ^ 3 ≤ β := by
    have h₂ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h₁ : (1 : ℝ) ≤ t := by linarith only [h₂]
    have hl : (lineLength (outer t) : ℝ) ≤ 5 * (t : ℝ) ^ 36 := by
      unfold lineLength outer
      push_cast
      linarith only [one_le_pow₀ h₁ (n := 36)]
    have hv : 4000 ≤ (t : ℝ) ^ 12 :=
      le_trans (by norm_num : (4000 : ℝ) ≤ 2 ^ 12) (pow_le_pow_left₀ (by norm_num) h₂ 12)
    refine le_trans ?_ ((pow_le_pow_right₀ h₁ (show 120 ≤ 300 by decide)).trans hb)
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3,
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (t : ℝ) ^ 108 by positivity)]
  exact ⟨hs,by omega,hr,hc⟩

theorem simultaneous_kernel {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 2 ≤ t) (hsmall : s ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    (t : ℝ) ^ 10 * |β ^ 2 * raw β
      (Set.univ : Set (Link4D (cube4 M) → SU2Group)) s - kernelEnergy s| ≤
      totalPrice 1 6 1 1 := by
  obtain ⟨hs,hk,hr,hc⟩ := chart_sizes ht hM hb
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h := wilson_shell_energy (t := s) he hm hp hs hk hr hc (by omega)
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 10)).trans
    (price_scale (by omega) hsmall hb)

theorem uniform_kernel {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 2 ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    (t : ℝ) ^ 10 * |β ^ 2 * raw β
      (Set.univ : Set (Link4D (cube4 M) → SU2Group)) t - kernelEnergy t| ≤
      totalPrice 1 6 1 1 :=
  simultaneous_kernel he hm ht le_rfl hM hb

end
end Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
