/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D
import Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
import Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D

/-!
# The two lowest nonconstant modes on an actual Wilson line

For every configuration of the other links, integrate a straight
segment against the four-dimensional Wilson density.  Test the
transport against an arbitrary closing element. The displaced trace
and the displaced adjoint character see the same ordered product of
staple directions. Their strengths have a quantitative Turán margin
which multiplies along the segment. Keep every staple and also the
case in which the sum of the staples is zero.
-/

namespace Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.Su2SharpEquipartition4D (qShape_sum)
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D (chi_one)
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def adj (g : G) : ℝ := χ g ^ 2 - 1

theorem adj_cont : Continuous adj := (continuous_chi.pow 2).sub continuous_const

def first (f : G → ℝ) (w : G) := ∫ g, f g * χ (w * g) ∂μH

def second (f : G → ℝ) (w : G) := ∫ g, f g * adj (w * g) ∂μH

structure Pair (f : G → ℝ) (v : G) (a b : ℝ) : Prop where
  one : ∀ w, first f w = a * χ (w * v)
  two : ∀ w, second f w = b * adj (w * v)

theorem spin_one_exact (x : ℝ) : su2SpinCharRatio 1 x = hbK 2 x / hbJ 2 x := by
  rw [(su2SpinChar_low_spins_alignment x).2.2.2.1, su2CharRatio1, weyl_zero, weyl_one]

theorem spin_two_exact (x : ℝ) :
    su2SpinCharRatio 2 x = 1 - 4 * hbJ 4 x / (3 * hbJ 2 x) := by
  by_cases hx : x = 0
  · subst x
    rw [spin_zero 1, four_J4_eq_at_zero, div_self (by have := J_pos 2 0; positivity), sub_self]
  rw [(su2SpinChar_low_spins_alignment x).2.2.2.2.2,
    su2CharRatio2_eq_one_sub_four_ratio1_div hx, su2CharRatio1, weyl_zero, weyl_one, hbK2_eq]
  have := J_pos 2 x
  field_simp

/-- Resolve a test direction along and perpendicular to the pole. -/
theorem resolve (v : G) : ∃ (b : ℝ) (x : G), χ x = 0 ∧ (χ v / 2) ^ 2 + b ^ 2 = 1 ∧
    ∀ g : G, χ (v * g) = χ v / 2 * χ g + b * χ (x * g) := by
  obtain ⟨b,x,_,hb,hx,he⟩ := exists_traceless_polar
    (qShape_sub_re (qShape_rho v)) (sub_re_re (su2FundRep.ρ v))
  have hd : χ v / 2 = (su2FundRep.ρ v 0 0).re := by rw [chi_eq]; ring
  refine ⟨b,x,hx,?_,fun g ↦ ?_⟩
  · rw [hd, hb, qn_sub_re, qn_rho]
    ring
  · rw [← pr_rho, pr_split, he, pr_smul, pr_rho, hd]

def weight (c : ℝ) (g : G) := Real.exp (c * χ g)

def total (c : ℝ) := ∫ g, weight c g ∂μH

theorem total_eq (c : ℝ) : total c = 2 / Real.pi * hbJ 2 (2 * c) := weyl_m0 c

theorem total_pos (c : ℝ) : 0 < total c := by
  rw [total_eq]
  exact mul_pos (by positivity) (J_pos _ _)

theorem class_pair (c : ℝ) (w : G) :
    first (weight c) w = total c * (su2SpinCharRatio 1 (2 * c) * χ w) ∧
    second (weight c) w = total c * (su2SpinCharRatio 2 (2 * c) * adj w) := by
  obtain ⟨b,x,hx,hb,hh⟩ := resolve w
  obtain ⟨h₁,h₂,_⟩ := class_moments_exact c (χ w / 2) b hx
  have he : Continuous (weight c) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_chi)
  have hsq : Integrable (fun g ↦ χ (w * g) ^ 2 * weight c g) μH :=
    integrable_haar (((continuous_chi.comp (continuous_const_mul w)).pow 2).mul he)
  have hj := J_pos 2 (2 * c)
  constructor
  · unfold first
    simp_rw [mul_comm (weight c _), hh]
    rw [show weight c = fun g ↦ Real.exp (c * χ g) from rfl, h₁, spin_one_exact, total_eq]
    field_simp
  · have hi : second (weight c) w =
        (∫ g, χ (w * g) ^ 2 * weight c g ∂μH) - total c := by
      simp only [second, adj, mul_sub, mul_one, mul_comm (weight c _) (_ ^ 2)]
      exact integral_sub hsq (integrable_haar he)
    rw [hi, total_eq, spin_two_exact, adj]
    simp_rw [hh, weight]
    rw [h₂]
    have hb' : b ^ 2 = 1 - (χ w / 2) ^ 2 := by linarith
    rw [hb']
    field_simp
    ring

def shifted (c : ℝ) (v g : G) := weight c (v * g) / total c

theorem translated (c : ℝ) (v w : G) (F : G → ℝ) :
    (∫ g, shifted c v g * F (w * g) ∂μH) =
      (∫ g, weight c g * F (w * v⁻¹ * g) ∂μH) / total c := by
  rw [← integral_mul_left_eq_self (μ := μH) (fun g ↦ shifted c v g * F (w * g)) v⁻¹,
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  simp only [shifted, mul_inv_cancel_left, mul_assoc, div_mul_eq_mul_div]

theorem shifted_pair (c : ℝ) (v : G) :
    Pair (shifted c v) v⁻¹ (su2SpinCharRatio 1 (2 * c)) (su2SpinCharRatio 2 (2 * c)) := by
  constructor
  · intro w
    rw [first, translated, div_eq_iff (total_pos _).ne', mul_comm _ (total c)]
    exact (class_pair c (w * v⁻¹)).1
  · intro w
    rw [second, translated, div_eq_iff (total_pos _).ne', mul_comm _ (total c)]
    exact (class_pair c (w * v⁻¹)).2

section Convolution

variable {f g : G → ℝ} {v u : G} {a b c d : ℝ}

theorem convolve_mode (hf : Continuous f) (hg : Continuous g) (F : G → ℝ)
    (hc : Continuous F) (hs : ∀ x y, F (x * y) = F (y * x))
    (h₁ : ∀ w, (∫ z, f z * F (w * z) ∂μH) = a * F (w * v))
    (h₂ : ∀ w, (∫ z, g z * F (w * z) ∂μH) = c * F (w * u)) (w : G) :
    (∫ z, hconv G f g z * F (w * z) ∂μH) = a * c * F (w * (v * u)) := by
  rw [conv_test (F := fun z ↦ F (w * z)) hf hg (hc.comp (continuous_const_mul w))]
  have he : ∀ y : G, (∫ z, f z * F (w * (z * y)) ∂μH) = a * F (w * v * y) := by
    intro y
    rw [hs (w * v) y, ← mul_assoc, ← h₁]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only
    rw [← mul_assoc w, hs (w * z), mul_assoc]
  simp only [he]
  simp_rw [mul_left_comm (g _) a]
  rw [integral_const_mul, h₂, mul_assoc w, mul_assoc a]

theorem Pair.convolution (h₁ : Pair f v a b) (h₂ : Pair g u c d)
    (hf : Continuous f) (hg : Continuous g) :
    Pair (hconv G f g) (v * u) (a * c) (b * d) := by
  have hs : ∀ x y, χ (x * y) = χ (y * x) := class_comm chi_conj_all
  exact ⟨convolve_mode hf hg χ continuous_chi hs h₁.one h₂.one,
    convolve_mode hf hg adj adj_cont (fun x y ↦ by rw [adj, hs, adj]) h₁.two h₂.two⟩

end Convolution

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {t : ℝ}
local notation "X" => (Link4D N → G)

theorem staple_pole (hN : ∀ i, 2 ≤ N i) (U : X) (e : Link4D N) :
    ∃ (r : ℝ) (v : G), 0 ≤ r ∧ r ≤ 6 ∧
      ∀ g : G, stapleEnergy χ U e g = r * χ (v * g) := by
  obtain ⟨A,hA,hE⟩ := exists_staple_matrix hN U e
  obtain ⟨r,v,hr,_,hw⟩ := exists_polar hA
  have hp (g : G) : stapleEnergy χ U e g = r * χ (v * g) := by
    rw [hE, hw, pr_smul, pr_rho]
  refine ⟨r,v,hr,?_,hp⟩
  let P := Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p)
  have hc : P.card = 6 := by
    rw [show P = linkStaplePlaquettes N e by
      ext p
      simp only [P, mem_filter, mem_univ, true_and, mem_linkStaplePlaquettes_iff]]
    exact card_linkStaplePlaquettes hN e
  obtain ⟨u,hu⟩ := exists_stapleEnergy_eq hN chi_conj_all chi_inv_all U e
  have hs := Finset.sum_le_sum (s := P) (fun p _ ↦
    (le_abs_self _).trans (su2_abs_charPlaq_le_two (u p * v⁻¹)))
  rw [Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have he := hp v⁻¹
  rw [hu, mul_inv_cancel, chi_one] at he
  change (∑ p ∈ P, χ (u p * v⁻¹)) ≤ 6 * (2 : ℝ) at hs
  rw [he] at hs
  linarith

theorem bond_pair (hN : ∀ i, 2 ≤ N i) (ht : 0 ≤ t) (e : Link4D N) (U : X) :
    ∃ (v : G) (z : ℝ), 0 ≤ z ∧ z ≤ 12 * t ∧
      Pair (bond t e U) v (su2SpinCharRatio 1 z) (su2SpinCharRatio 2 z) := by
  obtain ⟨r,v,hr,hr',hp⟩ := staple_pole hN U e
  have he : bond t e U = shifted (t * r) v := by
    funext g
    have hw : ∀ y, Real.exp (t * stapleEnergy χ U e y) = weight (t * r) (v * y) := by
      intro y
      rw [hp, weight, mul_assoc]
    unfold bond
    rw [cond_eq]
    simp_rw [hw]
    rw [integral_mul_left_eq_self]
    rfl
  rw [he]
  refine ⟨v⁻¹,2 * (t * r),by positivity, ?_, shifted_pair _ _⟩
  linarith only [mul_le_mul_of_nonneg_left hr' ht]

/-- One pole for both characters. The pole depends on the exterior. -/
theorem line_pair (hN : ∀ j, 2 ≤ N j) (ht : 0 ≤ t) (i : Fin 4)
    (x : Site4D N) (k : ℕ) (U : X) :
    ∃ (v : G) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ gain 0 (12 * t) ^ (2 ^ k : ℕ) * b ≤ a ^ 2 ∧
      Pair (lineDensity t i x k U) v a b := by
  induction k generalizing x with
  | zero =>
    obtain ⟨v,z,hz,hz',hp⟩ := bond_pair hN ht (x,i) U
    have hh := bounded_spin_margin 0 hz hz'
    rw [(su2SpinChar_low_spins_alignment z).2.1, one_mul] at hh
    exact ⟨v,_,_,spin_nonneg 1 hz,spin_nonneg 2 hz,by simpa using hh,hp⟩
  | succ k ih =>
    let y := iterShiftSite i (2 ^ k) x
    obtain ⟨v,a,b,ha,hb,hm,hp⟩ := ih x
    obtain ⟨u,c,d,hc,hd,hn,hq⟩ := ih y
    refine ⟨v * u,a * c,b * d,mul_nonneg ha hc,mul_nonneg hb hd,?_,
      hp.convolution hq (line_density t i x k U).cont (line_density t i y k U).cont⟩
    have hz : 0 ≤ gain 0 (12 * t) := zero_le_one.trans (gain_gt_one _ _).le
    have hh := mul_le_mul hm hn (mul_nonneg (pow_nonneg hz _) hd) (sq_nonneg _)
    rw [show 2 ^ (k + 1) = (2 ^ k + 2 ^ k : ℕ) by ring, pow_add, mul_mul_mul_comm, mul_pow]
    exact hh

theorem Pair.bound {f : G → ℝ} {v : G} {a b D : ℝ}
    (hp : Pair f v a b) (hb : 0 ≤ b) (hd : 0 ≤ D) (hm : D * b ≤ a ^ 2) (w : G) :
    4 / 3 * D * second f w ≤ (first f w) ^ 2 := by
  rw [hp.one, hp.two, adj, mul_pow]
  have hs := sq_le_sq.mpr ((su2_abs_charPlaq_le_two (w * v)).trans (le_abs_self _))
  have he : 4 / 3 * (χ (w * v) ^ 2 - 1) ≤ χ (w * v) ^ 2 := by linarith only [hs]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hd hb)] :
    (4 : ℝ)/3 * D * (b * (χ (w * v) ^ 2 - 1)) ≤ D * b * χ (w * v) ^ 2)
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))

theorem line_margin (hN : ∀ j, 2 ≤ N j) (ht : 0 ≤ t) (i : Fin 4)
    (x : Site4D N) (k : ℕ) (U : X) (w : G) :
    4 / 3 * gain 0 (12 * t) ^ (2 ^ k : ℕ) * second (lineDensity t i x k U) w ≤
      first (lineDensity t i x k U) w ^ 2 := by
  obtain ⟨_,_,_,_,hb,hm,hp⟩ := line_pair hN ht i x k U
  exact hp.bound hb (pow_nonneg (zero_le_one.trans (gain_gt_one _ _).le) _) hm w

open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul)

local notation "E" => ymExpect4D G χ t N

/-- Exterior-dependent closing transport under the unrestricted Wilson law.
    The square stays inside the outer integral. -/
theorem wilson_margin (hN : ∀ j, 2 ≤ N j) (ht : 0 ≤ t) (i : Fin 4)
    (x : Site4D N) {k : ℕ} (hk : 2 ^ k ≤ N i)
    (w : X → G) (hw : Continuous w)
    (he : ∀ r < 2 ^ k, ∀ U : X, ∀ z : G, w (Function.update U (wire i x r) z) = w U) :
    4 / 3 * gain 0 (12 * t) ^ (2 ^ k : ℕ) *
      E (fun U ↦ adj (w U * axisPathHolonomy U i (2 ^ k) x)) ≤
      E (fun U ↦ first (lineDensity t i x k U) (w U) ^ 2) := by
  have hf : Continuous (Function.uncurry (fun U z ↦ adj (w U * z))) :=
    adj_cont.comp ((hw.comp continuous_fst).mul continuous_snd)
  have ho : Outside i x (2 ^ k) (fun U z ↦ adj (w U * z)) := by
    intro r hr U z
    simp only [he r hr]
  have ha : Continuous (fun U ↦ first (lineDensity t i x k U) (w U)) :=
    continuous_integral_compact μH _ ((line_cont t i x k).mul
      (continuous_chi.comp ((hw.comp continuous_fst).mul continuous_snd)))
  have hb : Continuous (fun U ↦ second (lineDensity t i x k U) (w U)) :=
    continuous_integral_compact μH _ ((line_cont t i x k).mul hf)
  rw [line_identity t i x hk hf ho, ← ymExpect4D_const_mul]
  exact ymExpect4D_mono G continuous_chi t N (continuous_const.mul hb)
    (ha.pow 2) (fun U ↦ line_margin hN ht i x k U (w U))

end
end Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
