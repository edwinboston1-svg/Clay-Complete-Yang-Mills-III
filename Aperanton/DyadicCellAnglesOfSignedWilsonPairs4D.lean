/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
import Aperanton.FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D
import Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
import Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D

/-!
# The cell angles in the physical Wilson pairs

Write the continuum angular law on a fixed annulus. Its Lipschitz constant there
is independent of the rung. The stress cone need only hold at the first rung.
The shell keeps the entire interval of cell gaps used by the frequent step test.
-/

namespace Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open scoped Real
open Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
  (cellGap_half_bounds)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (two_mul_infNormZ4_cellGap_le)

set_option autoImplicit false
noncomputable section

def cone : Channel → SiteZ4 → Prop
  | .pseudo, _ => True
  | .stress, y => 15 * normSq y ≤ 16 * (y 0 : ℝ)^2

def shell (w : ℕ) (y : SiteZ4) : Prop :=
  128*w + 1 ≤ infNormZ4 y ∧ infNormZ4 y + 1 ≤ 8*(128*w+1)

theorem gaps {w : ℕ} (hw : 0 < w) {a : ℕ → ℝ}
    (ha : ∀ j, a (j + 1) = a j / 2) {x : SpacetimeN 2} {j : ℕ}
    (hx : shell w (cellGap (a j) x)) (i : ℕ) :
    radius w i + 1 ≤ infNormZ4 (cellGap (a (j+i)) x) ∧
    infNormZ4 (cellGap (a (j+i)) x) + 1 ≤ 16 * radius w i := by
  induction i with
  | zero =>
    unfold shell at hx
    simp only [Nat.add_zero, radius, pow_zero, one_mul]
    omega
  | succ i ih =>
    rw [← Nat.add_assoc, ha, radius_step]
    have hl := two_mul_infNormZ4_cellGap_le (a (j+i)) x
    have hh : infNormZ4 (cellGap (a (j+i)/2) x) ≤
        2 * infNormZ4 (cellGap (a (j+i)) x) + 1 := by
      apply Finset.sup_le
      intro μ _
      have h₁ := cellGap_half_bounds (a (j+i)) x μ
      have h₂ := natAbs_le_infNorm (cellGap (a (j+i)) x) μ
      change (cellGap (a (j+i)/2) x μ).natAbs ≤ _
      omega
    omega

def unitGap (r : ℕ) (y : SiteZ4) (μ : Fin 4) : ℝ := (y μ : ℝ) / r

theorem unit_step {r : ℕ} (hr : 0 < r) (a : ℝ) (x : SpacetimeN 2) :
    dist (unitGap (2*r) (cellGap (a/2) x)) (unitGap r (cellGap a x)) ≤ decay r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine (dist_pi_le_iff (decay_pos hr).le).mpr fun μ ↦ ?_
  have hb := cellGap_half_bounds a x μ
  have hc : |(cellGap (a/2) x μ : ℝ) - 2*(cellGap a x μ : ℝ)| ≤ 1 := by
    exact_mod_cast (by rw [abs_le]; constructor <;> omega :
      |cellGap (a/2) x μ - 2*cellGap a x μ| ≤ 1)
  rw [Real.dist_eq, unitGap, unitGap, Nat.cast_mul, Nat.cast_ofNat,
    show (cellGap (a/2) x μ : ℝ) / (2*r) - (cellGap a x μ : ℝ)/r =
      ((cellGap (a/2) x μ : ℝ)-2*(cellGap a x μ : ℝ))/(2*r) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < 2*(r:ℝ))]
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩))

def quad (v : Fin 4 → ℝ) := ∑ μ, v μ ^ 2

def region := Metric.closedBall (0 : Fin 4 → ℝ) 16 ∩ {v | 1 ≤ quad v}

theorem quad_unit (y : SiteZ4) (r : ℕ) : quad (unitGap r y) = normSq y / (r:ℝ)^2 := by
  simp only [quad, normSq, unitGap, div_pow, Finset.sum_div]

theorem unit_mem {r : ℕ} {y : SiteZ4} (hr : 0 < r)
    (hl : r ≤ infNormZ4 y) (hu : infNormZ4 y ≤ 16 * r) : unitGap r y ∈ region := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro μ
    rw [Real.norm_eq_abs, unitGap, abs_div, abs_of_pos (by positivity : 0 < (r:ℝ)),
      div_le_iff₀ (by positivity)]
    exact (abs_coord_le_infNorm y μ).trans (by exact_mod_cast hu)
  · change 1 ≤ quad _
    rw [quad_unit, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (r:ℝ) ≤ infNormZ4 y) 2).trans
      (sq_infNorm_le_normSq y)

def angle (o : Channel) (y : SiteZ4) : ℝ :=
  match o with
  | .pseudo => coeff .pseudo
  | .stress => -offLimit y

def profile (o : Channel) (v : Fin 4 → ℝ) : ℝ :=
  (match o with
  | .pseudo => coeff .pseudo
  | .stress => -(3 * (quad v ^ 2 - 2 * quad v * (v 0 ^ 2 + v 1 ^ 2) +
      8 * v 0 ^ 2 * v 1 ^ 2) / (8 * π ^ 4 * quad v ^ 2))) / quad v ^ 4

theorem profile_lip (o : Channel) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ v ∈ region, ∀ u ∈ region, |profile o v - profile o u| ≤ K * dist v u := by
  have hq : ContDiff ℝ 1 quad := by
    unfold quad
    simp only [Fin.sum_univ_four]
    fun_prop
  have hc : IsCompact region := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hq.continuous)
  have h : LocallyLipschitzOn region (profile o) := by
    intro v hv
    have hp : 0 < quad v := lt_of_lt_of_le zero_lt_one hv.2
    have hd : ContDiffAt ℝ 1 (profile o) v := by
      cases o <;> unfold profile <;> fun_prop (disch := positivity)
    obtain ⟨K,s,hs,hK⟩ := hd.exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,hK⟩
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith_of_compact hc
  refine ⟨K,K.coe_nonneg,fun v hv u hu ↦ ?_⟩
  simpa only [Real.dist_eq] using hK.dist_le_mul v hv u hu

set_option maxHeartbeats 900000 in
-- Match both homogeneous rational angular functions at an integer displacement.
theorem profile_eq (o : Channel) {r : ℕ} {y : SiteZ4} (hr : 0 < r) (hy : 0 < normSq y) :
    profile o (unitGap r y) = angle o y * ((r:ℝ)^8 / normSq y ^ 4) := by
  cases o <;> simp only [profile, quad_unit, angle, offLimit, unitGap] <;> field_simp

def base (o : Channel) := coeff o / (4 * (1024:ℝ)^4)

theorem base_pos (o : Channel) : 0 < base o := div_pos (coeff_pos _) (by norm_num)

theorem profile_lower (o : Channel) {r : ℕ} {y : SiteZ4} (hr : 0 < r)
    (hl : r ≤ infNormZ4 y) (hu : infNormZ4 y ≤ 16 * r) (h : cone o y) :
    2 * base o ≤ profile o (unitGap r y) := by
  have hy : (r:ℝ)^2 ≤ normSq y :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (r:ℝ) ≤ infNormZ4 y) 2).trans
      (sq_infNorm_le_normSq y)
  have hp : 0 < normSq y := lt_of_lt_of_le (by positivity) hy
  have ha : coeff o / 2 ≤ angle o y := by
    cases o with
    | pseudo => exact half_le_self (coeff_pos _).le
    | stress =>
      have hs := offLimit_cone hp h
      change 3 / (8 * π ^ 4) / 2 ≤ -offLimit y
      linarith only [hs,show (3:ℝ)/(8*π^4)/2 = -(-3/(16*π^4)) by ring]
  have hq : normSq y ≤ 1024 * (r:ℝ)^2 := by
    have h₁ : (infNormZ4 y:ℝ) ≤ 16*(r:ℝ) := by exact_mod_cast hu
    nlinarith only [normSq_le y, pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2]
  have hv : 1/(1024:ℝ)^4 ≤ (r:ℝ)^8 / normSq y ^ 4 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le hq 4]
  rw [profile_eq o hr hp]
  exact le_trans (by unfold base; linarith)
    (mul_le_mul ha hv (by norm_num) ((half_pos (coeff_pos o)).le.trans ha))

def fits (N : ℕ) (β : ℝ) (r : ℕ) : Prop :=
  16*(16*r)^36 ≤ N ∧ (((16*r:ℕ):ℝ)^300 ≤ β)

set_option maxHeartbeats 850000 in
-- Pass from the angular limit at the actual cell norm to the dyadic radius.
/-- Uniform at every starting site. The cone is only needed for the initial lower bound. -/
theorem profile_price (o : Channel) :
    ∃ T : ℕ, ∀ {N r : ℕ} [NeZero N] {β : ℝ}, Even N → 0 < r → T ≤ r → fits N β r →
      ∀ (z : Site4D (cube4 N)) (y : SiteZ4), r ≤ infNormZ4 y → infNormZ4 y ≤ 16*r →
      |(r:ℝ)^8 * signal o β z y - profile o (unitGap r y)| ≤ decay r := by
  obtain ⟨T,hT⟩ := weighted_pseudo_law zero_lt_one
  obtain ⟨R,hR⟩ := weighted_stress_law zero_lt_one
  refine ⟨max T R,?_⟩
  rintro N r _ β ⟨l,hl⟩ hr ht ⟨hN,hb⟩ z y h₁ h₂
  have hn : 0 < infNormZ4 y := hr.trans_le h₁
  have he : N = 2*l := hl.trans (two_mul l).symm
  have hl' : 2 ≤ l := by
    have h : 0 < (16*r)^36 := by positivity
    omega
  have hM : 16*(infNormZ4 y)^36 ≤ N :=
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h₂ 36)).trans hN
  have hβ : (infNormZ4 y:ℝ)^300 ≤ β :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₂) 300).trans hb
  have h₃ : infNormZ4 y + 1 ≤ 8 * infNormZ4 y := by omega
  have H : |normSq y ^ 4 * signal o β z y - angle o y| ≤ decay (infNormZ4 y) := by
    unfold decay
    rw [le_div_iff₀ (by positivity), mul_comm, signal_eq, ← abs_neg]
    cases o with
    | pseudo =>
      have h := hT he hl' (by omega : T ≤ infNormZ4 y) hM hβ z (x := y) (le_refl _) h₃
      simp only [mark,angle,coeff]
      convert h using 3
      ring
    | stress =>
      have h := hR he hl' (by omega : R ≤ infNormZ4 y) hM hβ z (x := y) (le_refl _) h₃
      simp only [mark,angle]
      convert h using 3
      ring
  have hq := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₁ : (r:ℝ) ≤ infNormZ4 y)
    2).trans (sq_infNorm_le_normSq y)
  have hp : 0 < normSq y := lt_of_lt_of_le (by positivity) hq
  have h₄ : (r:ℝ)^8 / normSq y ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity), show (r:ℝ)^8 = ((r:ℝ)^2)^4 by ring]
    exact pow_le_pow_left₀ (by positivity) hq 4
  rw [profile_eq o hr hp, show (r:ℝ)^8 * signal o β z y - angle o y * ((r:ℝ)^8 / normSq y ^ 4) =
    (normSq y ^ 4 * signal o β z y - angle o y) * ((r:ℝ)^8 / normSq y ^ 4) by field_simp,
    abs_mul, abs_of_nonneg (show 0 ≤ (r:ℝ)^8 / normSq y ^ 4 by positivity)]
  exact (mul_le_of_le_one_right (abs_nonneg _) h₄).trans (H.trans (decay_anti hr h₁))

end
end Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D
