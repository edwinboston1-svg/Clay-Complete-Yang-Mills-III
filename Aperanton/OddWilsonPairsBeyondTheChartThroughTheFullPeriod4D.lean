/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ReflectionPositivityAtEveryOddWilsonTimeAndSpatialOffset4D
import Aperanton.SignedMasksAndTheStressBudgetAtCouplingPower1264D

/-!
# Odd Wilson pairs at every interior time, beyond the reach of the chart

A chord inside the chart bounds every later ratio from below. The cost
is exponential in separation divided by t. It gives finite positivity
but can tend to zero at a fixed physical separation.
-/

namespace Aperanton.OddWilsonPairsBeyondTheChartThroughTheFullPeriod4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D SignedPerm4
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4)
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D (mark_cont)
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.WilsonStressBoxAndRetention4D (av box box_mono earlyOf displacedOf shift)

open Aperanton.ReflectionPositivityAtEveryOddWilsonTimeAndSpatialOffset4D
open Aperanton.SignedMasksAndTheStressBudgetAtCouplingPower1264D (short_axis)
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D (decay decay_small)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D

set_option autoImplicit false
noncomputable section

def convex (f : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k, interiorTime n k → 0 ≤ f k) ∧
  ∀ k, 1 ≤ k → k+3 < n → f (k+1)^2 ≤ f k * f (k+2)

theorem actual (o : Channel) (β : ℝ) {N n : ℕ} [NeZero N] (z : Site4D (cube4 N))
    (he : N = 2 * n) : convex (odd o β z) n :=
  ⟨fun _ h ↦ odd_nonneg o β z he h,fun k h h' ↦
    midpoint o β z he (p := k) (q := k+2) (r := k+1)
      (by unfold interiorTime; omega) (by unfold interiorTime; omega) (by omega)⟩

theorem forward {f : ℕ → ℝ} {n a t k : ℕ} {g : ℝ}
    (hc : convex f n) (ha : 1 ≤ a) (hg : 0 < g) (h : g ^ t * f a < f (a + t))
    (hk : a + t ≤ k) (hn : k + 2 < n) :
    g * f k ≤ f (k+1) := by
  by_contra! hbad
  have H (r : ℕ) (hr : r ≤ k) (hl : a ≤ r) : f (r+1) < g * f r := by
    induction hr using Nat.decreasingInduction with
    | self => exact hbad
    | of_succ r hr ih =>
      have hb := ih (by omega)
      have hp : 0 < f (r+1) := pos_of_mul_pos_right
        ((hc.1 (r+2) (by unfold interiorTime; omega)).trans_lt hb) hg.le
      have h' := hc.2 r (by omega) (by omega)
      have hrp : 0 < f r := pos_of_mul_pos_left ((sq_pos_of_pos hp).trans_le h')
        (hc.1 _ (by unfold interiorTime; omega))
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith only [h',mul_lt_mul_of_pos_left hb hrp]
  have H' (i : ℕ) (hi : i ≤ t) : f (a+i) ≤ g^i * f a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, pow_succ',mul_assoc]
      exact (H _ (by omega) (by omega)).le.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hg.le)
  exact (not_lt_of_ge (H' t le_rfl)) h

theorem geometric {f : ℕ → ℝ} {n a t k i : ℕ} {g : ℝ}
    (hc : convex f n) (ha : 1 ≤ a) (hg : 0 < g) (h : g ^ t * f a < f (a + t))
    (hk : a + t ≤ k) (hn : k + i + 1 < n) :
    g^i * f k ≤ f (k+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hg.le).trans
      (forward hc ha hg h (by omega) (by omega))

theorem mirror (o : Channel) (β : ℝ) {N n : ℕ} [NeZero N] (z : Site4D (cube4 N))
    (he : N = 2 * n) {i k : ℕ} (h : i + k + 1 = n) :
    odd o β z i = odd o β z k := by
  let x := ax (↑(2*i+1:ℕ))
  let y := ax (↑(2*k+1:ℕ))
  have hh : atSite (atSite z x) y = z := by
    funext μ
    by_cases hμ : μ = 0
    · subst μ
      simp only [atSite,x,y,ax_zero]
      let z₀ : ZMod N := z 0
      change z₀ + ((↑(2*i+1:ℕ):ℤ) : ZMod N) + ((↑(2*k+1:ℕ):ℤ) : ZMod N) = z₀
      rw [add_assoc,← Int.cast_add,← Nat.cast_add,
        show 2*i+1+(2*k+1) = N by omega]
      simp
    · simp [atSite,x,y,ax,hμ]
  change signal o β z x = signal o β z y
  rw [translate o β z (atSite z x) y]
  unfold signal
  rw [hh]
  apply congrArg Neg.neg
  apply congrArg (β^2 * ·)
  apply congrArg (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 N))
  funext U
  rw [mul_comm]

theorem to_midpoint {f : ℕ → ℝ} {n k : ℕ} (hc : convex f n)
    (hs : ∀ i j, i + j + 1 = n → f i = f j)
    (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) : f (k + 1) ≤ f k := by
  by_contra! h
  let b := n-k-1
  have hb : k+1 ≤ b := by unfold b; omega
  have hh (r : ℕ) (hr : k+1 ≤ r) (hr' : r ≤ b) :
      f k < f r ∧ f (r-1) < f r := by
    induction r,hr using Nat.le_induction with
    | base => exact ⟨h,by simpa using h⟩
    | succ r hr ih =>
      obtain ⟨h₀,h₁⟩ := ih (by omega)
      have hl := hc.1 (r-1) (by unfold interiorTime; unfold b at hr'; omega)
      have hp := hl.trans_lt h₁
      have h₂ := hc.2 (r-1) (by omega) (by unfold b at hr'; omega)
      rw [show r-1+1 = r by omega,show r-1+2 = r+1 by omega] at h₂
      have h₃ : f r < f (r+1) := by
        by_contra! h₃
        linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hl,mul_lt_mul_of_pos_right h₁ hp]
      exact ⟨h₀.trans h₃,by simpa using h₃⟩
  exact (hh b hb le_rfl).1.ne (hs k b (by unfold b; omega))

def stepFactor (t : ℕ) := Real.exp (-5/(2*(t:ℝ)))

theorem step_pos (t : ℕ) : 0 < stepFactor t := Real.exp_pos _

theorem step_le (t : ℕ) : stepFactor t ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem power_factor {t : ℕ} (ht : 0 < t) : stepFactor t ^ t < 1 / 12 := by
  rw [stepFactor,← Real.exp_nat_mul,
    show (t:ℝ)*(-5/(2*(t:ℝ))) = -(5/2) by field_simp,Real.exp_neg,← one_div]
  refine one_div_lt_one_div_of_lt (by norm_num) ?_
  have h₁ : (271:ℝ)/100 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₂ := pow_lt_pow_left₀ h₁ (by norm_num) (by decide : (5:ℕ) ≠ 0)
  have h₃ : Real.exp 1 ^ 5 = Real.exp (5/2) ^ 2 := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le
  rw [← h₃]
  exact lt_trans (by norm_num) h₂

def beginAt (t : ℕ) := 3*t - 1

theorem chord_numeric {p q c u v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (hr : q ≤ 27 / 20 * p)
    (hu : |p ^ 8 * u - c| ≤ c / 48) (hv : |q ^ 8 * v - c| ≤ c / 48) :
    0 < v ∧ u/12 < v := by
  have hv₀ : 0 < q^8 * v := by linarith only [(abs_le.mp hv).1,hc]
  have hv' := pos_of_mul_pos_right hv₀ (by positivity)
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hr 8) hv'.le
  refine ⟨hv',lt_of_mul_lt_mul_left ?_ (pow_nonneg hp.le 8)⟩
  linarith only [hc,(abs_le.mp hu).2,(abs_le.mp hv).1,h]

theorem chord (o : Channel) :
    ∃ T : ℕ, 2304 ≤ T ∧ ∀ {N n t : ℕ} [NeZero N] {β : ℝ}, N = 2*n →
      T ≤ t → 16*t^18 ≤ N → (t:ℝ)^126 ≤ β → ∀ z : Site4D (cube4 N),
      let f := odd o β z
      let a := beginAt t
      0 < f (a+t) ∧ stepFactor t ^ t * f a < f (a+t) := by
  obtain ⟨T,_,hT⟩ := short_axis o zero_lt_one
  refine ⟨max 2304 T,le_max_left _ _,?_⟩
  intro N n t _ β he ht hs hb z f a
  have ht' : 2304 ≤ t := by omega
  have hn : 8*t ≤ n := by
    have : t ≤ t^18 := Nat.le_self_pow (by decide) _
    omega
  have h (k : ℕ) (hl : a ≤ k) (hu : k ≤ a+t) :
      |((2*k+1:ℕ):ℝ)^8 * f k - coeff o| ≤ coeff o / 48 := by
    have h₁ := hT he (by omega) (by omega : T ≤ t) hs hb z (2*k+1)
      (by omega) (by unfold a beginAt at hl; omega) (by unfold a beginAt at hu; omega)
    have h₂ := mul_le_mul_of_nonneg_right (decay_small ht') (coeff_pos o).le
    exact h₁.trans (by linarith only [h₂])
  have hr : ((2*(a+t)+1:ℕ):ℝ) ≤ 27/20*((2*a+1:ℕ):ℝ) := by
    have h₀ : 20*(2*(a+t)+1) ≤ 27*(2*a+1) := by unfold a beginAt; omega
    linarith only [show (20:ℝ)*((2*(a+t)+1:ℕ):ℝ) ≤ 27*((2*a+1:ℕ):ℝ) by exact_mod_cast h₀]
  obtain ⟨hv,h₀⟩ := chord_numeric (by positivity) (by positivity) (coeff_pos o) hr
    (h a le_rfl (by omega)) (h _ (by omega) le_rfl)
  have hnn : 0 ≤ f a := odd_nonneg o β z he (by unfold interiorTime a beginAt; omega)
  refine ⟨hv,lt_of_le_of_lt ?_ h₀⟩
  linarith only [mul_le_mul_of_nonneg_right (power_factor (by omega : 0 < t)).le hnn]

def law (f : ℕ → ℝ) (n t : ℕ) : Prop :=
  (∀ k, interiorTime n k → 0 < f k) ∧
  (∀ k i, beginAt t+t ≤ k → k+i+1 < n → stepFactor t ^ i * f k ≤ f (k+i)) ∧
  (∀ k, 1 ≤ k → 2*k+2 ≤ n → f (k+1) ≤ f k)

theorem through_period (o : Channel) :
    ∃ T : ℕ, 2304 ≤ T ∧ ∀ {N n t : ℕ} [NeZero N] {β : ℝ}, N = 2*n →
      T ≤ t → 16*t^18 ≤ N → (t:ℝ)^126 ≤ β → ∀ z : Site4D (cube4 N),
        law (odd o β z) n t := by
  obtain ⟨T,hT,h⟩ := chord o
  refine ⟨T,hT,?_⟩
  intro N n t _ β he ht hs hb z
  let f := odd o β z
  have ha : 1 ≤ beginAt t := by unfold beginAt; omega
  have hc := actual o β z he
  have hm (k : ℕ) (hk : 1 ≤ k) (hn : 2*k+2 ≤ n) : f (k+1) ≤ f k :=
    to_midpoint hc (fun _ _ ↦ mirror o β z he) hk hn
  obtain ⟨hp,hq⟩ := h he ht hs hb z
  have H (k i : ℕ) (hk : beginAt t+t ≤ k) (hn : k+i+1 < n) :
      stepFactor t ^ i * f k ≤ f (k+i) := geometric hc ha (step_pos _) hq hk hn
  refine ⟨?_,H,hm⟩
  intro k hk
  unfold interiorTime at hk
  rcases le_total (beginAt t+t) k with h₁|h₁
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h₁
    exact lt_of_lt_of_le (mul_pos (pow_pos (step_pos t) i) hp)
      (H _ i le_rfl (by omega))
  have hn : 8*t ≤ n := by
    have : t ≤ t^18 := Nat.le_self_pow (by decide) _
    omega
  change 0 < f k
  induction h₁ using Nat.decreasingInduction with
  | self => exact hp
  | of_succ k h ih =>
    exact lt_of_lt_of_le (ih (by unfold beginAt at h; omega))
      (hm k hk.1 (by unfold beginAt at h; omega))

theorem explicit_floor (o : Channel) :
    ∃ T : ℕ, 2304 ≤ T ∧ ∀ {N n t : ℕ} [NeZero N] {β : ℝ}, N = 2*n →
      T ≤ t → 16*t^18 ≤ N → (t:ℝ)^126 ≤ β → ∀ z : Site4D (cube4 N),
      ∀ i, beginAt t+t+i+1 < n →
        stepFactor t ^ i * (47 * coeff o / (48 * (8*(t:ℝ))^8)) ≤
          odd o β z (beginAt t+t+i) := by
  obtain ⟨T,hT,h⟩ := through_period o
  obtain ⟨R,_,hR⟩ := short_axis o zero_lt_one
  refine ⟨max T R,by omega,?_⟩
  intro N n t _ β he ht hs hb z i hi
  have ht' : 2304 ≤ t := by omega
  have hn : 8*t ≤ n := by have : t ≤ t^18 := Nat.le_self_pow (by decide) _; omega
  have hf := h he (by omega : T ≤ t) hs hb z
  let k := beginAt t+t
  have hp := hf.1 k (by unfold k beginAt interiorTime; omega)
  have hr : 2*k+1+1 ≤ 8*t := by unfold k beginAt; omega
  have h₀ := hR he (by omega) (by omega : R ≤ t) hs hb z (2*k+1) (by omega)
    (by unfold k beginAt; omega) hr
  have h₁ : ((2*k+1:ℕ):ℝ) ≤ 8*(t:ℝ) := by exact_mod_cast (by omega : 2*k+1 ≤ 8*t)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 8) hp.le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_pos (step_pos t) i).le)
    (hf.2.1 _ i le_rfl hi)
  rw [div_le_iff₀ (by positivity)]
  change |((2*k+1:ℕ):ℝ)^8 * odd o β z k - coeff o| ≤ _ at h₀
  change _ ≤ odd o β z k * _
  linarith only [(abs_le.mp h₀).1,h₂,
    mul_le_mul_of_nonneg_right (decay_small ht') (coeff_pos o).le]

end
end Aperanton.OddWilsonPairsBeyondTheChartThroughTheFullPeriod4D
