/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalSignedEvidenceInTheNormalizedWilsonChild4D
import Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D
import Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D

/-!
# From one terminal excess to both signed Wilson responses

Use U = E₀[T | wall] / E₀T - 1 with the full joint source.
Use H = E₀[X | wall] - E₀X - U. The ordinary conditional at a trial
is a new probability. The density 1 + U needs its own new divisor.
All sign choices share the same nonnegative terminal variable. No
probability estimate on that variable is assumed by the maximal bound.
-/

namespace Aperanton.OrdinaryTerminalExcessForTheTwoWilsonCurrents4D

open MeasureTheory
open Aperanton.LocalSignedEvidenceInTheNormalizedWilsonChild4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)

set_option autoImplicit false
noncomputable section

def energy (u h : ℝ) := (u^2 + h^2) / (2 + u)

def excess (τ u h : ℝ) := max (energy u h - τ ^ 2) 0

theorem excess_nonneg (τ u h : ℝ) : 0 ≤ excess τ u h := le_max_right _ _

theorem scalar_young {u h τ : ℝ} (hu : -1 ≤ u) :
    2 * τ * |u| ≤ energy u h + τ ^ 2 * (2+u) ∧
    2 * τ * |h| ≤ energy u h + τ ^ 2 * (2+u) := by
  have hl : 0 < 2+u := by linarith
  have aux (x : ℝ) (hx : x^2 ≤ u^2+h^2) :
      2 * τ * |x| ≤ energy u h + τ ^ 2 * (2+u) := by
    unfold energy
    rw [← sub_le_iff_le_add, le_div_iff₀ hl]
    linarith only [sq_nonneg (|x| - τ*(2+u)), sq_abs x, hx]
  exact ⟨aux u (by linarith [sq_nonneg h]), aux h (by linarith [sq_nonneg u])⟩


section Opposite
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]

def imbalance (r : ℝ) := (r-1)^2 / (1+r)

def shortfall (r s : ℝ) := (1-r*s) / ((1+r)*(1+s))

theorem opposite_identity {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    imbalance r + imbalance s = (r+s-2) + 4 * shortfall r s := by
  unfold imbalance shortfall
  field_simp
  ring

/-- In the second channel the two site signals have opposite signs.
This is the signed term before taking a maximum or a positive part. -/
theorem opposite_signed {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : ℝ) :
    energy (r-1) (x-(r-1)) + energy (s-1) (-x-(s-1)) =
    2*(r+s-2) + (8*(1-r*s) + (2+r+s)*x^2 + 4*x*(s-r)) / ((1+r)*(1+s)) := by
  unfold energy
  rw [show 2+(r-1) = 1+r by ring, show 2+(s-1) = 1+s by ring]
  field_simp
  ring

theorem one_excess {r : ℝ} (hr : 0 < r) (τ x : ℝ) :
    excess τ (r-1) (x-(r-1)) ≤ 3 * imbalance r + max (2*x^2 - τ ^ 2) 0 := by
  have hi : 0 ≤ imbalance r := by unfold imbalance; positivity
  refine max_le ?_ (by positivity)
  have he : energy (r-1) (x-(r-1)) ≤ 3 * imbalance r + 2*x^2 := by
    unfold energy imbalance
    rw [show 2+(r-1) = 1+r by ring, ← mul_div_assoc]
    field_simp
    linarith only [sq_nonneg (x+(r-1)), mul_nonneg hr.le (sq_nonneg x)]
  linarith only [he, le_max_left (2*x^2-τ ^ 2) 0]

/-- The same fixed pair r,s must be normalized under the same probability.
The ray parameter cannot be selected separately at each point. -/
theorem opposite_excess {r s x : Y → ℝ} (cr : Continuous r) (cs : Continuous s)
    (cx : Continuous x) (pr : ∀ y, 0 < r y) (ps : ∀ y, 0 < s y)
    (nr : (∫ y, r y ∂μ) = 1) (ns : (∫ y, s y ∂μ) = 1) (τ : ℝ) :
    (∫ y, max (excess τ (r y-1) (x y-(r y-1)))
      (excess τ (s y-1) (-x y-(s y-1))) ∂μ) ≤
    12 * (∫ y, shortfall (r y) (s y) ∂μ) + ∫ y, max (2*x y^2-τ ^ 2) 0 ∂μ := by
  have ce {v u : Y → ℝ} (cv : Continuous v) (cu : Continuous u) (pv : ∀ y, 0 < v y) :
      Continuous (fun y ↦ excess τ (v y-1) (u y-(v y-1))) := by
    have ca : Continuous (fun y ↦ v y - 1) := cv.sub continuous_const
    have hn (y) : 2 + (v y-1) ≠ 0 := by linarith only [pv y]
    exact ((((ca.pow 2).add ((cu.sub ca).pow 2)).div (continuous_const.add ca) hn).sub
      continuous_const).max continuous_const
  let D := fun y ↦ shortfall (r y) (s y)
  let J := fun y ↦ max (2*x y^2-τ ^ 2) 0
  have cd : Continuous D :=
    (continuous_const.sub (cr.mul cs)).div
      ((continuous_const.add cr).mul (continuous_const.add cs))
      (fun y ↦ mul_ne_zero (add_pos one_pos (pr y)).ne' (add_pos one_pos (ps y)).ne')
  have cj : Continuous J :=
    ((continuous_const.mul (cx.pow 2)).sub continuous_const).max continuous_const
  have ca : Continuous (fun y ↦ r y + s y - 2) := (cr.add cs).sub continuous_const
  have hi : (∫ y, max (excess τ (r y-1) (x y-(r y-1)))
      (excess τ (s y-1) (-x y-(s y-1))) ∂μ) ≤
      ∫ y, 3*(r y+s y-2) + 12*D y + J y ∂μ := by
    refine integral_mono (intC ((ce cr cx pr).max (ce cs cx.neg ps)))
      (intC (((ca.const_mul 3).add (cd.const_mul 12)).add cj)) ?_
    intro y
    change max (excess τ (r y-1) (x y-(r y-1))) (excess τ (s y-1) (-x y-(s y-1))) ≤
      3*(r y+s y-2) + 12*shortfall (r y) (s y) + max (2*x y^2-τ ^ 2) 0
    have h₁ := one_excess (pr y) τ (x y)
    have h₂ := one_excess (ps y) τ (-x y)
    rw [neg_sq] at h₂
    have h₃ := opposite_identity (pr y) (ps y)
    have h₄ (v : ℝ) (hv : 0 < v) : 0 ≤ imbalance v := by unfold imbalance; positivity
    exact max_le (by linarith only [h₁,h₃,h₄ _ (ps y)]) (by linarith only [h₂,h₃,h₄ _ (pr y)])
  erw [integral_add (intC ((ca.const_mul 3).add (cd.const_mul 12))) (intC cj),
    integral_add (intC (ca.const_mul 3)) (intC (cd.const_mul 12)),
    integral_const_mul, integral_const_mul, integral_sub (intC (cr.add cs)) (integrable_const _),
    integral_add (intC cr) (intC cs), nr, ns, integral_const, probReal_univ, one_smul] at hi
  unfold D J at hi
  linarith only [hi]


open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D
  (pairCost ramp ramp_le_pairCost)

theorem ramp_point {τ l H : ℝ} (hτ : τ ^ 2 ≤ 1 / 32) (hH : 0 ≤ H) (hl : -H ≤ l)
    (b x : ℝ) :
    ramp b (x-l) ≤ Real.exp 3 + (Real.exp b * (2+8*H)) *
      excess τ (Real.exp l-1) (x-(Real.exp l-1)) := by
  have he : energy (Real.exp l-1) (x-(Real.exp l-1)) = pairCost x l := by
    unfold energy pairCost
    rw [show 2+(Real.exp l-1) = 1+Real.exp l by ring]
  refine (ramp_le_pairCost b x l H hH hl).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold excess
  rw [he, max_comm]
  exact max_le_max (sub_le_sub_left hτ _) le_rfl

/-- Use the annulus ramp of root 3018. Both signs are calibrated in
advance. A lower bound on the logarithms suffices for this implication. -/
theorem opposite_ramps {l k x : Y → ℝ} (cl : Continuous l) (ck : Continuous k)
    (cx : Continuous x) (nl : (∫ y, Real.exp (l y) ∂μ) = 1)
    (nk : (∫ y, Real.exp (k y) ∂μ) = 1) {H τ : ℝ}
    (hH : 0 ≤ H) (hl : ∀ y, -H ≤ l y) (hk : ∀ y, -H ≤ k y)
    (ht : τ ^ 2 ≤ 1 / 32) (b : ℝ) :
    (∫ y, max (ramp b (x y-l y)) (ramp b (-x y-k y)) ∂μ) ≤
      Real.exp 3 + Real.exp b * (2+8*H) *
        (12 * (∫ y, shortfall (Real.exp (l y)) (Real.exp (k y)) ∂μ) +
          ∫ y, max (2*x y^2-τ ^ 2) 0 ∂μ) := by
  let Z := fun y ↦ max (excess τ (Real.exp (l y)-1) (x y-(Real.exp (l y)-1)))
      (excess τ (Real.exp (k y)-1) (-x y-(Real.exp (k y)-1)))
  have ce {u v : Y → ℝ} (cu : Continuous u) (cv : Continuous v) :
      Continuous (fun y ↦ excess τ (Real.exp (u y)-1) (v y-(Real.exp (u y)-1))) := by
    have ca : Continuous (fun y ↦ Real.exp (u y)-1) :=
      (Real.continuous_exp.comp cu).sub continuous_const
    have hn (y) : 2+(Real.exp (u y)-1) ≠ 0 := by linarith only [Real.exp_pos (u y)]
    exact ((((ca.pow 2).add ((cv.sub ca).pow 2)).div (continuous_const.add ca) hn).sub
      continuous_const).max continuous_const
  have cz : Continuous Z := (ce cl cx).max (ce ck cx.neg)
  have cr {u : Y → ℝ} (cu : Continuous u) : Continuous (fun y ↦ ramp b (u y)) :=
    (Real.continuous_exp.comp (cu.min continuous_const)).mul
       (continuous_const.add (cu.sub (cu.min continuous_const)))
  let A := Real.exp b * (2+8*H)
  have hA : 0 ≤ A := by unfold A; positivity
  have hi : (∫ y, max (ramp b (x y-l y)) (ramp b (-x y-k y)) ∂μ) ≤
      ∫ y, Real.exp 3 + A*Z y ∂μ := by
    have c₁ : Continuous (fun y ↦ x y-l y) := cx.sub cl
    have c₂ : Continuous (fun y ↦ -x y-k y) := cx.neg.sub ck
    refine integral_mono (intC ((cr c₁).max (cr c₂)))
      (intC (continuous_const.add (cz.const_mul A))) ?_
    intro y
    change max (ramp b (x y-l y)) (ramp b (-x y-k y)) ≤ Real.exp 3 + A*Z y
    exact max_le
      ((ramp_point ht hH (hl y) b (x y)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hA)))
      ((ramp_point ht hH (hk y) b (-x y)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)))
  erw [integral_add (integrable_const _) (intC (cz.const_mul A)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (opposite_excess μ (Real.continuous_exp.comp cl) (Real.continuous_exp.comp ck)
      cx (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
      nl nk τ) hA))

end Opposite

section Trial
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]
variable {U H Z f : Y → ℝ} {τ β : ℝ}

/-- The hypothesis on Z is one-sided. A maximum over the entire list of
sign choices can be used in the very same probability. -/
theorem first_moments (cu : Continuous U) (ch : Continuous H) (cz : Continuous Z)
    (hu : ∀ y, -1 ≤ U y) (ht : 0 < τ) (hc : τ ≤ 1 / 32)
    (hz : ∀ y, excess τ (U y) (H y) ≤ Z y) (hm : (∫ y, Z y ∂μ) ≤ τ ^ 2) :
    (∫ y, |U y| ∂μ) ≤ 3*τ ∧ (∫ y, |H y| ∂μ) ≤ 3*τ := by
  have aux {v : Y → ℝ} (cv : Continuous v)
      (hv : ∀ y, 2 * τ * |v y| ≤ energy (U y) (H y) + τ ^ 2 * (2 + U y)) :
      2 * (∫ y, |v y| ∂μ) ≤ 4*τ + τ * (∫ y, |U y| ∂μ) := by
    have hi : (∫ y, 2*τ * |v y| ∂μ) ≤ ∫ y, Z y + 3*τ ^ 2 + τ ^ 2 * |U y| ∂μ := by
      refine integral_mono (intC (continuous_const.mul cv.abs))
        (intC ((cz.add continuous_const).add (continuous_const.mul cu.abs))) ?_
      intro y
      change 2*τ * |v y| ≤ Z y + 3*τ ^ 2 + τ ^ 2 * |U y|
      have he : energy (U y) (H y) - τ ^ 2 ≤ Z y := (le_max_left _ _).trans (hz y)
      linarith only [hv y, he, mul_le_mul_of_nonneg_left (le_abs_self (U y)) (sq_nonneg τ)]
    erw [integral_const_mul, integral_add (intC (cz.add continuous_const))
      (intC (continuous_const.mul cu.abs)), integral_add (intC cz) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hi
    simp only [Pi.mul_apply, integral_const_mul] at hi
    apply le_of_mul_le_mul_left _ ht
    linarith only [hi, hm]
  have h₁ := aux cu (fun y ↦ (scalar_young (h := H y) (τ := τ) (hu y)).1)
  have h₂ := aux ch (fun y ↦ (scalar_young (h := H y) (τ := τ) (hu y)).2)
  have hn : 0 ≤ ∫ y, |U y| ∂μ := integral_nonneg fun y ↦ abs_nonneg _
  have h₃ := mul_le_mul_of_nonneg_right hc hn
  constructor <;> linarith only [ht, h₁, h₂, h₃]

/-- Restore the actual trial normalizer before the two estimates. -/
theorem at_trial (cu : Continuous U) (ch : Continuous H) (cz : Continuous Z)
    (cf : Continuous f) (hu : ∀ y, -1 ≤ U y) (ht : 0 < τ) (hc : τ ≤ 1 / 32)
    (hz : ∀ y, excess τ (U y) (H y) ≤ Z y) (hm : (∫ y, Z y ∂μ) ≤ τ ^ 2)
    (hb : 0 ≤ β) (hf : ∀ y, |f y| ≤ 12 * β) :
    let V := fun y ↦ 1 + U y
    1 - 3*τ ≤ (∫ y, V y ∂μ) ∧ (∫ y, V y ∂μ) ≤ 1 + 3*τ ∧
    |likelihood μ f V| ≤ 96 * β * τ ∧
    |current μ f (fun y ↦ U y + H y) - likelihood μ f V| ≤ 96 * β * τ := by
  intro V
  obtain ⟨h₁,h₂⟩ := first_moments μ cu ch cz hu ht hc hz hm
  have hv : (∫ y, V y ∂μ) = 1 + ∫ y, U y ∂μ := by
    unfold V
    erw [integral_add (integrable_const 1) (intC cu), integral_const, probReal_univ, one_smul]
  obtain ⟨hlo,hhi⟩ := abs_le.mp (abs_integral_le_integral_abs.trans h₁)
  refine ⟨by linarith only [hv, hlo], by linarith only [hv, hhi], ?_⟩
  have zero : (∫ _ : Y, |(0:ℝ)| ∂μ) ≤ 0 := by simp
  have ha := signed μ (v := fun _ ↦ 0) (V := V) cf cu continuous_const ch
    (fun y ↦ by simp [V]) hb hf h₁ zero h₂ (by linarith only [hc])
  have he : 3*τ + correction (3*τ) 0 ≤ 4*τ := by
    unfold correction
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith only [hc])]
    nlinarith only [ht, mul_le_mul_of_nonneg_left hc ht.le]
  have hk := mul_le_mul_of_nonneg_left he (show 0 ≤ 24*β by positivity)
  exact ⟨ha.2.1.trans (by linarith only [hk]), ha.2.2.trans (by linarith only [hk])⟩

end Trial

section Stopping
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- One event, chosen before the trial laws, sites, force directions and
signs. The final integral comparison is the cap comparison between a
trial conditional and its incoming ordinary prediction. -/
theorem simultaneous {Z : Ω → ℝ} (hZ : Integrable Z μ) (hz : ∀ x, 0 ≤ Z x)
    {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (hm : ∀ i, F i ≤ m) (k : ℕ)
    {K τ β : ℝ} (hK : 0 < K) (ht : 0 < τ) (hc : τ ≤ 1 / 32) (hb : 0 ≤ β)
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    ∃ E : Set Ω, μ.real E ≤ K * (∫ x, Z x ∂μ) / τ ^ 2 ∧
    ∀ x ∉ E, ∀ i < k, ∀ (ν : Measure Y) [IsProbabilityMeasure ν] (U H W f : Y → ℝ),
      Continuous U → Continuous H → Continuous W → Continuous f →
      (∀ y, -1 ≤ U y) → (∀ y, |f y| ≤ 12 * β) →
      (∀ y, excess τ (U y) (H y) ≤ W y) →
      (∫ y, W y ∂ν) ≤ K * (μ[Z | F i]) x →
      let V := fun y ↦ 1 + U y
      1 - 3*τ ≤ (∫ y, V y ∂ν) ∧ (∫ y, V y ∂ν) ≤ 1 + 3*τ ∧
      |likelihood ν f V| ≤ 96 * β * τ ∧
      |current ν f (fun y ↦ U y + H y) - likelihood ν f V| ≤ 96 * β * τ := by
  let b := τ ^ 2 / K
  have hpos : 0 < b := by unfold b; positivity
  refine ⟨{x | ∃ i < k, b ≤ (μ[Z | F i]) x},
    (ordinary_max μ hZ hz hF hm hpos k).trans_eq ?_, ?_⟩
  · unfold b
    field_simp
  intro x hx i hi ν inst U H W f cu ch cw cf hu hf hw hiw
  have hsmall : (μ[Z | F i]) x < b := lt_of_not_ge (fun h ↦ hx ⟨i, hi, h⟩)
  have hn : (∫ y, W y ∂ν) ≤ τ ^ 2 := hiw.trans (by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp hsmall.le)
  exact at_trial ν cu ch cw cf hu ht hc hw hn hb hf

end Stopping

/-- Each direction is in the same frame. Both responses retain the
same f, so the second square contains the original mixed term. -/
theorem three_directions {β τ : ℝ} {A B : Fin 3 → ℝ}
    (ha : ∀ i, |A i| ≤ 96 * β * τ) (hb : ∀ i, |B i - A i| ≤ 96 * β * τ) :
    (∑ i, A i ^ 2) ≤ 3 * (96 * β * τ)^2 ∧
    (∑ i, (B i - A i)^2) ≤ 3 * (96 * β * τ)^2 := by
  have aux (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 96 * β * τ) :
      (∑ i, v i ^ 2) ≤ 3 * (96 * β * τ)^2 := by
    calc
      _ ≤ ∑ _i : Fin 3, (96 * β * τ)^2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (v i)) (hv i) 2
      _ = _ := by simp
  exact ⟨aux A ha, aux _ hb⟩

/-- Sum the exact deterministic weights, including the few-layer terms,
with the budget of section 7. L and C are squared prices. -/
theorem allowance {ι : Type*} (I : Finset ι) {ω L C : ι → ℝ}
    {β R n a : ℝ} (hb : 0 < β) (hr : 0 < R) (hn : 0 ≤ n)
    (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1)
    (hl : ∀ i ∈ I, L i ≤ 3 * (96 * β * (a / (2 ^ 18 * β * R ^ 2))) ^ 2)
    (hs : ∀ i ∈ I, C i ≤ 3 * (96 * β * (a / (2 ^ 18 * β * R ^ 2))) ^ 2) :
    (∑ i ∈ I, (ω i * L i + ω i ^ 2 * C i)) ≤ (a/8)^2 * n := by
  let J := 3 * (96*a / 2 ^ 18)^2
  have he : 3 * (96 * β * (a / (2 ^ 18 * β * R ^ 2))) ^ 2 = J / R^4 := by
    unfold J
    field_simp
  have hj : 0 ≤ J := by unfold J; positivity
  refine (Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D.weighted I hr hj hj hc hw
    (fun i hi ↦ (hl i hi).trans_eq he) (fun i hi ↦ (hs i hi).trans_eq he)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hn
  unfold J
  linarith only [sq_nonneg a]

end
end Aperanton.OrdinaryTerminalExcessForTheTwoWilsonCurrents4D
