/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteSpeedOfReflectionsInThePeriodicWilsonShells4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Gaussian bound on the change of a periodic Wilson prediction

In a pairing against an arbitrary exterior test, each step is the average
of a hold (weight one half) and the two reflections. Identical successive
reflections cancel. On the reduced words the length is a reflected lazy
walk. The hyperbolic cosine is an upper solution including at length zero.

After t steps, up to a factor 10 the squared change costs
exp(t x² / 2 - d x) times the initial squared bound, for any x ≥ 0 and
any d with r + 5d ≤ R. In particular t may be any fixed multiple of R.
-/
namespace Aperanton.WilsonShellHeat
noncomputable section
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.WilsonTimeSymmetries4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D Aperanton.RegionConditionalExpectation4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (plaqInside_ball_of_reads)
open Real (exp exp_pos exp_le_exp)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "Λ" => Link4D (cube4 M)
local notation "S" => Site4D (cube4 M)
variable {s : G → ℝ} {β : ℝ} {f g w : (Link4D (cube4 M) → G) → ℝ} {z : Site4D (cube4 M)} {r R : ℕ}

open Real (cosh)
open Aperanton.WilsonOneJointCap (total)

def barrier (a x : ℝ) (t j : ℕ) :=
  a * exp (t * (x ^ 2 / 2)) * cosh (j * x)

theorem barrier_step {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (t j : ℕ) :
    (2 * barrier a x t j + barrier a x t (if j = 0 then 1 else j - 1) +
      barrier a x t (j + 1)) / 4 ≤ barrier a x (t + 1) j := by
  have hm : cosh (((if j = 0 then 1 else j - 1 : ℕ) : ℝ) * x) = cosh (j * x - x) := by
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ]
      congr 1
      ring
  have he : (1 + cosh x) / 2 ≤ exp (x ^ 2 / 2) := by
    linarith [Real.cosh_le_exp_half_sq x, Real.one_le_exp_iff.mpr
      (show 0 ≤ x ^ 2 / 2 by positivity)]
  have h := mul_le_mul_of_nonneg_left he (mul_nonneg
    (mul_nonneg ha (exp_pos (t * (x ^ 2 / 2))).le) (Real.cosh_pos (j * x)).le)
  unfold barrier
  rw [hm, Nat.cast_add, Nat.cast_one, add_mul (j : ℝ) 1 x, one_mul, Real.cosh_add,
    Real.cosh_sub, Nat.cast_add, Nat.cast_one, add_mul (t : ℝ) 1, one_mul, Real.exp_add]
  linarith only [h]

theorem walk_step {a b c u v w d l : ℝ}
    (h1 : |a - l| ≤ u) (h2 : |b - l| ≤ v) (h3 : |c - l| ≤ w)
    (h : (2 * u + v + w) / 4 ≤ d) :
    |(2 * a + b + c) / 4 - l| ≤ d := by
  simp only [abs_le] at *
  constructor <;> linarith

theorem lookup {u v : ℝ} (hs : Continuous s) (β : ℝ) (hf : Continuous f)
    (hg : Continuous g) (hu : br s β f f ≤ u) (hv : br s β g g ≤ v) :
    |br s β f g| ≤ (u + v) / 2 := by
  have h0 (j : Ω → ℝ) : 0 ≤ br s β j j :=
    ymExpect4D_nonneg G hs β _ (fun U ↦ mul_self_nonneg (j U))
  have h (a : ℝ) : 0 ≤ br s β f f + 2 * a * br s β f g + a ^ 2 * br s β g g := by
    have ht := h0 (fun U ↦ 1 * f U + a * g U)
    rw [affine_left hs β (w := fun U ↦ 1 * f U + a * g U) hf hg
      ((continuous_const.mul hf).add (continuous_const.mul hg)),
      sym s β f, sym s β g (fun U ↦ 1 * f U + a * g U),
      affine_left hs β hf hg hf, affine_left hs β hf hg hg, sym s β g f] at ht
    linarith only [ht]
  rw [abs_le]
  constructor <;> linarith [h 1, h (-1)]

theorem walk_bound (hs : Continuous s) (β : ℝ) (hf : Continuous f) (hl : inside z r f)
    (hw : Continuous w) (he : outside (ballLinkPred M R z) w)
    {A : ℝ} (ha : 0 ≤ A) (hA : br s β f f + br s β w w ≤ A)
    {d : ℕ} (hd : r + 5 * d ≤ R) {x : ℝ} (hx : 0 ≤ x) (t j : ℕ) (i : Bool) :
    |br s β (wave s β z f j i) (heat s β z t w) - br s β f w| ≤
      barrier (2 * A * exp (-(d * x))) x t j := by
  induction t generalizing j i with
  | zero =>
    change |br s β (wave s β z f j i) w - br s β f w| ≤ _
    unfold barrier
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    by_cases hj : j ≤ d
    · rw [wave_pair hs β hf hl hw he j i (by omega), sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.cosh_pos _).le
    have hh := lookup hs β (wave_cont hs β z hf j i) hw
      (wave_energy hs β z hf j i).le le_rfl
    have hk := lookup hs β hf hw le_rfl le_rfl
    have hv : |br s β (wave s β z f j i) w - br s β f w| ≤ A :=
      (abs_sub _ _).trans (by linarith only [hh, hk, hA])
    refine hv.trans ?_
    have h1 : exp (d * x) ≤ 2 * cosh (j * x) := by
      rw [Real.cosh_eq, show ∀ y : ℝ, 2 * (y / 2) = y from fun y ↦ by ring]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show (d : ℝ) ≤ j by exact_mod_cast le_of_not_ge hj) hx)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(d * x))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith only [mul_le_mul_of_nonneg_left h2 ha]
  | succ t ih =>
    have hc := wave_cont hs β z hf j i
    rw [heat, step_pair hs β z hc (heat_cont hs β z hw t) i]
    refine walk_step (ih j i) ?_ ?_ (barrier_step (by positivity) x t j)
    · cases j with
      | zero => exact ih 1 i
      | succ j =>
        rw [wave, ref_twice hs β z i (wave_cont hs β z hf j (!i))]
        exact ih j (!i)
    · have h : reflectAt s β z (!i) (wave s β z f j i) = wave s β z f (j + 1) (!i) := by
        rw [wave, Bool.not_not]
      rw [h]
      exact ih (j + 1) (!i)

/-- A comparison with no division by the norm of the test. -/
theorem exterior_pair (hs : Continuous s) (β : ℝ) (hf : Continuous f) (hl : inside z r f)
    (hw : Continuous w) (he : outside (ballLinkPred M R z) w)
    {A : ℝ} (ha : 0 ≤ A) (hA : br s β f f + br s β w w ≤ A)
    {d : ℕ} (hd : r + 5 * d ≤ R) {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    |br s β (heat s β z t f) w - br s β f w| ≤
      2 * A * exp (t * (x ^ 2 / 2) - d * x) := by
  rw [heat_adj hs β z hf hw t]
  have h := walk_bound hs β hf hl hw he ha hA hd hx t 0 true
  simpa only [wave, barrier, Nat.cast_zero, zero_mul, Real.cosh_zero, mul_one,
    mul_assoc, ← Real.exp_add, sub_eq_add_neg, add_comm (-(d * x))] using h

theorem sq_bound (hs : Continuous s) (β : ℝ) (hf : Continuous f)
    {A : ℝ} (ha : ∀ U, |f U| ≤ A) : br s β f f ≤ A ^ 2 := by
  refine (ymExpect4D_mono G hs β _ (hf.mul hf) continuous_const (F' := fun _ ↦ A ^ 2) ?_).trans_eq
    (ymExpect4D_const G hs β _ _)
  intro U
  change f U * f U ≤ A ^ 2
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha U) _

/-- The cost for the square of the change of the actual exterior prediction. -/
theorem prediction_square (hs : Continuous s) (β : ℝ) (hf : Continuous f)
    (hl : inside z r f) {A : ℝ} (ha : ∀ U, |f U| ≤ A)
    {d : ℕ} (hd : r + 5 * d ≤ R) {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    let u := ballCondExpect G s β M R z (fun U ↦ heat s β z t f U - f U)
    br s β u u ≤ 10 * A ^ 2 * exp (t * (x ^ 2 / 2) - d * x) := by
  intro u
  have hc := heat_cont hs β z hf t
  have hu : Continuous u := (continuous_ballCondExpect G hs β M R z (hc.sub hf)).2
  have he : outside (ballLinkPred M R z) u :=
    fun _ _ h ↦ ballCondExpect_congr_exterior G s β z _ h
  have hb : ∀ U, |u U| ≤ A + A := by
    apply abs_ballCondExpect_le G hs β M R z (hc.sub hf)
    intro U
    exact (abs_sub _ _).trans (add_le_add (heat_bound hs β z hf ha t U) (ha U))
  have hA : br s β f f + br s β u u ≤ 5 * A ^ 2 := by
    linarith only [sq_bound hs β hf ha, sq_bound hs β hu hb]
  have h := exterior_pair hs β hf hl hu he (by positivity) hA hd hx t
  have eq : br s β u u = br s β (heat s β z t f) u - br s β f u := by
    rw [← sub_left hs β hc hf hu, sym s β (fun U ↦ heat s β z t f U - f U)]
    exact (ymExpect4D_mul_ballCondExpect_eq G hs β (r := R) z hu (hc.sub hf) he).symm
  rw [eq, show 10 * A ^ 2 = 2 * (5 * A ^ 2) by ring]
  exact (le_abs_self _).trans h

theorem square_price (hs : Continuous s) (β : ℝ) (hf : Continuous f)
    (hl : inside z r f) {γ : ℝ} (hg : 0 < γ)
    (ha : ∀ U, |f U| ≤ 2 * exp (γ * R)) (hr : 2 * r + 10 ≤ R)
    {t : ℕ} (ht : 2000 * γ * t ≤ (R : ℝ)) :
    let u := ballCondExpect G s β M R z (fun U ↦ heat s β z t f U - f U)
    br s β u u ≤ 40 * exp (-8 * (γ * R)) := by
  let d := (R + 9) / 10
  have hd : r + 5 * d ≤ R := by unfold d; omega
  have hi : (R : ℝ) ≤ 10 * d := by exact_mod_cast (show R ≤ 10 * d by unfold d; omega)
  have he : t * ((200 * γ) ^ 2 / 2) - d * (200 * γ) ≤ -10 * (γ * R) := by
    linarith only [mul_le_mul_of_nonneg_left ht hg.le, mul_le_mul_of_nonneg_left hi hg.le]
  refine (prediction_square hs β hf hl ha hd (show 0 ≤ 200 * γ by positivity) t).trans ?_
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)).trans_eq ?_
  rw [show -8 * (γ * R) = γ * R + γ * R + -10 * (γ * R) by ring, Real.exp_add, Real.exp_add]
  ring

theorem price_one (hs : Continuous s) (β : ℝ) (hf : Continuous f) {u : ℝ}
    (hh : br s β f f ≤ 40 * exp (-8 * u)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ exp (2 * u) * |f U|) ≤ 41 * exp (-2 * u) := by
  have he : ∀ U, exp (2 * u) * |f U| ≤ exp (-2 * u) + exp (6 * u) * (f U * f U) := by
    intro U
    have ha := sq_nonneg (exp (-u) - exp (3 * u) * |f U|)
    rw [sub_sq, sq, mul_pow, sq_abs, sq (exp (3 * u)), ← Real.exp_add, ← Real.exp_add,
      ← mul_assoc (2 * exp (-u)), mul_assoc 2, ← Real.exp_add,
      show -u + -u = -2 * u by ring, show 3 * u + 3 * u = 6 * u by ring,
      show -u + 3 * u = 2 * u by ring] at ha
    linarith only [ha, mul_nonneg (exp_pos (2 * u)).le (abs_nonneg (f U))]
  refine (ymExpect4D_mono G hs β _ (continuous_const.mul hf.abs)
    (continuous_const.add (continuous_const.mul (hf.mul hf))) he).trans ?_
  change ymExpect4D G s β (cube4 M) (fun U ↦ exp (-2 * u) + exp (6 * u) * (f U * f U)) ≤ _
  rw [ymExpect4D_add G hs β _ (F := fun _ ↦ exp (-2 * u))
    (F' := fun U ↦ exp (6 * u) * (f U * f U)) continuous_const (continuous_const.mul (hf.mul hf)),
    ymExpect4D_const G hs, ymExpect4D_const_mul]
  unfold br at hh
  have h := mul_le_mul_of_nonneg_left hh (exp_pos (6 * u)).le
  rw [← mul_assoc, mul_comm (exp (6 * u)) 40, mul_assoc, ← Real.exp_add,
    show 6 * u + -8 * u = -2 * u by ring] at h
  linarith only [h]

theorem clip {x y z u : ℝ} (hz : 0 ≤ z) (h : x ≤ y + z) :
    exp (min x u) ≤ exp (min y u) + exp u * z := by
  have hh : min x u ≤ min y u + z := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans h) ((min_le_right _ _).trans (by linarith))
  have hk := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (min y u - min x u))
    (exp_pos (min x u)).le
  rw [← Real.exp_add, show min x u + (min y u - min x u) = min y u by ring] at hk
  linarith only [hk, mul_le_mul_of_nonneg_left hh (exp_pos (min x u)).le,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (min_le_right x u)) hz]

variable {J : Type} [Fintype J]

def capped (s : G → ℝ) (β : ℝ) (z : J → S) (R : ℕ) (f : J → Ω → ℝ) (u : ℝ) :=
  ymExpect4D G s β (cube4 M) (fun U ↦ exp (min (total s β z f (fun _ ↦ R) U) (2 * u)))

theorem total_cont (hs : Continuous s) (β : ℝ) (z : J → S) (R : ℕ) {f : J → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (total s β z f (fun _ ↦ R)) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_ballCondExpect G hs β M R (z i) (hf i)).2.abs

theorem cap_add (hs : Continuous s) (β : ℝ) (z : J → S) (R : ℕ) {f g w : J → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) (hw : ∀ i, Continuous (w i))
    {u : ℝ} (hh : ∀ i, br s β (w i) (w i) ≤ 40 * exp (-8 * u))
    (he : ∀ i U, |ballCondExpect G s β M R (z i) (f i) U| ≤
      |ballCondExpect G s β M R (z i) (g i) U| + |w i U|) :
    capped s β z R f u ≤ capped s β z R g u + Fintype.card J * (41 * exp (-2 * u)) := by
  let V := fun i U ↦ exp (2 * u) * |w i U|
  have hV (i) : Continuous (V i) := continuous_const.mul (hw i).abs
  have ht (U : Ω) : exp (min (total s β z f (fun _ ↦ R) U) (2 * u)) ≤
      exp (min (total s β z g (fun _ ↦ R) U) (2 * u)) + ∑ i, V i U := by
    unfold V total
    rw [← Finset.mul_sum]
    apply clip (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ he i U
  have hC := ((total_cont hs β z R hg).min (continuous_const (y := 2 * u))).rexp
  have hS : Continuous (fun U ↦ ∑ i, V i U) := continuous_finsetSum _ fun i _ ↦ hV i
  refine (ymExpect4D_mono G hs β _ ((total_cont hs β z R hf).min continuous_const).rexp
    (hC.add hS) ht).trans ?_
  change ymExpect4D G s β (cube4 M) (fun U ↦ exp (min (total s β z g (fun _ ↦ R) U)
      (2 * u)) + ∑ i, V i U) ≤ _
  rw [ymExpect4D_add G hs β _ hC hS, Aperanton.Peristrophe.ymExpect4D_sum hs β
    Finset.univ V (fun i _ ↦ hV i)]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ 41 * exp (-2 * u))
    (fun i _ ↦ price_one hs β (hw i) (hh i))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Uniform in the placements. The comparison preserves the true joint cap. -/
theorem physical_change (hs : Continuous s) (β : ℝ) (z : J → S) {f : J → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) (hl : ∀ i, inside (z i) r (f i))
    {γ : ℝ} (hg : 0 < γ) (ha : ∀ i U, |f i U| ≤ 2 * exp (γ * R)) (hr : 2 * r + 10 ≤ R)
    {t : J → ℕ} (ht : ∀ i, 2000 * γ * t i ≤ (R : ℝ)) :
    let g := fun i ↦ heat s β (z i) (t i) (f i)
    let q := Fintype.card J * (41 * exp (-2 * (γ * R)))
    |capped s β z R f (γ * R) - capped s β z R g (γ * R)| ≤ q ∧
      capped s β z R (fun i U ↦ g i U - f i U) (γ * R) ≤ 1 + q := by
  intro g q
  let w := fun i ↦ ballCondExpect G s β M R (z i) (fun U ↦ g i U - f i U)
  have hc (i) : Continuous (g i) := heat_cont hs β (z i) (hf i) _
  have hw (i) : Continuous (w i) :=
    (continuous_ballCondExpect G hs β M R (z i) ((hc i).sub (hf i))).2
  have hh (i) : br s β (w i) (w i) ≤ 40 * exp (-8 * (γ * R)) :=
    square_price hs β (hf i) (hl i) hg (ha i) hr (ht i)
  have he (i U) : w i U = ballCondExpect G s β M R (z i) (g i) U -
      ballCondExpect G s β M R (z i) (f i) U :=
    ballCondExpect_sub G hs β (z i) (hc i) (hf i) U
  constructor
  · have h1 := cap_add hs β z R hf hc hw hh (fun i U ↦ by
      rw [he, abs_sub_comm]
      linarith [abs_sub_abs_le_abs_sub (ballCondExpect G s β M R (z i) (f i) U)
        (ballCondExpect G s β M R (z i) (g i) U)])
    have h2 := cap_add hs β z R hc hf hw hh (fun i U ↦ by
      rw [he]
      linarith [abs_sub_abs_le_abs_sub (ballCondExpect G s β M R (z i) (g i) U)
        (ballCondExpect G s β M R (z i) (f i) U)])
    rw [abs_le]
    unfold q
    constructor <;> linarith
  · have h1 := cap_add hs β z R (fun i ↦ (hc i).sub (hf i))
      (g := fun _ _ ↦ 0) (fun _ ↦ continuous_const) hw hh (fun i U ↦
        le_add_of_nonneg_left (abs_nonneg _))
    refine h1.trans (add_le_add ?_ le_rfl)
    unfold capped
    refine (ymExpect4D_mono G hs β _ (((total_cont hs β z R
      (f := fun _ _ ↦ 0) (fun _ ↦ continuous_const)).min continuous_const).rexp)
      (continuous_const (y := (1 : ℝ))) ?_).trans_eq (ymExpect4D_const G hs β _ _)
    intro U
    refine Real.exp_le_one_iff.mpr ((min_le_left _ _).trans ?_)
    unfold total
    exact Finset.sum_nonpos fun i _ ↦ abs_ballCondExpect_le G hs β M R (z i)
      continuous_const (fun _ ↦ by simp) U

end
end Aperanton.WilsonShellHeat
