/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
import Aperanton.LatticeSchwingerO4
import Aperanton.MonopoleFreeOpenCylinder4D

/-!
# Separation of conjugacy classes under the original Wilson law

Represent an SU(2) conjugacy class by (trace, length of the three
Pauli coordinates). Fix any target class off the first link of a
face. Choose a Pauli axis with a large coordinate and one of the
two directions along it. In that direction both the first and
second rotations have bounded cost in Wilson weight. The initial
class and those two classes cannot all lie close to the target.

The finite Schwinger-Dyson identity averages this estimate under the
actual measure with arbitrary nonnegative weights off the link.
Iterate it for a family of comparisons with a private link for
each tested plaquette. Truncate each angular cost at one so that
a few exceptional sites cannot be responsible for the lower bound.
Neither independence nor a hypothesis on the size of the curvature
is needed.
-/

namespace Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D

open MeasureTheory
open Aperanton.MonopoleFreeOpenCylinder4D
open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes (linkMul plaquetteHolonomy4D_linkMul shiftSite4D_ne_self)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (su2PauliRot su2PauliRot_inv)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (coordinate pauli_square)
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D (char_pauli)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def width (u : G) := Real.sqrt (4 - χ u ^ 2)

theorem width_nn (u : G) : 0 ≤ width u := Real.sqrt_nonneg _

theorem width_sq (u : G) : width u ^ 2 = 4 - χ u ^ 2 := by
  unfold width
  rw [Real.sq_sqrt]
  rw [← pauli_square]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem width_le (u : G) : width u ≤ 2 := by
  nlinarith only [width_sq u,sq_nonneg (χ u)]

theorem pick_axis (u : G) : ∃ i, width u ≤ 2 * |coordinate i u| := by
  by_contra! h
  have hs (i : Fin 3) : 4 * coordinate i u ^ 2 < width u ^ 2 := by
    have hi := pow_lt_pow_left₀ (h i) (by positivity) (by decide : 2 ≠ (0 : ℕ))
    rw [mul_pow,sq_abs] at hi
    linarith
  have he := pauli_square u
  rw [Fin.sum_univ_three] at he
  linarith only [he,width_sq u,hs 0,hs 1,hs 2,sq_nonneg (width u)]

def apart (u v : G) := |χ u - χ v| + |width u - width v|

theorem apart_nn (u v : G) : 0 ≤ apart u v := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem apart_cont : Continuous (fun p : G × G ↦ apart p.1 p.2) := by
  have hc := continuous_charPlaq G su2FundRep
  unfold apart width
  fun_prop

theorem triangle (u v z : G) : apart u v ≤ apart u z + apart v z := by
  unfold apart
  have ha := abs_sub_le (χ u) (χ z) (χ v)
  have hb := abs_sub_le (width u) (width z) (width v)
  rw [abs_sub_comm (χ z)] at ha
  rw [abs_sub_comm (width z)] at hb
  linarith

theorem projection (u v : G) :
    4 * |χ u - χ v| ≤ apart u v ^ 2 + 2 * width u * apart u v := by
  let x := χ u - χ v
  let y := width u - width v
  have he : 4 * x = χ u / 2 * (x ^ 2 + y ^ 2) + width u * (width u * x - χ u * y) := by
    unfold x y
    linear_combination (χ v - χ u / 2) * width_sq u - χ u / 2 * width_sq v
  have hx := su2_abs_charPlaq_le_two u
  have hw := width_le u
  have hw' := width_nn u
  have h₁ : |χ u / 2| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have h₂ : |width u * x - χ u * y| ≤ 2 * apart u v := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hw']
    change _ ≤ 2 * (|x| + |y|)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  change 4 * |x| ≤ _
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4),← abs_mul,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hw',abs_of_nonneg (show 0 ≤ x ^ 2 + y ^ 2 by positivity)]
  have h₃ : x ^ 2 + y ^ 2 ≤ apart u v ^ 2 := by
    change x ^ 2 + y ^ 2 ≤ (|x| + |y|) ^ 2
    nlinarith only [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  linarith only [h₃,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x ^ 2 + y ^ 2 by positivity),
    mul_le_mul_of_nonneg_left h₂ hw']

theorem projections {u v z : G} {s : ℝ}
    (hu : apart u z < s / 64) (hv : apart v z < s / 64) :
    |χ u - χ v| ≤ s ^ 2 / 4096 + s * width u / 64 := by
  have h : apart u v ≤ s / 32 := by linarith only [triangle u v z,hu,hv]
  linarith only [projection u v,pow_le_pow_left₀ (apart_nn u v) h 2,
    mul_le_mul_of_nonneg_left h (width_nn u)]

theorem move_twice {c s x w k : ℝ} (hc : |c| ≤ 1) (hs : 0 < |s|)
    (hu : |s| ≤ 1) (ht : c ^ 2 + s ^ 2 = 1) (hw : 0 ≤ w)
    (hr : w ^ 2 = 4 - x ^ 2) (hk : w ≤ 2 * |k|)
    (h₁ : |x - (c * x - s * k)| ≤ |s| ^ 2 / 4096 + |s| * w / 64)
    (h₂ : |x - ((2 * c ^ 2 - 1) * x - 2 * s * c * k)| ≤
      |s| ^ 2 / 4096 + |s| * w / 64) : False := by
  let b := |s| ^ 2 / 4096 + |s| * w / 64
  have hb : 2 * (1 - c) * |x| ≤ 3 * b := by
    have he : 2 * (1-c) * x = (x - ((2 * c ^ 2 - 1) * x - 2 * s * c * k)) -
        2 * c * (x - (c * x - s * k)) := by ring
    have h₀ : 0 ≤ 2 * (1-c) := by linarith only [(abs_le.mp hc).2]
    rw [← abs_of_nonneg h₀,← abs_mul,he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (2*c),abs_mul 2,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he' := mul_le_mul h₁ hc (abs_nonneg _) ((abs_nonneg _).trans h₁)
    unfold b
    linarith only [he',h₂]
  have hp : |s| * |k| ≤ 5 / 2 * b := by
    have h₀ : 0 ≤ 1-c := sub_nonneg.mpr (abs_le.mp hc).2
    rw [← abs_mul,show s * k = (x - (c * x - s * k)) - (1-c) * x by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg h₀]
    change |x - (c * x - s * k)| ≤ b at h₁
    linarith only [hb,h₁]
  have hw' : w ≤ |s| / 4 := by
    apply le_of_mul_le_mul_left _ hs
    unfold b at hp
    linarith only [hp,mul_le_mul_of_nonneg_left hk hs.le,sq_nonneg |s|]
  have hx : |x| ≤ 1 := by
    have hq : |s| ^ 2 ≤ 2 * (1-c) := by nlinarith only [sq_abs s,ht,sq_nonneg (1-c)]
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    unfold b at hb
    linarith only [hb,mul_le_mul_of_nonneg_right hq (abs_nonneg x),
      mul_le_mul_of_nonneg_left hw' hs.le,sq_nonneg |s|]
  have hw'' : w ≤ 1 := by linarith only [hw',hu]
  nlinarith only [hr,pow_le_pow_left₀ hw hw'' 2,pow_le_pow_left₀ (abs_nonneg x) hx 2,sq_abs x]

theorem three_classes (u z : G) (i : Fin 3) (hi : width u ≤ 2 * |coordinate i u|)
    {a : ℝ} (ha : 0 < |Real.sin a|) :
    |Real.sin a| / 64 ≤ apart u z ∨
    |Real.sin a| / 64 ≤ apart (su2PauliRot i a * u) z ∨
    |Real.sin a| / 64 ≤ apart (su2PauliRot i (2 * a) * u) z := by
  by_contra! h
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hl := projections h₀ h₁
  have hu := projections h₀ h₂
  rw [char_pauli] at hl
  rw [char_pauli,Real.cos_two_mul,Real.sin_two_mul] at hu
  exact move_twice (Real.abs_cos_le_one _) ha (Real.abs_sin_le_one _)
    (Real.cos_sq_add_sin_sq _) (width_nn u) (width_sq u) hi hl hu

def stepSize (t : ℝ) := 1 / (48 * (t+1))

def angle (t : ℝ) := Real.arccos (1 - stepSize t)

theorem step_range {t : ℝ} (ht : 0 ≤ t) : 0 < stepSize t ∧ stepSize t ≤ 1 := by
  unfold stepSize
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem step_eq {t : ℝ} (ht : 0 ≤ t) : 48 * (t+1) * stepSize t = 1 := by
  exact mul_div_cancel₀ 1 (by positivity : (48 : ℝ) * (t+1) ≠ 0)

theorem angle_cos {t : ℝ} (ht : 0 ≤ t) : Real.cos (angle t) = 1 - stepSize t := by
  obtain ⟨h₁,h₂⟩ := step_range ht
  exact Real.cos_arccos (by linarith) (by linarith)

theorem angle_facts {a t : ℝ} (ht : 0 ≤ t) (ha : Real.cos a = 1 - stepSize t) :
    0 ≤ Real.cos a ∧ stepSize t ≤ |Real.sin a| ^ 2 ∧ 0 < |Real.sin a| := by
  obtain ⟨h₁,h₂⟩ := step_range ht
  have h : stepSize t ≤ |Real.sin a| ^ 2 := by
    have he := Real.cos_sq_add_sin_sq a
    rw [ha] at he
    nlinarith only [he,sq_abs (Real.sin a),mul_le_mul_of_nonneg_left h₂ h₁.le]
  exact ⟨by linarith,h,lt_of_le_of_ne (abs_nonneg _) fun he ↦ by
    rw [← he] at h
    linarith⟩

def strength (t : ℝ) (u v : G) := min (196608 * (t+1) * apart u v ^ 2) 1

theorem strength_cont (t : ℝ) : Continuous (fun p : G × G ↦ strength t p.1 p.2) :=
  (continuous_const.mul (apart_cont.pow 2)).min continuous_const

theorem strength_nn {t : ℝ} (ht : 0 ≤ t) (u v : G) : 0 ≤ strength t u v :=
  le_min (mul_nonneg (by positivity) (sq_nonneg _)) zero_le_one

theorem strength_le (t : ℝ) (u v : G) : strength t u v ≤ 1 := min_le_right _ _

theorem strength_cost (t : ℝ) (u v : G) :
    strength t u v ≤ 196608 * (t+1) * apart u v ^ 2 := min_le_left _ _

def test (t : ℝ) (u v : G) := Real.exp (-strength t u v)

theorem test_cont (t : ℝ) : Continuous (fun p : G × G ↦ test t p.1 p.2) :=
  Real.continuous_exp.comp (strength_cont t).neg

theorem test_le {t : ℝ} (ht : 0 ≤ t) (u v : G) : test t u v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (strength_nn ht u v))

theorem test_far {a t : ℝ} (ht : 0 ≤ t) (ha : Real.cos a = 1 - stepSize t)
    {u v : G} (h : |Real.sin a| / 64 ≤ apart u v) :
    1 / 2 ≤ 1 - test t u v := by
  have hs : stepSize t ≤ 4096 * apart u v ^ 2 := by
    linarith only [(angle_facts ht ha).2.1,pow_le_pow_left₀ (by positivity) h 2]
  have hp : 1 ≤ 196608 * (t+1) * apart u v ^ 2 := by
    linarith only [step_eq ht,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 48 * (t+1))]
  have he := Real.add_one_le_exp (1 : ℝ)
  have hb : test t u v ≤ 1 / 2 := by
    rw [test,strength,min_eq_right hp,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [he])
  linarith

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "Ω" => (Link4D N → G)
local notation "μ" => ymExpect4D G χ

theorem one_face (hN : ∀ j, 2 ≤ N j) (e : Link4D N) (U : Ω) (i : Fin 3)
    (p : Plaquette4D N) (hp : p ∈ linkStaplePlaquettes N e) :
    ∃ y : ℝ, ∀ a : ℝ,
      χ (plaquetteHolonomy4D (linkMul e (su2PauliRot i a) U) p) =
      Real.cos a * χ (plaquetteHolonomy4D U p) + Real.sin a * y := by
  rcases plaquetteHolonomy4D_linkMul_shape hN e U hp with ⟨x,z,h,h'⟩|⟨x,z,h,h'⟩
  · refine ⟨-coordinate i (z * x), fun a ↦ ?_⟩
    rw [h',← h,su2_charPlaq_cyclic,char_pauli,su2_charPlaq_comm x z]
    ring
  · refine ⟨coordinate i (z * x),fun a ↦ ?_⟩
    rw [h',← h,su2_charPlaq_cyclic,su2PauliRot_inv,char_pauli,
      Real.cos_neg,Real.sin_neg,su2_charPlaq_comm x z]
    ring

theorem rotation_cost (hN : ∀ j, 2 ≤ N j) (e : Link4D N) (U : Ω) (i : Fin 3) (t : ℝ) :
    ∃ y : ℝ, ∀ a : ℝ, linkMulDeltaAction χ t e (su2PauliRot i a) U =
      t * ((Real.cos a - 1) * stapleSum e U + Real.sin a * y) := by
  choose! y hy using one_face hN e U i
  refine ⟨∑ p ∈ linkStaplePlaquettes N e, y p,fun a ↦ ?_⟩
  unfold linkMulDeltaAction stapleSum
  rw [mul_sum _ _ (Real.cos a - 1),mul_sum _ _ (Real.sin a),← sum_add_distrib]
  exact congrArg (t * ·) (sum_congr rfl fun p hp ↦ by rw [hy p hp]; ring)

theorem choose_sign (hN : ∀ j, 2 ≤ N j) (e : Link4D N) (U : Ω) (i : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ a : ℝ, (a = angle t ∨ a = -angle t) ∧ Real.cos a = 1 - stepSize t ∧
      -1 ≤ linkMulDeltaAction χ t e (su2PauliRot i a) U ∧
      -1 ≤ linkMulDeltaAction χ t e (su2PauliRot i (2*a)) U := by
  obtain ⟨y,hy⟩ := rotation_cost hN e U i t
  obtain ⟨a,h,h'⟩ : ∃ a, (a = angle t ∨ a = -angle t) ∧ 0 ≤ Real.sin a * y := by
    rcases le_total 0 (Real.sin (angle t) * y) with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,by rw [Real.sin_neg,neg_mul]; exact neg_nonneg.mpr h⟩
  have ha : Real.cos a = 1 - stepSize t := by
    rcases h with rfl|rfl
    · exact angle_cos ht
    · rw [Real.cos_neg,angle_cos ht]
  have hlo := (angle_facts ht ha).1
  have hcos : 1 - Real.cos (2*a) ≤ 4 * stepSize t := by
    rw [Real.cos_two_mul,ha]
    nlinarith only [sq_nonneg (stepSize t)]
  have hsin : 0 ≤ Real.sin (2*a) * y := by
    rw [Real.sin_two_mul]
    linarith only [mul_nonneg h' hlo]
  have main (b : ℝ) (hb : 1 - Real.cos b ≤ 4 * stepSize t) (hb' : 0 ≤ Real.sin b * y) :
      -1 ≤ linkMulDeltaAction χ t e (su2PauliRot i b) U := by
    rw [hy]
    have hs := (abs_le.mp (abs_stapleSum_le hN e U)).2
    have hmn : (1 - Real.cos b) * stapleSum e U ≤ 4 * stepSize t * 12 :=
      (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (Real.cos_le_one b))).trans
        (mul_le_mul_of_nonneg_right hb (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hmn ht,mul_nonneg ht hb',step_eq ht,(step_range ht).1]
  exact ⟨a,h,ha,main a (by linarith only [ha,(step_range ht).1]) h',main _ hcos hsin⟩

def pivot (p : Plaquette4D N) : Link4D N := (p.1,p.2.1.1)

omit [∀ i, NeZero (N i)] in
theorem pivot_move (hN : ∀ j, 2 ≤ N j) (p : Plaquette4D N) (g : G) (U : Ω) :
    plaquetteHolonomy4D (linkMul (pivot p) g U) p = g * plaquetteHolonomy4D U p :=
  plaquetteHolonomy4D_linkMul U g p.1 p.2.1.1 p.2.1.2 p.2.2
    (shiftSite4D_ne_self _ _ (hN _))

def Free {α : Type*} (e : Link4D N) (f : Ω → α) :=
  ∀ (g : G) (U : Ω), f (linkMul e g U) = f U

abbrev Choice := Option (Fin 3 × Bool × Bool)

def turn (t : ℝ) : Choice → G
  | none => 1
  | some (i,sign,dbl) =>
    let a := if sign then angle t else -angle t
    su2PauliRot i (if dbl then 2 * a else a)

omit [∀ i, NeZero (N i)] in
theorem zero_move (e : Link4D N) (U : Ω) : linkMul e 1 U = U := by
  ext a : 1
  simp [linkMul]

theorem zero_change (t : ℝ) (e : Link4D N) (U : Ω) : linkMulDeltaAction χ t e 1 U = 0 := by
  simp [linkMulDeltaAction,zero_move]

def mark (p : Plaquette4D N) (z : Ω → G) (t : ℝ) (U : Ω) :=
  test t (plaquetteHolonomy4D U p) (z U)

omit [∀ i, NeZero (N i)] in
theorem mark_cont (p : Plaquette4D N) {z : Ω → G} (hz : Continuous z) (t : ℝ) :
    Continuous (mark p z t) := by
  unfold mark
  exact (test_cont t).comp (f := fun U : Ω ↦ (plaquetteHolonomy4D U p,z U))
     ((continuous_plaquetteHolonomy4D G p).prodMk hz)

theorem exposed (hN : ∀ j, 2 ≤ N j) (p : Plaquette4D N) {z : Ω → G}
    (hz : Free (pivot p) z) {t : ℝ} (ht : 0 ≤ t) (U : Ω) :
    ∃ c : Choice, 1 / 2 ≤ 1 - mark p z t (linkMul (pivot p) (turn t c) U) ∧
      -1 ≤ linkMulDeltaAction χ t (pivot p) (turn t c) U := by
  have hz' := fun g ↦ hz g U
  let u := plaquetteHolonomy4D U p
  obtain ⟨i,hi⟩ := pick_axis u
  obtain ⟨a,h,ha,h₁,h₂⟩ := choose_sign hN (pivot p) U i ht
  obtain ⟨s,hs⟩ : ∃ s : Bool, (if s then angle t else -angle t) = a := by
    rcases h with h|h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  rcases three_classes u (z U) i hi (angle_facts ht ha).2.2 with h₀|h₀|h₀
  · refine ⟨none,?_,?_⟩
    · rw [turn,zero_move]
      exact test_far ht ha h₀
    · rw [turn,zero_change]
      norm_num
  · refine ⟨some (i,s,false),?_,?_⟩
    · simp only [turn,Bool.false_eq_true,ite_false,hs,mark,hz',pivot_move hN]
      exact test_far ht ha h₀
    · simpa only [turn,Bool.false_eq_true,ite_false,hs] using h₁
  · refine ⟨some (i,s,true),?_,?_⟩
    · simp only [turn,ite_true,hs,mark,hz',pivot_move hN]
      exact test_far ht ha h₀
    · simpa only [turn,ite_true,hs] using h₂

def translated (t : ℝ) (e : Link4D N) (H : Ω → ℝ) (c : Choice) (U : Ω) :=
  H (linkMul e (turn t c) U) * Real.exp (linkMulDeltaAction χ t e (turn t c) U)

theorem translated_cont (t : ℝ) (e : Link4D N) {H : Ω → ℝ} (hH : Continuous H)
    (c : Choice) : Continuous (translated t e H c) :=
  (hH.comp (continuous_linkMul_config e _)).mul (Real.continuous_exp.comp
    (continuous_linkMulDeltaAction_config (continuous_charPlaq G su2FundRep) t e _))

theorem translated_sum (t : ℝ) (e : Link4D N) {H : Ω → ℝ} (hH : Continuous H) :
    μ t N (fun U ↦ ∑ c, translated t e H c U) = 13 * μ t N H := by
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ
    (translated t e H) (fun c _ ↦ translated_cont t e hH c)]
  have he (c : Choice) : μ t N (translated t e H c) = μ t N H :=
    (ymExpect4D_linkMul_schwingerDyson G (continuous_charPlaq G su2FundRep) t e
      (turn t c) hH).1
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card Choice = 13 by decide]
  norm_num

theorem pointwise (hN : ∀ j, 2 ≤ N j) (p : Plaquette4D N) {z : Ω → G}
    (hz : Free (pivot p) z) {t : ℝ} (ht : 0 ≤ t) {F : Ω → ℝ}
    (hF : Free (pivot p) F) (hpos : ∀ U, 0 ≤ F U) (U : Ω) :
    1 / 6 * F U ≤ ∑ c, translated t (pivot p) (fun V ↦ F V - F V * mark p z t V) c U := by
  obtain ⟨c,hc,hc'⟩ := exposed hN p hz ht U
  have hb : 1 / 3 ≤ Real.exp (linkMulDeltaAction χ t (pivot p) (turn t c) U) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hc')
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  refine le_trans ?_ (single_le_sum (f := fun d ↦ translated t (pivot p)
    (fun V ↦ F V - F V * mark p z t V) d U) ?_ (mem_univ c))
  · simp only [translated]
    rw [hF,← mul_one_sub]
    have ha := mul_le_mul_of_nonneg_left hc (hpos U)
    have hn : 0 ≤ F U * (1 / 2) := mul_nonneg (hpos U) (by norm_num)
    linarith only [mul_le_mul ha hb (by norm_num) (hn.trans ha)]
  · intro d _
    simp only [translated]
    rw [← mul_one_sub]
    exact mul_nonneg (mul_nonneg (hpos _) (sub_nonneg.mpr (test_le ht _ _)))
      (Real.exp_pos _).le
theorem one_test (hN : ∀ j, 2 ≤ N j) (p : Plaquette4D N) {z : Ω → G}
    (hz : Free (pivot p) z) (hzc : Continuous z) {t : ℝ} (ht : 0 ≤ t)
    {F : Ω → ℝ} (hF : Free (pivot p) F) (hpos : ∀ U, 0 ≤ F U) (hFc : Continuous F) :
    μ t N (fun U ↦ F U * mark p z t U) ≤ 77 / 78 * μ t N F := by
  let H : Ω → ℝ := fun U ↦ F U - F U * mark p z t U
  have hM : Continuous (fun U ↦ F U * mark p z t U) := hFc.mul (mark_cont p hzc t)
  have hH : Continuous H := hFc.sub hM
  have hsum : Continuous (fun U ↦ ∑ c, translated t (pivot p) H c U) :=
    continuous_finsetSum _ fun c _ ↦ translated_cont t (pivot p) hH c
  have h := ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (F := fun U ↦ 1 / 6 * F U)
    (continuous_const.mul hFc) hsum (pointwise hN p hz ht hF hpos)
  rw [ymExpect4D_const_mul,translated_sum t (pivot p) hH] at h
  unfold H at h
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N hFc hM] at h
  linarith only [h]

theorem free_hol (e : Link4D N) {p : Plaquette4D N}
    (hp : p ∉ linkStaplePlaquettes N e) :
    Free e (fun U ↦ plaquetteHolonomy4D U p) :=
  fun g U ↦ plaquetteHolonomy4D_linkMul_of_not_mem_staple e g U hp

variable {ι : Type*}

def separation (s : Finset ι) (p q : ι → Plaquette4D N) (t : ℝ) (U : Ω) :=
  ∑ i ∈ s, strength t (plaquetteHolonomy4D U (p i)) (plaquetteHolonomy4D U (q i))

omit [∀ i, NeZero (N i)] in
theorem separation_cont (s : Finset ι) (p q : ι → Plaquette4D N) (t : ℝ) :
    Continuous (separation s p q t) := by
  unfold separation
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (strength_cont t).comp
    (f := fun U : Ω ↦ (plaquetteHolonomy4D U (p i),plaquetteHolonomy4D U (q i)))
    ((continuous_plaquetteHolonomy4D G (p i)).prodMk (continuous_plaquetteHolonomy4D G (q i)))

def Exclusive (s : Finset ι) (p q : ι → Plaquette4D N) :=
  ∀ i ∈ s, ∀ j ∈ s, q j ∉ linkStaplePlaquettes N (pivot (p i)) ∧
    (i ≠ j → p j ∉ linkStaplePlaquettes N (pivot (p i)))
theorem family (hN : ∀ j, 2 ≤ N j) {s : Finset ι} {p q : ι → Plaquette4D N}
    (hs : Exclusive s p q) {t : ℝ} (ht : 0 ≤ t) :
    μ t N (fun U ↦ ∏ i ∈ s, mark (p i) (fun V ↦ plaquetteHolonomy4D V (q i)) t U) ≤
      (77 / 78 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty,card_empty,pow_zero] using
      (ymExpect4D_one G (continuous_charPlaq G su2FundRep) t N).le
  | @insert i s hi ih =>
    have hsub : s ⊆ insert i s := subset_insert _ _
    have h' := hs i (mem_insert_self _ _)
    have hs' : Exclusive s p q := fun j hj k hk ↦ hs j (hsub hj) k (hsub hk)
    let F : Ω → ℝ := fun U ↦
      ∏ j ∈ s, mark (p j) (fun V ↦ plaquetteHolonomy4D V (q j)) t U
    have hF : Free (pivot (p i)) F := by
      intro g U
      refine prod_congr rfl fun j hj ↦ ?_
      have hn : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
      obtain ⟨hq,hp⟩ := h' j (hsub hj)
      simp only [mark]
      rw [plaquetteHolonomy4D_linkMul_of_not_mem_staple _ _ _ (hp hn),
        plaquetteHolonomy4D_linkMul_of_not_mem_staple _ _ _ hq]
    have hp : ∀ U, 0 ≤ F U := fun _ ↦ prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hc : Continuous F := continuous_finsetProd _ fun j _ ↦
      mark_cont (p j) (continuous_plaquetteHolonomy4D G (q j)) t
    have hz := free_hol (pivot (p i)) (h' i (mem_insert_self _ _)).1
    have h := one_test hN (p i) hz (continuous_plaquetteHolonomy4D G (q i)) ht hF hp hc
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    simp_rw [mul_comm (mark (p i) _ t _)]
    exact h.trans (mul_le_mul_of_nonneg_left (ih hs') (by norm_num))

theorem weighted_separation (hN : ∀ j, 2 ≤ N j) {s : Finset ι} {p q : ι → Plaquette4D N}
    (hs : Exclusive s p q) {t : ℝ} (ht : 0 ≤ t) :
    μ t N (fun U ↦ Real.exp (-separation s p q t U)) ≤
      Real.exp (-(s.card : ℝ) / 78) := by
  have hu : 77 / 78 ≤ Real.exp (-(1 : ℝ) / 78) := by
    linarith only [Real.add_one_le_exp (-(1 : ℝ) / 78)]
  unfold separation
  simp_rw [← sum_neg_distrib,Real.exp_sum]
  refine le_trans (family hN hs ht) ?_
  have h := pow_le_pow_left₀ (by norm_num) hu s.card
  rw [← Real.exp_nat_mul] at h
  convert h using 2
  ring
def payment (s : Finset ι) (p q : ι → Plaquette4D N) (t : ℝ) (U : Ω) :=
  Real.exp ((s.card : ℝ) / 156) * Real.exp (-separation s p q t U)

omit [∀ i, NeZero (N i)] in
theorem payment_cont (s : Finset ι) (p q : ι → Plaquette4D N) (t : ℝ) :
    Continuous (payment s p q t) :=
  continuous_const.mul (Real.continuous_exp.comp (separation_cont s p q t).neg)

omit [∀ i, NeZero (N i)] in
theorem payment_nonneg (s : Finset ι) (p q : ι → Plaquette4D N) (t : ℝ) (U : Ω) :
    0 ≤ payment s p q t U := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem payment_le (hN : ∀ j, 2 ≤ N j) {s : Finset ι} {p q : ι → Plaquette4D N}
    (hs : Exclusive s p q) {t : ℝ} (ht : 0 ≤ t) :
    μ t N (payment s p q t) ≤ Real.exp (-(s.card : ℝ) / 156) := by
  unfold payment
  rw [ymExpect4D_const_mul]
  refine (mul_le_mul_of_nonneg_left (weighted_separation hN hs ht) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

omit [∀ i, NeZero (N i)] in
theorem payment_one {s : Finset ι} {p q : ι → Plaquette4D N} {t : ℝ} {U : Ω}
    (h : 156 * separation s p q t U ≤ s.card) : 1 ≤ payment s p q t U := by
  rw [payment,← Real.exp_add,Real.one_le_exp_iff]
  linarith only [h]

theorem lower_tail (hN : ∀ j, 2 ≤ N j) {s : Finset ι} {p q : ι → Plaquette4D N}
    (hs : Exclusive s p q) {t : ℝ} (ht : 0 ≤ t) :
    wilsonProb4D G χ t N {U | 156 * separation s p q t U ≤ s.card} ≤
      Real.exp (-(s.card : ℝ) / 156) := by
  refine le_trans ?_ (payment_le hN hs ht)
  exact wilsonProb4D_le_ymExpect4D G (continuous_charPlaq G su2FundRep) t N
    (measurableSet_le (measurable_const.mul (separation_cont s p q t).measurable) measurable_const)
    (payment_cont s p q t) (payment_nonneg s p q t) (fun _ hu ↦ payment_one hu)

end
end Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
