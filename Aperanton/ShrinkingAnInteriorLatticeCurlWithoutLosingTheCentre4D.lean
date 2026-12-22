/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteCurlTestsOnTheIntegerLattice4D

/-!
# Moving a compact lattice curl inside a smaller box

In one coordinate interpolate a link potential with its two translates.
Use different weights for links along that coordinate and links across
it, so that the curl has the same interpolation law. On an unshifted
central interval the transformation is the identity. At either endpoint
the transformation uses only the exterior value.

The sums along the rows of each interpolation are at most 1 + 8/t,
and the sums along the columns are at most one. Four applications
compress the link support from radius t to t - 1 at a squared norm
cost of at most (1 + 8/t)^4. The bound concerns the curl alone.
-/

namespace Aperanton.ShrinkingAnInteriorLatticeCurlWithoutLosingTheCentre4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheExteriorOfAFourDimensionalLinkBox (outside_of coord)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {t : ℕ} {x : Z} {A : Pot} {F : Forms} {z : ℤ}

def rise (t : ℕ) (z : ℤ) : ℝ := min 1 (max 0 (4 * (z : ℝ) / (t : ℝ) - 2))

theorem rise_nn (t : ℕ) (z : ℤ) : 0 ≤ rise t z :=
  le_min zero_le_one (le_max_left _ _)

theorem rise_le (t : ℕ) (z : ℤ) : rise t z ≤ 1 := min_le_left _ _

theorem rise_zero (ht : 8 ≤ t) (hz : 2 * z ≤ t) : rise t z = 0 := by
  have h : (4 : ℝ) * z / (t : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (t : ℝ))]
    linarith only [show (2 : ℝ) * z ≤ t by exact_mod_cast hz]
  rw [rise,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

theorem rise_one (ht : 8 ≤ t) (hz : (t : ℤ) - 1 ≤ z) : rise t z = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < (t : ℝ))]
  have h : 3 * (t : ℤ) ≤ 4 * z := by omega
  norm_num
  exact_mod_cast h

theorem rise_step (t : ℕ) (z : ℤ) :
    rise t z ≤ rise t (z + 1) ∧ rise t (z + 1) ≤ rise t z + 4 / t := by
  have h : 0 ≤ (4 : ℝ) / t := by positivity
  have he : (4 : ℝ) * (↑(z + 1) : ℝ) / t - 2 = 4 * z / (t : ℝ) - 2 + 4 / t := by
    push_cast
    ring
  unfold rise
  rw [he]
  generalize (4 : ℝ) * z / (t : ℝ) - 2 = a
  constructor
  · exact min_le_min_left _ (max_le_max_left _ (le_add_of_nonneg_right h))
  · rcases le_total 1 (max 0 a) with h₁|h₁
    · rw [min_eq_left h₁]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right h)
    rw [min_eq_right h₁]
    exact (min_le_right _ _).trans (max_le (add_nonneg (le_max_left _ _) h)
      (add_le_add_left (le_max_right _ _) _))

def front (t : ℕ) (z : ℤ) (b : Bool) := rise t (if b then z + 1 else z)

def middle (t : ℕ) (z : ℤ) (b : Bool) := 1 - rise t z - rise t (if b then -(z + 1) else -z)

def back (t : ℕ) (z : ℤ) := rise t (-z)

def mix (t : ℕ) (z : ℤ) (b : Bool) (u v w : ℝ) :=
  front t z b * u + middle t z b * v + back t z * w

theorem middle_nn (ht : 8 ≤ t) (z : ℤ) (b : Bool) : 0 ≤ middle t z b := by
  unfold middle
  by_cases h : 2 * z ≤ t
  · rw [rise_zero ht h,sub_zero]
    exact sub_nonneg.mpr (rise_le _ _)
  rw [rise_zero (z := if b then -(z + 1) else -z) ht (by split <;> omega),sub_zero]
  exact sub_nonneg.mpr (rise_le _ _)

def factor (t : ℕ) := 1 + 8 / (t : ℝ)

theorem factor_one (t : ℕ) : 1 ≤ factor t := le_add_of_nonneg_right (by positivity)

theorem rows (t : ℕ) (z : ℤ) (b : Bool) :
    front t z b + middle t z b + back t z ≤ factor t := by
  have h := (rise_step t z).2
  have k := (rise_step t (-(z + 1))).2
  rw [show -(z + 1) + 1 = -z by ring] at k
  cases b
  · refine le_trans (le_of_eq ?_) (factor_one t)
    simp only [front,middle,back,↓reduceIte,Bool.false_eq_true]
    ring
  · simp only [front,middle,back,↓reduceIte,factor]
    rw [show 8 / (t : ℝ) = 4 / t + 4 / t by ring]
    linarith only [h,k]

theorem columns_bound (t : ℕ) (z : ℤ) (b : Bool) :
    front t (z - 1) b + middle t z b + back t (z + 1) ≤ 1 := by
  have h := (rise_step t (z - 1)).1
  have k := (rise_step t (-(z + 1))).1
  rw [sub_add_cancel] at h
  rw [show -(z + 1) + 1 = -z by ring] at k
  cases b <;> simp only [front,middle,back,↓reduceIte,Bool.false_eq_true,sub_add_cancel] <;>
    linarith only [h,k]

theorem mix_sq (ht : 8 ≤ t) (z : ℤ) (b : Bool) (u v w : ℝ) :
    mix t z b u v w ^ 2 ≤ factor t * mix t z b (u ^ 2) (v ^ 2) (w ^ 2) := by
  have hf : 0 ≤ front t z b := rise_nn _ _
  have hm := middle_nn ht z b
  have hb : 0 ≤ back t z := rise_nn _ _
  unfold mix
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rows t z b) (by positivity))
  linarith only [mul_nonneg (mul_nonneg hf hm) (sq_nonneg (u-v)),
    mul_nonneg (mul_nonneg hf hb) (sq_nonneg (u-w)),
    mul_nonneg (mul_nonneg hm hb) (sq_nonneg (v-w))]

theorem central (ht : 8 ≤ t) (hz : 2 * z.natAbs + 2 ≤ t) (b : Bool) (u v w : ℝ) :
    mix t z b u v w = v := by
  have ha : rise t z = 0 := rise_zero ht (by omega)
  have hb : rise t (-z) = 0 := rise_zero ht (by omega)
  have hc : rise t (z + 1) = 0 := rise_zero ht (by omega)
  have hd : rise t (-(z + 1)) = 0 := rise_zero ht (by omega)
  cases b <;> simp only [mix,front,middle,back,↓reduceIte,Bool.false_eq_true,ha,hb,hc,hd] <;>
    ring

theorem outward_high (ht : 8 ≤ t) (hz : (t : ℤ) ≤ z) (b : Bool) (u v w : ℝ) :
    mix t z b u v w = u := by
  have ha : rise t z = 1 := rise_one ht (by omega)
  have hb : rise t (-z) = 0 := rise_zero ht (by omega)
  have hc : rise t (z + 1) = 1 := rise_one ht (by omega)
  have hd : rise t (-(z + 1)) = 0 := rise_zero ht (by omega)
  cases b <;> simp only [mix,front,middle,back,↓reduceIte,Bool.false_eq_true,ha,hb,hc,hd] <;>
    ring

theorem outward_low (ht : 8 ≤ t) (hz : z ≤ -(t : ℤ)) (b : Bool) (u v w : ℝ) :
    mix t z b u v w = w := by
  have ha : rise t z = 0 := rise_zero ht (by omega)
  have hb : rise t (-z) = 1 := rise_one ht (by omega)
  have hc : rise t (z + 1) = 0 := rise_zero ht (by omega)
  have hd : rise t (-(z + 1)) = 1 := rise_one ht (by omega)
  cases b <;> simp only [mix,front,middle,back,↓reduceIte,Bool.false_eq_true,ha,hb,hc,hd] <;>
    ring

theorem mix_sub (t : ℕ) (z : ℤ) (b : Bool) (u v w a c d : ℝ) :
    mix t z b u v w - mix t z b a c d = mix t z b (u - a) (v - c) (w - d) := by
  unfold mix
  ring

theorem mix_difference (t : ℕ) (z : ℤ) (p u v w : ℝ) :
    mix t (z + 1) false p u v - mix t z false u v w =
      mix t z true (p - u) (u - v) (v - w) := by
  simp [mix,front,middle,back]
  ring

def along (t : ℕ) (a : I) (b : Bool) (f : Z → ℝ) (x : Z) :=
  mix t (x a) b (f (shiftZ4 x a)) (f x) (f (unshiftZ4 x a))

theorem transverse {a i : I} (hi : a ≠ i) (t : ℕ) (b : Bool) (f : Z → ℝ) (x : Z) :
    fwdDiffZ4 i (along t a b f) x = along t a b (fwdDiffZ4 i f) x := by
  have hx : shiftZ4 x i a = x a := by simp [shiftZ4,hi]
  simp only [along,fwdDiffZ4,hx,shiftZ4_comm x i a,← shiftZ4_unshiftZ4_comm,mix_sub]

theorem longitudinal (t : ℕ) (a : I) (f : Z → ℝ) (x : Z) :
    fwdDiffZ4 a (along t a false f) x = along t a true (fwdDiffZ4 a f) x := by
  have hx : shiftZ4 x a a = x a + 1 := by simp [shiftZ4]
  simp only [along,fwdDiffZ4,hx,unshiftZ4_shiftZ4,shiftZ4_unshiftZ4,mix_difference]

def move (t : ℕ) (a : I) (A : Pot) : Pot := fun x i ↦
  along t a (decide (a = i)) (fun y ↦ A y i) x

theorem move_strength (t : ℕ) (a : I) (A : Pot) {i j : I} (h : i ≠ j) (x : Z) :
    fieldStrengthZ4 (move t a A) i j x =
      along t a (decide (a = i ∨ a = j)) (fieldStrengthZ4 A i j) x := by
  have hd (i j : I) (h : i ≠ j) :
      fwdDiffZ4 i (fun y ↦ move t a A y j) x =
        along t a (decide (a = i ∨ a = j)) (fwdDiffZ4 i (fun y ↦ A y j)) x := by
    by_cases hi : a = i
    · subst i
      simpa [move,h] using longitudinal t a (fun y ↦ A y j) x
    simpa [move,hi] using transverse hi t (decide (a = j)) (fun y ↦ A y j) x
  rw [fieldStrengthZ4,hd i j h,hd j i (Ne.symm h)]
  have he : (a = j ∨ a = i) = (a = i ∨ a = j) := propext or_comm
  simp only [he,along,fieldStrengthZ4,mix_sub]

theorem move_support (ht : 8 ≤ t) (ha : Supported t A) (a : I) {x : Z}
    (hx : t ≤ (x a).natAbs) (i : I) : move t a A x i = 0 := by
  unfold move along
  by_cases h : (t : ℤ) ≤ x a
  · rw [outward_high ht h]
    apply ha
    exact outside_of (i := a) (by simp only [shiftZ4,↓reduceIte]; omega)
  rw [outward_low ht (by omega)]
  apply ha
  exact outside_of (i := a) (by simp only [unshiftZ4,↓reduceIte]; omega)

theorem transverse_support {a j : I} (h : a ≠ j) {s : ℕ}
    (ha : ∀ x : Z, s ≤ (x j).natAbs → ∀ i, A x i = 0)
    (hx : s ≤ (x j).natAbs) (i : I) : move t a A x i = 0 := by
  have hp : s ≤ (shiftZ4 x a j).natAbs := by simpa [shiftZ4,Ne.symm h] using hx
  have hm : s ≤ (unshiftZ4 x a j).natAbs := by simpa [unshiftZ4,Ne.symm h] using hx
  simp only [move,along,mix,ha _ hx,ha _ hp,ha _ hm,mul_zero,add_zero]

theorem move_inside (ht : 8 ≤ t) (ha : Supported t A) (a : I) : Supported t (move t a A) := by
  intro x hx i
  obtain ⟨j,hj⟩ := TheExteriorOfAFourDimensionalLinkBox.outside hx
  by_cases h : a = j
  · subst j
    exact move_support ht ha a hj.le i
  exact transverse_support h (fun y hy ↦ ha y (outside_of hy)) hj i

def touches (a : I) (l : Plane) := decide (a = l.1.1 ∨ a = l.1.2)

def up (a : I) (p : Face) : Face := (shiftZ4 p.1 a,p.2)
def down (a : I) (p : Face) : Face := (unshiftZ4 p.1 a,p.2)

theorem up_inj (a : I) : Function.Injective (up a) :=
  Function.LeftInverse.injective (g := down a) (by rintro ⟨x,l⟩; simp [up,down])

theorem down_inj (a : I) : Function.Injective (down a) :=
  Function.LeftInverse.injective (g := up a) (by rintro ⟨x,l⟩; simp [up,down])

theorem enlarge (t : ℕ) {g : Face → Face} (hi : Function.Injective g)
    (hs : ∀ p ∈ faces t, g p ∈ faces (t + 1)) (f : Face → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ p ∈ faces t, f (g p) ≤ ∑ p ∈ faces (t + 1), f p := by
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hs)
    (fun p _ _ ↦ hf p)

theorem energy_sum (ht : 8 ≤ t) (a : I) (F : Forms) :
    ∑ p ∈ faces (t + 1), mix t (p.1 a) (touches a p.2)
      (F (up a p) ^ 2) (F p ^ 2) (F (down a p) ^ 2) ≤ ‖F‖ ^ 2 := by
  let U (p : Face) := front t (p.1 a - 1) (touches a p.2) * F p ^ 2
  let V (p : Face) := middle t (p.1 a) (touches a p.2) * F p ^ 2
  let W (p : Face) := back t (p.1 a + 1) * F p ^ 2
  have hu := enlarge (t + 1) (up_inj a) (fun p hp ↦ face_mem.mpr
    ((infNormZ4_shift_le p.1 a).1.trans (Nat.succ_le_succ (face_mem.mp hp)))) U
    (fun p ↦ mul_nonneg (rise_nn _ _) (sq_nonneg _))
  have hv := enlarge (t + 1) (Function.injective_id) (fun p hp ↦ face_mem.mpr
    ((face_mem.mp hp).trans (Nat.le_succ _))) V
    (fun p ↦ mul_nonneg (middle_nn ht _ _) (sq_nonneg _))
  have hw := enlarge (t + 1) (down_inj a) (fun p hp ↦ face_mem.mpr
    ((infNormZ4_shift_le p.1 a).2.trans (Nat.succ_le_succ (face_mem.mp hp)))) W
    (fun p ↦ mul_nonneg (rise_nn _ _) (sq_nonneg _))
  have he (p : Face) : mix t (p.1 a) (touches a p.2) (F (up a p) ^ 2)
      (F p ^ 2) (F (down a p) ^ 2) = U (up a p) + V (id p) + W (down a p) := by
    have h₁ : (up a p).1 a - 1 = p.1 a := by simp [up,shiftZ4]
    have h₂ : (down a p).1 a + 1 = p.1 a := by simp [down,unshiftZ4]
    simp only [U,V,W,h₁,h₂,mix,id]
    rfl
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hu hv) hw).trans ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum ?_) (sq_sum_le _ F)
  intro p _
  unfold U V W
  rw [← add_mul,← add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (columns_bound _ _ _)

theorem move_curl (ht : 8 ≤ t) (ha : Supported t A) (a : I) (p : Face) :
    curl t (move t a A) p = mix t (p.1 a) (touches a p.2) (curl t A (up a p))
      (curl t A p) (curl t A (down a p)) := by
  rcases p with ⟨x,l⟩
  simp only [up,down,← val_plane,val_curl (move_inside ht ha a),val_curl ha,
    move_strength _ _ _ (ne_of_lt l.property),along,touches]

theorem move_norm (ht : 8 ≤ t) (ha : Supported t A) (a : I) :
    ‖curl t (move t a A)‖ ^ 2 ≤ factor t * ‖curl t A‖ ^ 2 := by
  have h := inside_in (curl_mem t (move t a A))
  rw [← real_inner_self_eq_norm_sq,dot_sum h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_sum ht a (curl t A))
    (zero_le_one.trans (factor_one _)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [← sq,move_curl ht ha]
  exact mix_sq ht _ _ _ _ _

theorem move_set (ht : 8 ≤ t) (ha : Supported t A) (D : Finset I) :
    ∃ B : Pot, Supported t B ∧
      (∀ j ∈ D, ∀ x : Z, t ≤ (x j).natAbs → ∀ i, B x i = 0) ∧
      (∀ p : Face, 2 * infNormZ4 p.1 + 2 ≤ t → curl t B p = curl t A p) ∧
      ‖curl t B‖ ^ 2 ≤ factor t ^ D.card * ‖curl t A‖ ^ 2 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨A,ha,by simp,fun _ _ ↦ rfl,by simp⟩
  | @insert a D hD ih =>
    obtain ⟨B,hb,hz,hc,hn⟩ := ih
    refine ⟨move t a B,move_inside ht hb a,?_,?_,?_⟩
    · intro j hj x hx i
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact move_support ht hb _ hx i
      exact transverse_support (a := a) (j := j) (fun e ↦ hD (e.symm ▸ hj)) (hz j hj) hx i
    · intro p hp
      have h := coord (le_refl (infNormZ4 p.1)) a
      rw [move_curl ht hb,central ht (by omega),hc p hp]
    · rw [Finset.card_insert_of_notMem hD,pow_succ' (factor t),mul_assoc]
      exact (move_norm ht hb a).trans
        (mul_le_mul_of_nonneg_left hn (zero_le_one.trans (factor_one _)))

theorem shrink (ht : 8 ≤ t) (hf : F ∈ insideSpace t) :
    ∃ G ∈ insideSpace (t - 1),
      (∀ p : Face, 2 * infNormZ4 p.1 + 2 ≤ t → G p = F p) ∧
      ‖G‖ ^ 2 ≤ factor t ^ 4 * ‖F‖ ^ 2 := by
  obtain ⟨A,ha,h⟩ := from_span hf
  obtain ⟨B,hBt,hz,hc,hn⟩ := move_set ht ha Finset.univ
  have hb : Supported (t - 1) B := by
    intro y hy i
    obtain ⟨j,hj⟩ := TheExteriorOfAFourDimensionalLinkBox.outside hy
    exact hz j (Finset.mem_univ _) _ (by omega) i
  have hB : curl (t - 1) B = curl t B := by
    apply curl_eq hb
    unfold Represents
    exact val_curl hBt
  rw [Finset.card_univ,Fintype.card_fin] at hn
  rw [← curl_eq ha h]
  refine ⟨curl (t - 1) B,curl_mem _ _,?_⟩
  rw [hB]
  exact ⟨hc,hn⟩

theorem loss_bound (ht : 8 ≤ t) : factor t ^ 4 - 1 ≤ 120 / (t : ℝ) := by
  have h : (8 : ℝ) ≤ t := by exact_mod_cast ht
  let a := 8 / (t : ℝ)
  have ha : a ≤ 1 := (div_le_one (by positivity)).mpr h
  have hq : 0 ≤ a := by unfold a; positivity
  have hl (i : ℕ) : a ^ (i + 1) ≤ a := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hq (pow_le_one₀ hq ha)
  change (1 + a) ^ 4 - 1 ≤ _
  rw [show 120 / (t : ℝ) = 15 * a by unfold a; ring]
  linarith only [show a ^ 2 ≤ a from hl 1,show a ^ 3 ≤ a from hl 2,
    show a ^ 4 ≤ a from hl 3]

end
end Aperanton.ShrinkingAnInteriorLatticeCurlWithoutLosingTheCentre4D
