/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Noncommutative transport in a lattice box

An invariant distance may be a pseudometric. This permits measuring
a family of connections in a single quadratic mean. Compare the
canonical paths to the two ends of a link by commuting a single
plaquette at the last step. The estimate depends only on the side
of the box.

Use the lower corner of a pair of sites to define a transport between
them. For four sites in a fixed small box, its error around the square
is controlled by the elementary plaquette errors in that box.
-/

namespace Aperanton.TransportOnAnIntegerBoxWithControlledPlaquetteErrors4D

open Aperanton.WeitzenbockLatticeGreenTent4D

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4
local notation "up" => shiftZ4
local notation "back" => unshiftZ4
variable {G : Type*} [Group G]

structure InvariantDistance (G : Type*) [Group G] where
  gap : G → G → ℝ
  nonneg : ∀ x y, 0 ≤ gap x y
  self : ∀ x, gap x x = 0
  symm : ∀ x y, gap x y = gap y x
  triangle : ∀ x y z, gap x z ≤ gap x y + gap y z
  left : ∀ a x y, gap (a * x) (a * y) = gap x y
  right : ∀ a x y, gap (x * a) (y * a) = gap x y

variable (D : InvariantDistance G)

theorem mul_gap (x y z w : G) :
    D.gap (x * y) (z * w) ≤ D.gap x z + D.gap y w :=
  (D.triangle _ (z * y) _).trans_eq (by rw [D.right,D.left])

theorem inv_gap (x y : G) : D.gap x⁻¹ y⁻¹ = D.gap x y := by
  rw [← D.left x,← D.right y]
  simp only [mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
  exact D.symm _ _

abbrev Links (G : Type*) := SiteZ4 → Fin 4 → G

def square (U : Links G) (x : Z) (i j : I) :=
  D.gap (U x i * U (up x i) j) (U x j * U (up x j) i)

theorem square_symm (U : Links G) (x : Z) (i j : I) :
    square D U x i j = square D U x j i :=
  D.symm _ _

def change (g : Z → G) (U : Links G) : Links G :=
  fun x i ↦ g x * U x i * (g (up x i))⁻¹

theorem square_change (g : Z → G) (U : Links G) (x : Z) (i j : I) :
    square D (change g U) x i j = square D U x i j := by
  have he (i j : I) : change g U x i * change g U (up x i) j =
      g x * (U x i * U (up x i) j) * (g (up (up x i) j))⁻¹ := by
    unfold change
    group
  rw [square,he,he,shiftZ4_comm x j i,D.right,D.left]
  rfl

def region (c : Z) (r : ℕ) (x : Z) := c ≤ x ∧ ∀ i, x i ≤ c i + (r : ℤ)

def depth (c x : Z) : ℕ := ∑ i, (x i - c i).toNat

variable {c x y : Z} {r n : ℕ} {B : ℝ}

theorem depth_zero (x : Z) : depth x x = 0 := by simp [depth]

theorem depth_bound (h : region c r x) : depth c x ≤ 4 * r := by
  have h₁ : depth c x ≤ ∑ _ : I, r := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := h.2 i
    omega
  simpa using h₁

theorem depth_step (h : c ≤ x) (i : I) : depth c (up x i) = depth c x + 1 := by
  have he (j : I) :
      (up x i j - c j).toNat = (x j - c j).toNat + if j = i then 1 else 0 := by
    have hx : c j ≤ x j := h j
    unfold shiftZ4
    split <;> omega
  simp only [depth,he,Finset.sum_add_distrib]
  simp

theorem bounds_back (h : c ≤ x) {i : I} (hi : c i < x i) : c ≤ back x i := by
  intro j
  have hx : c j ≤ x j := h j
  by_cases e : j = i
  · subst j
    simp only [unshiftZ4,↓reduceIte]
    omega
  simp only [unshiftZ4,ite_eq_right e,sub_zero]
  exact hx

theorem depth_back (h : c ≤ x) {i : I} (hi : c i < x i) :
    depth c x = depth c (back x i) + 1 := by
  simpa only [shiftZ4_unshiftZ4] using depth_step (bounds_back h hi) i

theorem inward (h : region c r x) {i : I} (hi : c i < x i) : region c r (back x i) := by
  refine ⟨bounds_back h.1 hi,fun j ↦ ?_⟩
  have := h.2 j
  unfold unshiftZ4
  split <;> omega

def last (c x : Z) : I := if h : ∃ i, c i < x i then h.choose else 0

theorem last_lt (h : c ≤ x) (hne : x ≠ c) : c (last c x) < x (last c x) := by
  have he : ∃ i, c i < x i := by
    by_contra! hf
    exact hne (le_antisymm hf h)
  rw [last,dite_eq_left he]
  exact he.choose_spec

def walk (U : Links G) (c : Z) : ℕ → Z → G
  | 0, _ => 1
  | n+1, y => walk U c n (back y (last c y)) * U (back y (last c y)) (last c y)

def rise (U : Links G) (c x : Z) := walk U c (depth c x) x

theorem start (U : Links G) (x : Z) : rise U x x = 1 := by rw [rise,depth_zero,walk]

theorem rise_last (U : Links G) (h : c ≤ x) (hne : x ≠ c) :
    rise U c x = rise U c (back x (last c x)) * U (back x (last c x)) (last c x) := by
  unfold rise
  rw [depth_back h (last_lt h hne),walk]

theorem forward (h : c ≤ x) (i : I) : c ≤ up x i := by
  intro j
  have hx : c j ≤ x j := h j
  change c j ≤ x j + if j = i then 1 else 0
  split <;> omega

theorem forward_ne (h : c ≤ x) (i : I) : up x i ≠ c := by
  intro e
  have he := congrFun e i
  simp only [shiftZ4,↓reduceIte] at he
  have hx : c i ≤ x i := h i
  omega

theorem shrink (hx : region c r x) (hy : region c r y) (h : x ≤ y) (i : I)
    (hi : x i < y i) : region c r (up x i) := by
  refine ⟨forward hx.1 i,fun j ↦ le_trans ?_ (hy.2 j)⟩
  by_cases e : j = i
  · subst j
    simp only [shiftZ4,↓reduceIte]
    omega
  simpa only [shiftZ4,ite_eq_right e,add_zero] using h j

theorem commute_link (U : Links G) (g : Z → G) (z : Z) (i j : I) :
    D.gap (g (up z j) * U (up z j) i) (g (up z i) * U (up z i) j) ≤
      D.gap (g z * U z j) (g (up z j)) + square D U z j i +
        D.gap (g z * U z i) (g (up z i)) := by
  refine (D.triangle _ (g z * U z i * U (up z i) j) _).trans (add_le_add ?_ ?_)
  · refine (D.triangle _ (g z * U z j * U (up z j) i) _).trans_eq ?_
    rw [D.right,D.symm (g _),mul_assoc,mul_assoc,D.left]
    rfl
  · rw [D.right]

theorem link_induction (U : Links G) (hB : 0 ≤ B)
    (hd : ∀ z, region c r z → ∀ i j, square D U z i j ≤ B)
    (n : ℕ) (hx : region c r x) (hn : depth c x ≤ n) (i : I) :
    D.gap (rise U c x * U x i) (rise U c (up x i)) ≤ 3 ^ n * B := by
  induction n generalizing x i with
  | zero =>
    have hh := forward hx.1 i
    have he := forward_ne hx.1 i
    have hl := last_lt hh he
    let j := last c (up x i)
    have hj : j = i := by
      by_contra h
      change c j < up x i j at hl
      have hu : c j < x j := by simpa only [shiftZ4,ite_eq_right h,add_zero] using hl
      have := depth_back hx.1 hu
      omega
    change last c (up x i) = i at hj
    rw [rise_last U hh he,hj,unshiftZ4_shiftZ4,D.self]
    positivity
  | succ n ih =>
    let j := last c (up x i)
    have hh := forward hx.1 i
    have he := forward_ne hx.1 i
    have hl := last_lt hh he
    rw [rise_last U hh he]
    by_cases hji : j = i
    · rw [show last c (up x i) = i from hji,unshiftZ4_shiftZ4,D.self]
      positivity
    have hj : c j < x j := by
      change c j < up x i j at hl
      simpa only [shiftZ4,ite_eq_right hji,add_zero] using hl
    have hm := depth_back hx.1 hj
    let w := back x j
    have hw : region c r w := inward hx hj
    have h₀ : depth c w ≤ n := by unfold w; omega
    have hj' := ih hw h₀ j
    have hi' := ih hw h₀ i
    have ht := (commute_link D U (rise U c) w i j).trans
      (add_le_add (add_le_add hj' (hd w hw j i)) hi')
    have h₁ : up w j = x := shiftZ4_unshiftZ4 x j
    have h₂ : back (up x i) j = up w i := (shiftZ4_unshiftZ4_comm x i j).symm
    rw [h₁] at ht
    change D.gap _ (rise U c (back (up x i) j) * U (back (up x i) j) j) ≤ _
    rw [h₂]
    refine ht.trans ?_
    rw [pow_succ]
    linarith only [le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := n))]

theorem flat (U : Links G) (hB : 0 ≤ B)
    (hd : ∀ z, region c r z → ∀ i j, square D U z i j ≤ B)
    (hx : region c r x) (i : I) :
    D.gap (change (rise U c) U x i) 1 ≤ 3 ^ (4 * r) * B := by
  rw [change,← D.right (rise U c (up x i)),inv_mul_cancel_right,one_mul]
  exact link_induction D U hB hd _ hx (depth_bound hx) i

theorem path_step (U : Links G) (x : Z) (i : I) :
    rise U x (up x i) = U x i := by
  have he (j : I) (h : x j < up x i j) : j = i := by
    by_contra hn
    simp only [shiftZ4,ite_eq_right hn,add_zero,lt_self_iff_false] at h
  have h := forward (le_refl x) i
  have hf := forward_ne (le_refl x) i
  rw [rise_last U h hf,he _ (last_lt h hf),unshiftZ4_shiftZ4,start,one_mul]

theorem rise_change (g : Z → G) (U : Links G) (h : x ≤ y) :
    rise (change g U) x y = g x * rise U x y * (g y)⁻¹ := by
  induction en : depth x y generalizing y with
  | zero =>
    by_cases e : y = x
    · subst y
      rw [start,start,mul_one,mul_inv_cancel]
    have := depth_back h (last_lt h e)
    omega
  | succ n ih =>
    have e : y ≠ x := by rintro rfl; rw [depth_zero] at en; omega
    have hl := last_lt h e
    have ht := depth_back h hl
    rw [rise_last _ h e,rise_last U h e,ih (bounds_back h hl) (by omega),change,
      shiftZ4_unshiftZ4]
    group

theorem path_bound (U : Links G)
    (hd : ∀ z, region c r z → ∀ i, D.gap (U z i) 1 ≤ B)
    (hx : region c r x) (hy : region c r y) (h : x ≤ y) :
    D.gap (rise U x y) 1 ≤ (depth x y : ℝ) * B := by
  induction en : depth x y generalizing y with
  | zero =>
    by_cases e : y = x
    · subst y
      rw [start,D.self]
      simp
    have := depth_back h (last_lt h e)
    omega
  | succ n ih =>
    have e : y ≠ x := by rintro rfl; rw [depth_zero] at en; omega
    have hl := last_lt h e
    have ht := depth_back h hl
    have hm := inward hy (lt_of_le_of_lt (hx.1 _) hl)
    rw [rise_last U h e]
    refine (D.triangle _ (1 * U (back y (last x y)) (last x y)) _).trans ?_
    rw [D.right,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih hm (bounds_back h hl) (by omega)) (hd _ hm _)

/-! ## Transport through the lower corner -/

def arc (U : Links G) (x y : Z) :=
  (rise U (x ⊓ y) x)⁻¹ * rise U (x ⊓ y) y

theorem arc_same (U : Links G) (x : Z) : arc U x x = 1 := by rw [arc,inv_mul_cancel]

theorem arc_step (U : Links G) (x : Z) (i : I) :
    arc U x (up x i) = U x i := by
  rw [arc,inf_eq_left.mpr (forward (le_refl x) i),start,inv_one,one_mul,path_step]

theorem arc_change (g : Z → G) (U : Links G) (x y : Z) :
    arc (change g U) x y = g x * arc U x y * (g y)⁻¹ := by
  rw [arc,arc,rise_change g U inf_le_left,rise_change g U inf_le_right]
  group

theorem arc_bound (U : Links G) (hB : 0 ≤ B)
    (hd : ∀ z, region c r z → ∀ i, D.gap (U z i) 1 ≤ B)
    (hx : region c r x) (hy : region c r y) :
    D.gap (arc U x y) 1 ≤ 8 * (r : ℝ) * B := by
  have hm : region c r (x ⊓ y) :=
    ⟨le_inf hx.1 hy.1,fun i ↦ le_trans (inf_le_left (a := x) (b := y) i) (hx.2 i)⟩
  have h₁ := path_bound D U hd hm hx inf_le_left
  have h₂ := path_bound D U hd hm hy inf_le_right
  have hh {u : Z} (h : region c r u) (he : x ⊓ y ≤ u) :
      (depth (x ⊓ y) u : ℝ) ≤ 4 * r := by
    have h' : region (x ⊓ y) r u :=
      ⟨he,fun i ↦ le_trans (h.2 i) (by gcongr; exact hm.1 i)⟩
    exact_mod_cast depth_bound h'
  have h₃ := mul_le_mul_of_nonneg_right (hh hx inf_le_left) hB
  have h₄ := mul_le_mul_of_nonneg_right (hh hy inf_le_right) hB
  have h₅ := mul_gap D (rise U (x ⊓ y) x)⁻¹ (rise U (x ⊓ y) y) 1⁻¹ 1
  rw [inv_gap,inv_one,one_mul] at h₅
  unfold arc
  linarith only [h₁,h₂,h₃,h₄,h₅]

def loopGap (U : Links G) (x y z w : Z) :=
  D.gap (arc U x y * arc U y w) (arc U x z * arc U z w)

theorem loop_change (g : Z → G) (U : Links G) (x y z w : Z) :
    loopGap D (change g U) x y z w = loopGap D U x y z w := by
  have h (v : Z) : arc (change g U) x v * arc (change g U) v w =
      g x * (arc U x v * arc U v w) * (g w)⁻¹ := by
    rw [arc_change,arc_change]
    group
  rw [loopGap,h,h,D.right,D.left]
  rfl

theorem mul_one_gap (x y : G) : D.gap (x * y) 1 ≤ D.gap x 1 + D.gap y 1 := by
  simpa only [one_mul] using mul_gap D x y 1 1

theorem loop_bound (U : Links G) (hB : 0 ≤ B)
    (hd : ∀ a, region c r a → ∀ i j, square D U a i j ≤ B)
    {z w : Z} (hx : region c r x) (hy : region c r y) (hz : region c r z) (hw : region c r w) :
    loopGap D U x y z w ≤ 32 * (r : ℝ) * 3 ^ (4 * r) * B := by
  let V := change (rise U c) U
  have he (a : Z) (ha : region c r a) (i : I) :
      D.gap (V a i) 1 ≤ 3 ^ (4 * r) * B := flat D U hB hd ha i
  have h (v : Z) (hv : region c r v) :
      D.gap (arc V x v * arc V v w) 1 ≤ 16 * (r : ℝ) * 3 ^ (4 * r) * B := by
    refine (mul_one_gap D _ _).trans ?_
    have h₀ : 0 ≤ (3:ℝ) ^ (4 * r) * B := by positivity
    exact (add_le_add (arc_bound D V h₀ he hx hv)
      (arc_bound D V h₀ he hv hw)).trans_eq (by ring)
  rw [← loop_change D (rise U c) U,loopGap]
  refine (D.triangle _ 1 _).trans ?_
  rw [D.symm 1]
  exact (add_le_add (h y hy) (h z hz)).trans_eq (by ring)

end
end Aperanton.TransportOnAnIntegerBoxWithControlledPlaquetteErrors4D
