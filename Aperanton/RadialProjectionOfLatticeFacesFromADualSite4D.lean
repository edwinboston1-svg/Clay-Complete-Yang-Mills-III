/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Radial projection from a dual lattice site

Measure the radius in the maximum norm about the centre of a unit
four-dimensional cell. On each lattice face at least one coordinate
stays a half-integer relative to the centre, so the radial map is
defined on the entire face. The bounds below give control both of
the rounded image and of the distance between two sampled images.
-/

namespace Aperanton.RadialProjectionOfLatticeFacesFromADualSite4D

open Aperanton.WeitzenbockLatticeGreenTent4D

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4
local notation "V" => Fin 4 → ℝ
local notation "size" => infNormZ4
local notation "up" => shiftZ4

variable {r s : ℕ} {x y : Z} {a b : V} {δ : ℝ} {i j : I} {u v u' v' : ℝ}

def height (a : V) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i|

theorem ht_attained (a : V) : ∃ i, height a = |a i| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := I)) (fun i ↦ |a i|)
  exact ⟨i,hi⟩

theorem coord (a : V) (i : I) : |a i| ≤ height a :=
  Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_univ i)

theorem size_coord (x : Z) (i : I) : (x i).natAbs ≤ size x :=
  Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ i)

theorem size_attained (x : Z) : ∃ i, size x = (x i).natAbs := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i ↦ (x i).natAbs)
  exact ⟨i,hi⟩

theorem size_compare (x : Z) (i : I) : |(x i : ℝ)| ≤ size x := by
  have hh : |x i| ≤ (size x : ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast size_coord x i
  exact_mod_cast hh

theorem size_compare_eq (x : Z) : ∃ i, (size x : ℝ) = |(x i : ℝ)| := by
  obtain ⟨i,h⟩ := size_attained x
  refine ⟨i,?_⟩
  have hh : (size x : ℤ) = |x i| := by rw [h,Int.natCast_natAbs]
  exact_mod_cast hh

theorem ht_diff (h : ∀ l, |a l - b l| ≤ δ) : |height a - height b| ≤ δ := by
  obtain ⟨k,hk⟩ := ht_attained a
  obtain ⟨l,hl⟩ := ht_attained b
  apply abs_le.mpr
  constructor
  · linarith only [hl,coord a l,(abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (h l))).1]
  · linarith only [hk,coord b k,(abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (h k))).2]

/-! ## The face parameters and their distances -/

def axis (i : I) (u : ℝ) (l : I) := if l = i then u else 0

def point (x : Z) (i j : I) (u v : ℝ) : V :=
  fun l ↦ x l - (1 : ℝ)/2 + axis i u l + axis j v l

theorem point_pos (x : Z) (i j : I) (u v : ℝ) :
    1/2 ≤ height (point x i j u v) := by
  have hs : ∀ i j : I, ∃ l : I, l ≠ i ∧ l ≠ j := by decide
  obtain ⟨l,h₁,h₂⟩ := hs i j
  refine le_trans ?_ (coord _ l)
  simp only [point,axis,ite_eq_right h₁,ite_eq_right h₂,add_zero]
  rcases le_or_gt (x l) 0 with h|h
  · have hx : (x l : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith : 1/2 ≤ -((x l : ℝ) - 1/2)) (neg_le_abs _)
  · have hx : (1 : ℝ) ≤ x l := by exact_mod_cast (show (1 : ℤ) ≤ x l by omega)
    exact le_trans (by linarith : 1/2 ≤ (x l : ℝ) - 1/2) (le_abs_self _)

theorem axis_interval (i l : I) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    axis i u l ∈ Set.Icc (0 : ℝ) 1 := by
  unfold axis
  split
  · exact hu
  · exact ⟨le_rfl,zero_le_one⟩

theorem point_coord (x : Z) (i j l : I) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : |point x i j u v l - (x l : ℝ)| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := axis_interval i l hu
  obtain ⟨h₃,h₄⟩ := axis_interval j l hv
  dsimp [point]
  apply abs_le.mpr
  constructor <;> linarith

theorem point_size (x : Z) (i j : I) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |height (point x i j u v) - (size x : ℝ)| ≤ 2 := by
  obtain ⟨k,hk⟩ := ht_attained (point x i j u v)
  obtain ⟨l,hl⟩ := size_compare_eq x
  have h (a : I) := abs_le.mp
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (point_coord x i j a hu hv))
  exact abs_le.mpr ⟨by linarith only [hl,coord (point x i j u v) l,(h l).1],
    by linarith only [hk,size_compare x k,(h k).2]⟩

theorem point_scale (x : Z) (i j : I) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (size x : ℝ) + 1 ≤ 7 * height (point x i j u v) := by
  linarith only [point_pos x i j u v,(abs_le.mp (point_size x i j hu hv)).1]

theorem point_gap (x : Z) (i j l : I) :
    |point x i j u v l - point x i j u' v' l| ≤ |u-u'| + |v-v'| := by
  have h (i : I) (s t : ℝ) : |axis i s l - axis i t l| ≤ |s-t| := by
    unfold axis
    split
    · exact le_rfl
    · rw [sub_zero,abs_zero]
      exact abs_nonneg _
  unfold point
  rw [add_sub_add_comm,add_sub_add_left_eq_sub]
  exact (abs_add_le _ _).trans (add_le_add (h i u u') (h j v v'))

/-! ## Maximum norm expansion and rounding -/

def factor (r : ℕ) (a : V) := max ((r : ℝ) / height a) 1

def image (r : ℕ) (a : V) : Z := fun i ↦ ⌊1/2 + factor r a * a i⌋

theorem factor_pos (r : ℕ) (a : V) : 0 < factor r a :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

theorem factor_height (r : ℕ) (ha : 0 < height a) :
    factor r a * height a = max (r : ℝ) (height a) := by
  rw [factor,max_mul_of_nonneg _ _ ha.le,div_mul_cancel₀ _ ha.ne',one_mul]

theorem rounded (t : ℝ) : |(⌊1/2 + t⌋ : ℝ) - t| ≤ 1/2 := by
  apply abs_le.mpr
  exact ⟨by linarith only [Int.lt_floor_add_one (1/2 + t)],
    by linarith only [Int.floor_le (1/2 + t)]⟩

theorem image_size (r : ℕ) (ha : 0 < height a) :
    |(size (image r a) : ℝ) - max (r : ℝ) (height a)| ≤ 1/2 := by
  obtain ⟨k,hk⟩ := size_compare_eq (image r a)
  obtain ⟨l,hl⟩ := ht_attained a
  have h (i : I) : |(|(image r a i : ℝ)| - factor r a * |a i|)| ≤ 1/2 := by
    rw [←abs_of_pos (factor_pos r a),←abs_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (rounded _)
  rw [←factor_height r ha]
  refine abs_le.mpr ⟨?_,?_⟩
  · have hh := (abs_le.mp (h l)).1
    rw [←hl] at hh
    linarith only [hh,size_compare (image r a) l]
  · linarith only [hk,(abs_le.mp (h k)).2,
      mul_le_mul_of_nonneg_left (coord a k) (factor_pos r a).le]

theorem factor_gap (ha : 0 < height a) (hb : 0 < height b)
    (h : ∀ l, |a l - b l| ≤ δ) (r : ℕ) :
    |factor r a - factor r b| * height b ≤ r / height a * δ := by
  unfold factor
  refine (mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) hb.le).trans ?_
  nth_rw 2 [←abs_of_pos hb]
  rw [←abs_mul,sub_mul,div_mul_cancel₀ _ hb.ne',
    show (r : ℝ)/height a * height b - r = (r : ℝ)/height a * (height b - height a) by
      rw [mul_sub,div_mul_cancel₀ _ ha.ne'],abs_mul,abs_of_nonneg (by positivity :
        0 ≤ (r : ℝ)/height a),abs_sub_comm (height b)]
  exact mul_le_mul_of_nonneg_left (ht_diff h) (by positivity)

theorem expanded_gap (ha : 0 < height a) (hb : 0 < height b)
    (h : ∀ l, |a l - b l| ≤ δ) (r : ℕ) (i : I) :
    |factor r a * a i - factor r b * b i| ≤ (1 + 2 * (r / height a)) * δ := by
  have hδ := (abs_nonneg _).trans (h i)
  have h₀ : factor r a ≤ 1 + r / height a :=
    max_le (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  rw [show factor r a * a i - factor r b * b i =
    factor r a * (a i - b i) + (factor r a - factor r b) * b i by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (factor_pos r a),abs_mul]
  exact (add_le_add (mul_le_mul h₀ (h i) (abs_nonneg _) (by positivity))
    ((mul_le_mul_of_nonneg_left (coord b i) (abs_nonneg _)).trans
      (factor_gap ha hb h r))).trans_eq (by ring)

theorem close_round {s t : ℝ} (h : |s - t| ≤ 1) :
    (⌊1/2 + s⌋ - ⌊1/2 + t⌋).natAbs ≤ 1 := by
  have hh (u v : ℝ) (h : u-v ≤ 1) : ⌊1/2 + u⌋ ≤ ⌊1/2 + v⌋ + 1 := by
    rw [Int.floor_le_iff]
    push_cast
    linarith only [h,Int.lt_floor_add_one (1/2 + v)]
  have h₁ := hh s t (abs_le.mp h).2
  have h₂ := hh t s (by linarith only [(abs_le.mp h).1])
  omega

theorem close_image (ha : 0 < height a) (hb : 0 < height b)
    (h : ∀ l, |a l - b l| ≤ δ) (hs : (1 + 2 * (r / height a)) * δ ≤ 1) (l : I) :
    (image r a l - image r b l).natAbs ≤ 1 :=
  close_round ((expanded_gap ha hb h r l).trans hs)

theorem inside_image (hx : size x ≤ r + 4) (i j : I)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let y := image r (point x i j u v)
    r ≤ size y + 1 ∧ size y ≤ r + 7 := by
  intro y
  have hp : 0 < height (point x i j u v) := by linarith only [point_pos x i j u v]
  have h₀ : (size x : ℝ) ≤ r + 4 := by exact_mod_cast hx
  have h₁ := (abs_le.mp (point_size x i j hu hv)).2
  have h₂ : max (r : ℝ) (height (point x i j u v)) ≤ r + 6 :=
    max_le (by linarith) (by linarith only [h₀,h₁])
  have h₃ := abs_le.mp (image_size r hp)
  have hl : (r : ℝ) ≤ size y + 1 := by
    unfold y
    linarith only [h₃.1,le_max_left (r : ℝ) (height (point x i j u v))]
  have hu' : (size y : ℝ) ≤ r + 7 := by unfold y; linarith only [h₂,h₃.2]
  exact_mod_cast And.intro hl hu'

/-! ## Fixed exterior edges and the boundary of a face -/

def edge (x : Z) (i : I) (u : ℝ) : V := fun l ↦ x l - (1 : ℝ)/2 + axis i u l

theorem bottom (x : Z) (i j : I) (u : ℝ) : point x i j u 0 = edge x i u := by
  ext l
  simp [point,edge,axis]

theorem left (x : Z) (i j : I) (v : ℝ) : point x i j 0 v = edge x j v := by
  ext l
  simp [point,edge,axis]

theorem top (x : Z) (i j : I) (u : ℝ) : point x i j u 1 = edge (up x j) i u := by
  ext l
  simp only [point,edge,shiftZ4,axis]
  split_ifs <;> push_cast <;> ring

theorem right (x : Z) (i j : I) (v : ℝ) : point x i j 1 v = edge (up x i) j v := by
  ext l
  simp only [point,edge,shiftZ4,axis]
  split_ifs <;> push_cast <;> ring

theorem exterior (h : r + 3 ≤ size x) (i : I) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    image r (edge x i u) = if u = 1 then up x i else x := by
  have h₀ : (r : ℝ) + 3 ≤ size x := by exact_mod_cast h
  have h₁ := (abs_le.mp (point_size x i i hu (u := u) (v := 0) ⟨le_rfl,zero_le_one⟩)).1
  rw [bottom] at h₁
  have h₂ : factor r (edge x i u) = 1 := by
    apply max_eq_right
    rw [div_le_iff₀ (by linarith only [h₀,h₁] : 0 < height (edge x i u)),one_mul]
    linarith only [h₀,h₁]
  ext l
  change ⌊1/2 + factor r (edge x i u) * edge x i u l⌋ = _
  rw [h₂,one_mul]
  obtain ⟨hu,hv⟩ := hu
  split_ifs with h'
  · subst u
    rw [Int.floor_eq_iff]
    simp only [edge,shiftZ4,axis]
    split_ifs <;> push_cast <;> constructor <;> linarith
  · have ht := lt_of_le_of_ne hv h'
    rw [Int.floor_eq_iff]
    simp only [edge,axis]
    split_ifs <;> constructor <;> linarith

end
end Aperanton.RadialProjectionOfLatticeFacesFromADualSite4D
