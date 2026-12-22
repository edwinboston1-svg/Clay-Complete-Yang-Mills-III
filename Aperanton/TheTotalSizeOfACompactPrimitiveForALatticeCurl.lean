/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteCurlTestsOnTheIntegerLattice4D

/-!
# Sum of the absolute coefficients of a compact lattice primitive

For a curl F on the inside links of a box of radius t, produce a
primitive on exactly those links with sum of absolute coefficients
at most 132 times the cube of 2t+3 times the norm of F.

Integrate along coordinate zero. The total of the line sums costs
one length. On the final hyperplane the line sum in direction zero
is paid only once, leaving room to sum in a transverse direction
there. On the other exposed sides a single exterior difference
controls the trace. Both operations therefore cost only one length
against the sum of the absolute values of F.
-/

namespace Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TheExteriorOfAFourDimensionalLinkBox
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4
variable {s t : ℕ} {x : Z} {A : Pot} {F : Forms}

/-! ## Line sums and their total on one section -/

def interval (s : ℕ) := Finset.Icc (-(s:ℤ)) (s:ℤ)

def spanLength (s : ℕ) := 2 * (s : ℝ) + 1

def throughLine (s : ℕ) (i : I) (f : Z → ℝ) (x : Z) :=
  ∑ a ∈ interval s, f (Function.update x i a)

theorem line_nonnegative (s : ℕ) (i : I) {f : Z → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Z) :
    0 ≤ throughLine s i f x := Finset.sum_nonneg (fun _ _ ↦ hf _)

theorem updated {a : ℤ} (hx : x ∈ boxZ4 s) (i : I) (ha : a ∈ interval s) :
    Function.update x i a ∈ boxZ4 s := by
  rw [boxZ4,Fintype.mem_piFinset] at hx ⊢
  intro j
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    exact ha
  rw [Function.update_of_ne e]
  exact hx j

theorem line_same (s : ℕ) (i : I) (f : Z → ℝ) (x : Z) (a : ℤ) :
    throughLine s i f (Function.update x i a) = throughLine s i f x := by
  simp [throughLine]

theorem section_sum (s : ℕ) (i : I) (f : Z → ℝ) {b : ℤ} (hb : b ∈ interval s) :
    ∑ x ∈ (boxZ4 s).filter (fun x ↦ x i = b), throughLine s i f x = ∑ x ∈ boxZ4 s, f x := by
  let P := (boxZ4 s).filter (fun x ↦ x i = b)
  let E : Z × ℤ → Z := fun q ↦ Function.update q.1 i q.2
  let D : Z → Z × ℤ := fun y ↦ (Function.update y i b,y i)
  have hD (q : Z × ℤ) (hq : q ∈ P ×ˢ interval s) : D (E q) = q := by
    obtain ⟨x,a⟩ := q
    have h : x i = b := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    simp [D,E,←h]
  unfold throughLine
  trans ∑ q ∈ P ×ˢ interval s, f (E q)
  · rw [Finset.sum_product]
  refine Finset.sum_bij (fun q _ ↦ E q)
    (fun q hq ↦ updated (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).1 i
      (Finset.mem_product.mp hq).2) ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq q' hq' eq
    exact (hD q hq).symm.trans ((congrArg D eq).trans (hD q' hq'))
  intro y hy
  have hi : y i ∈ interval s := (Fintype.mem_piFinset.mp hy) i
  refine ⟨D y,Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨updated hy i hb,Function.update_self ..⟩,hi⟩,?_⟩
  simp [D,E]

theorem line_total (s : ℕ) (i : I) (f : Z → ℝ) :
    ∑ x ∈ boxZ4 s, throughLine s i f x = spanLength s * ∑ x ∈ boxZ4 s, f x := by
  have h : (∑ b ∈ interval s,
      ∑ x ∈ (boxZ4 s).filter (fun x ↦ x i = b), throughLine s i f x) =
      ∑ x ∈ boxZ4 s, throughLine s i f x := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y hy ↦ by
      have hi : y i ∈ interval s := (Fintype.mem_piFinset.mp hy) i
      simp [hi]
  rw [←h,Finset.sum_congr rfl (fun b hb ↦ section_sum s i f hb),
    Finset.sum_const,nsmul_eq_mul]
  have hc : ((interval s).card : ℝ) = spanLength s := by
    rw [interval,Int.card_Icc,spanLength]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [hc]

theorem line_comm (s : ℕ) (f : Z → ℝ) (x : Z) :
    throughLine s 1 (throughLine s 0 f) x = throughLine s 0 (throughLine s 1 f) x := by
  unfold throughLine
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Function.update_comm (by decide : (1 : I) ≠ 0)]

/-! ## Take one sum in the axial direction -/

theorem integrate_line (s : ℕ) (i : I) (u g : Z → ℝ) (x : Z)
    (hx : x ∈ boxZ4 s) (hn : ∀ y, 0 ≤ g y)
    (hl : u (Function.update x i (-(s : ℤ))) = 0)
    (hd : ∀ a ∈ interval s, |fwdDiffZ4 i u (Function.update x i a)| ≤
      g (Function.update x i a)) :
    |u x| ≤ throughLine s i g x := by
  let n := (x i + s).toNat
  let a (p : ℕ) := (p : ℤ) - s
  let y (p : ℕ) := Function.update x i (a p)
  have hu := coord ((mem_boxZ4_iff _ _).mp hx) i
  have h₀ : u (y 0) = 0 := by simpa [y,a] using hl
  have h₁ : y n = x := by
    have e : a n = x i := by unfold a n; omega
    unfold y
    rw [e,Function.update_eq_self]
  have h₂ (p : ℕ) : y (p+1) = shiftZ4 (y p) i := by
    funext j
    by_cases h : j = i
    · subst j; simp [y,a,shiftZ4]; ring
    simp [y,shiftZ4,h]
  have hr (p : ℕ) (hp : p ∈ Finset.range n) : a p ∈ interval s := by
    rw [Finset.mem_range] at hp
    rw [interval,Finset.mem_Icc]
    unfold n at hp
    unfold a
    omega
  have he : (∑ p ∈ Finset.range n, fwdDiffZ4 i u (y p)) = u x := by
    have h := Finset.sum_range_sub (fun p ↦ u (y p)) n
    rw [h₀,h₁,sub_zero] at h
    refine (Finset.sum_congr rfl ?_).trans h
    intro p _
    rw [h₂]
    rfl
  rw [←he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun p hp ↦ hd (a p) (hr p hp))).trans ?_)
  have hi : Function.Injective a := by intro p q h; unfold a at h; omega
  have hs : (Finset.range n).image a ⊆ interval s := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    exact hr p hp
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b ↦ g (Function.update x i b))
    hs (fun _ _ _ ↦ hn _)
  rw [Finset.sum_image hi.injOn] at h
  exact h

def sizeAt (F : Forms) (x : Z) := ∑ p : Plane, |F (x,p)|

def first (s : ℕ) (F : Forms) := throughLine s 0 (sizeAt F)

theorem sizeAt_nn (F : Forms) (x : Z) : 0 ≤ sizeAt F x :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

theorem first_nn (s : ℕ) (F : Forms) (x : Z) : 0 ≤ first s F x :=
  line_nonnegative _ _ (sizeAt_nn F) x

theorem val_le (F : Forms) (x : Z) (i : I) : |val F 0 i x| ≤ sizeAt F x := by
  by_cases h : i = 0
  · subst i
    simpa [val,blade] using sizeAt_nn F x
  let p : Plane := ⟨(0,i),lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h)⟩
  have h₁ : val F 0 i x = F (x,p) := val_plane F p x
  rw [h₁]
  exact Finset.single_le_sum (f := fun p ↦ |F (x,p)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ _)

theorem fixed_le (hs : t < s) (ha : Supported t A) (hf : Represents A F)
    (hx : x ∈ boxZ4 s) (i : I) : |fixed s A x i| ≤ first s F x := by
  apply integrate_line s 0 (fun y ↦ fixed s A y i) _ x hx (sizeAt_nn F)
  · exact fixed_low hs ha (Function.update_self ..) i
  intro a h
  have h₀ : -(s:ℤ) ≤ Function.update x 0 a 0 := by
    rw [Function.update_self]
    exact (Finset.mem_Icc.mp h).1
  rw [fwdDiffZ4,fixed_step hf h₀ i]
  exact val_le F _ i

/-! ## Boundary values -/

theorem zero_outside (ha : Supported t A) {i : I} (hi : i ≠ 0)
    (hx : t < (x i).natAbs) (s : ℕ) : along s A x = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ha _ (outside_of (i := i) ?_) _
  rwa [Function.update_of_ne hi]

theorem top (ha : Supported t A) (hf : Represents A F) (hx : x ∈ boxZ4 (t + 1))
    (he : x 0 = ((t + 1 : ℕ) : ℤ)) :
    |along (t + 1) A x| ≤ throughLine (t + 1) 1 (first (t + 1) F) x := by
  have hs : t < t + 1 := by omega
  apply integrate_line _ 1 (along (t + 1) A) _ x hx (first_nn _ _)
  · apply zero_outside ha (by decide : (1 : I) ≠ 0)
    rw [Function.update_self]
    omega
  intro a h
  let y := Function.update x 1 a
  have ho : t < infNormZ4 y := by
    apply outside_of (i := 0)
    rw [show y 0 = x 0 from rfl,he]
    omega
  have hr := fixed_le hs ha hf (updated hx 1 h) 1
  rw [fixed,replace,ha _ ho 1,zero_sub,abs_neg] at hr
  exact hr

theorem side_site {i : I} (hx : x ∈ boxZ4 (t + 1)) (he : x i = -(t : ℤ)) :
    unshiftZ4 x i ∈ boxZ4 (t + 1) := by
  rw [mem_boxZ4_iff] at hx ⊢
  refine by_coord fun j ↦ ?_
  by_cases e : j = i
  · subst j
    simp only [unshiftZ4,he]
    omega
  simpa only [unshiftZ4,ite_eq_right e,sub_zero] using coord hx j

theorem side (ha : Supported t A) (hf : Represents A F) (hx : x ∈ boxZ4 (t + 1))
    {i : I} (hi : i ≠ 0) (he : x i = -(t : ℤ)) :
    |along (t + 1) A x| ≤ first (t + 1) F (unshiftZ4 x i) := by
  have hy : t < (unshiftZ4 x i i).natAbs := by simp [unshiftZ4,he]; omega
  have hr := fixed_le (Nat.lt_succ_self t) ha hf (side_site hx he) i
  rw [fixed,replace,ha _ (outside_of hy) i,zero_sub,abs_neg,fwdDiffZ4,shiftZ4_unshiftZ4,
    zero_outside ha hi hy,sub_zero] at hr
  exact hr

def traceCost (t : ℕ) (A : Pot) (x : Z) := |along (t + 1) A x - trimmed t (t + 1) A x|

def endCost (t : ℕ) (F : Forms) (x : Z) :=
  if x 0 = ((t + 1 : ℕ) : ℤ) then throughLine (t + 1) 1 (first (t + 1) F) x else 0

def sideCost (t : ℕ) (F : Forms) (i : I) (x : Z) :=
  if x i = -(t : ℤ) then first (t + 1) F (unshiftZ4 x i) else 0

theorem trace_le (ha : Supported t A) (hf : Represents A F) (hx : x ∈ boxZ4 (t + 1)) :
    traceCost t A x ≤ endCost t F x + ∑ i : I, sideCost t F i x := by
  classical
  have hs (i : I) : 0 ≤ sideCost t F i x := by
    unfold sideCost
    split
    · exact first_nn ..
    exact le_rfl
  have ht : 0 ≤ endCost t F x := by
    unfold endCost
    split
    · exact line_nonnegative _ _ (first_nn _ _) _
    exact le_rfl
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hs i)
  unfold traceCost trimmed
  split
  next h =>
    rw [sub_zero]
    obtain ⟨i,hi⟩ := h
    by_cases he : i = 0
    · subst i
      have h₀ := coord ((mem_boxZ4_iff _ _).mp hx) 0
      by_cases e : x 0 = ((t + 1 : ℕ) : ℤ)
      · exact (top ha hf hx e).trans ((show throughLine (t + 1) 1 (first (t + 1) F) x ≤
          endCost t F x by simp [endCost,e]).trans (le_add_of_nonneg_right hn))
      have hzero : along (t + 1) A x = 0 := by
        refine Finset.sum_eq_zero fun a hab ↦ ha _ (outside_of (i := 0) ?_) _
        rw [Function.update_self]
        rw [Finset.mem_Ico] at hab
        omega
      rw [hzero,abs_zero]
      exact add_nonneg ht hn
    by_cases e : x i = -(t : ℤ)
    · refine (side ha hf hx he e).trans ?_
      have hu := Finset.single_le_sum (f := fun j ↦ sideCost t F j x)
        (fun j _ ↦ hs j) (Finset.mem_univ i)
      rw [show sideCost t F i x = first (t + 1) F (unshiftZ4 x i) by simp [sideCost,e]] at hu
      exact hu.trans (le_add_of_nonneg_left ht)
    rw [zero_outside ha he (by omega),abs_zero]
    exact add_nonneg ht hn
  rw [sub_self,abs_zero]
  exact add_nonneg ht hn

/-! ## Total boundary cost -/

theorem end_total (t : ℕ) (F : Forms) :
    ∑ x ∈ boxZ4 (t+1), endCost t F x = spanLength (t+1) * ∑ x ∈ boxZ4 (t+1), sizeAt F x := by
  have hh : ((t+1 : ℕ) : ℤ) ∈ interval (t+1) := by rw [interval,Finset.mem_Icc]; omega
  simp only [endCost,first,line_comm]
  rw [←Finset.sum_filter,section_sum _ _ _ hh,line_total]

theorem side_total (t : ℕ) (F : Forms) (i : I) :
    ∑ x ∈ boxZ4 (t+1), sideCost t F i x ≤ spanLength (t+1) * ∑ x ∈ boxZ4 (t+1), sizeAt F x := by
  let D := (boxZ4 (t+1)).filter (fun x ↦ x i = -(t:ℤ))
  let E (x : Z) := unshiftZ4 x i
  have hi : Function.Injective E :=
    Function.LeftInverse.injective (g := fun x ↦ shiftZ4 x i) (fun x ↦ shiftZ4_unshiftZ4 x i)
  have he : D.image E ⊆ boxZ4 (t+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact side_site (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := first (t+1) F) he
    (fun x _ _ ↦ first_nn _ _ x)
  rw [Finset.sum_image hi.injOn] at h
  unfold sideCost
  rw [←Finset.sum_filter,←line_total (t+1) 0]
  exact h

def total (s : ℕ) (F : Forms) := spanLength s * ∑ x ∈ boxZ4 s, sizeAt F x

theorem trace_total (ha : Supported t A) (hf : Represents A F) :
    ∑ x ∈ boxZ4 (t+1), traceCost t A x ≤ 5 * total (t+1) F := by
  refine (Finset.sum_le_sum (fun x hx ↦ trace_le ha hf hx)).trans ?_
  rw [Finset.sum_add_distrib,end_total,Finset.sum_comm]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ side_total t F i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  unfold total
  linarith only [h]

theorem moved_total (t : ℕ) (i : I) {u : Z → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ∑ x ∈ boxZ4 t, u (shiftZ4 x i) ≤ ∑ x ∈ boxZ4 (t+1), u x := by
  let E (x : Z) := shiftZ4 x i
  have hi : Function.Injective E :=
    Function.LeftInverse.injective (g := fun x ↦ unshiftZ4 x i) (fun x ↦ unshiftZ4_shiftZ4 x i)
  have he : (boxZ4 t).image E ⊆ boxZ4 (t+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [mem_boxZ4_iff] at hx ⊢
    exact (infNormZ4_shift_le x i).1.trans (Nat.succ_le_succ hx)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := u) he (fun x _ _ ↦ hu x)
  rw [Finset.sum_image hi.injOn] at h
  exact h

theorem same_total (t : ℕ) {u : Z → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ∑ x ∈ boxZ4 t, u x ≤ ∑ x ∈ boxZ4 (t+1), u x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ ↦ hu x)
  intro x hx
  rw [mem_boxZ4_iff] at hx ⊢
  exact Nat.le_succ_of_le hx

theorem local_point (ha : Supported t A) (hf : Represents A F)
    (hx : x ∈ boxZ4 t) (i : I) :
    |localPotential t (t+1) A x i| ≤ first (t+1) F x +
      (traceCost t A (shiftZ4 x i) + traceCost t A x) := by
  let g (y : Z) := along (t+1) A y - trimmed t (t+1) A y
  have e : localPotential t (t+1) A x i = fixed (t+1) A x i + (g (shiftZ4 x i) - g x) := by
    unfold localPotential fixed replace fwdDiffZ4 g
    ring
  have h : x ∈ boxZ4 (t+1) := by rw [mem_boxZ4_iff] at hx ⊢; exact Nat.le_succ_of_le hx
  rw [e]
  exact (abs_add_le _ _).trans
    (add_le_add (fixed_le (Nat.lt_succ_self t) ha hf h i) (abs_sub _ _))

theorem axis_total (ha : Supported t A) (hf : Represents A F) (i : I) :
    ∑ x ∈ boxZ4 t, |localPotential t (t+1) A x i| ≤ 11 * total (t+1) F := by
  have h := Finset.sum_le_sum (s := boxZ4 t) fun _ hx ↦ local_point ha hf hx i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  have h₁ := (same_total t (first_nn (t+1) F)).trans_eq (line_total _ _ _)
  have hn : ∀ x, 0 ≤ traceCost t A x := fun _ ↦ abs_nonneg _
  have h₂ := (moved_total t i hn).trans (trace_total ha hf)
  have h₃ := (same_total t hn).trans (trace_total ha hf)
  change _ ≤ total (t+1) F at h₁
  linarith only [h,h₁,h₂,h₃]

theorem compact_sum (ha : Supported t A) (hf : Represents A F) :
    ∑ e ∈ edges t, |localPotential t (t+1) A e.1 e.2| ≤ 44 * total (t+1) F := by
  rw [edges,Finset.sum_product,Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ ↦ axis_total ha hf i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem total_bound (s : ℕ) (F : Forms) : total s F ≤ 3 * spanLength s ^ 3 * ‖F‖ := by
  have hs : 0 ≤ spanLength s := by unfold spanLength; positivity
  have h := Finset.sum_mul_sq_le_sq_mul_sq (faces s) (fun _ ↦ (1:ℝ)) (fun p ↦ |F p|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have hc : ((faces s).card : ℝ) = spanLength s ^ 4 * 6 := by
    rw [faces_count,spanLength]
    push_cast
    rfl
  have hb : (∑ p ∈ faces s, |F p|) ≤ 3 * spanLength s ^ 2 * ‖F‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (h.trans (mul_le_mul_of_nonneg_left (sq_sum_le s F) (Nat.cast_nonneg _))).trans ?_
    rw [hc]
    linarith only [show 0 ≤ spanLength s ^ 4 * ‖F‖ ^ 2 by positivity]
  rw [faces,Finset.sum_product] at hb
  refine (mul_le_mul_of_nonneg_left hb hs).trans_eq ?_
  ring

def massBound (t : ℕ) := 132 * spanLength (t+1) ^ 3

theorem massBound_nn (t : ℕ) : 0 ≤ massBound t := by unfold massBound spanLength; positivity

theorem summable_primitive (hF : F ∈ insideSpace t) :
    ∃ A : Pot, Supported t A ∧ Represents A F ∧
      ∑ e ∈ edges t, |A e.1 e.2| ≤ massBound t * ‖F‖ := by
  obtain ⟨A,ha,h⟩ := from_span hF
  refine ⟨localPotential t (t+1) A,local_support _ _ ha,?_,?_⟩
  · unfold Represents localPotential
    rw [replace_curl]
    exact h
  refine (compact_sum ha h).trans
    ((mul_le_mul_of_nonneg_left (total_bound (t+1) F) (by norm_num : (0 : ℝ) ≤ 44)).trans_eq ?_)
  unfold massBound
  ring

theorem sum_combination (hF : F ∈ insideSpace t) :
    ∃ A : Pot, (∑ e ∈ edges t, |A e.1 e.2|) ≤ massBound t * ‖F‖ ∧
      F = ∑ e ∈ edges t, A e.1 e.2 • column e.1 e.2 := by
  obtain ⟨A,ha,h,hb⟩ := summable_primitive hF
  exact ⟨A,hb,(curl_eq ha h).symm⟩

end
end Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl
