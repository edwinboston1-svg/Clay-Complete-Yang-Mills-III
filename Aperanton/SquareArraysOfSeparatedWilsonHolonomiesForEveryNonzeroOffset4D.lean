/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
import Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D

/-!
# Simultaneous control of translated face pairs on a periodic Wilson box

Fix a nonzero displacement and choose a coordinate detecting it.
In a square orthogonal to that coordinate, compare each face to
its translate. Keep the second direction of each face transverse
to the square. Its first link then occurs in none of the other
faces under test, even if the square fills out both periods.

A single continuous function dominates the event of a failure in
any such square for any nonzero displacement. Its expectation is
at most the squared number of sites times exp(-side²/156). The
estimate holds at every nonnegative coupling.
-/

namespace Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)

structure Axes where
  a : Fin 4
  b : Fin 4
  c : Fin 4
  r : Fin 4
  ab : a < b
  ac : a ≠ c
  cb : c ≠ b
  ra : r ≠ a
  rb : r ≠ b
  rc : r ≠ c

theorem axes_of (i : Fin 4) : ∃ A : Axes, A.r = i := by
  fin_cases i
  · exact ⟨⟨1,2,3,0,by decide,by decide,by decide,by decide,by decide,by decide⟩,rfl⟩
  · exact ⟨⟨0,2,3,1,by decide,by decide,by decide,by decide,by decide,by decide⟩,rfl⟩
  · exact ⟨⟨0,1,3,2,by decide,by decide,by decide,by decide,by decide,by decide⟩,rfl⟩
  · exact ⟨⟨0,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩,rfl⟩

abbrev Shift (N : Fin 4 → ℕ) := {d : Site4D N // d ≠ 0}

theorem axes_exist (d : Shift N) : ∃ A : Axes, d.val A.r ≠ 0 := by
  by_contra! h
  apply d.property
  funext i
  obtain ⟨A,rfl⟩ := axes_of i
  exact h A

def axes (d : Shift N) : Axes := (axes_exist d).choose

theorem detects (d : Shift N) : d.val (axes d).r ≠ 0 := (axes_exist d).choose_spec

abbrev Cell := ℕ × ℕ

def grid (k : ℕ) := range k ×ˢ range k

theorem grid_card (k : ℕ) : (grid k).card = k ^ 2 := by simp [grid,sq]

def atCell (A : Axes) (x : Λ) (i : Cell) : Λ :=
  x + i.1 • unitStep A.a + i.2 • unitStep A.c

def face (A : Axes) (x : Λ) : Plaquette4D N := (x,⟨(A.a,A.b),A.ab⟩)

def first (A : Axes) (x : Λ) (i : Cell) := face A (atCell A x i)

def second (A : Axes) (x d : Λ) (i : Cell) := face A (atCell A x i + d)

theorem at_a (A : Axes) (x : Λ) (i : Cell) :
    atCell A x i A.a = x A.a + (i.1 : ZMod (N A.a)) := by
  simp [atCell,unit_val,A.ac,nsmul_eq_mul]

theorem at_c (A : Axes) (x : Λ) (i : Cell) :
    atCell A x i A.c = x A.c + (i.2 : ZMod (N A.c)) := by
  simp [atCell,unit_val,A.ac.symm,nsmul_eq_mul]

theorem at_r (A : Axes) (x : Λ) (i : Cell) : atCell A x i A.r = x A.r := by
  simp [atCell,unit_val,A.ra,A.rc]

variable [∀ i, NeZero (N i)]

theorem incident {A : Axes} {x y : Λ}
    (h : face A y ∈ linkStaplePlaquettes N (pivot (face A x))) :
    ∀ i, i ≠ A.b → y i = x i := by
  have hab := A.ab.ne'
  simp only [linkStaplePlaquettes,mem_filter,mem_univ,true_and,face,pivot,Prod.mk.injEq,
    hab,and_false,or_false,false_or,and_true] at h
  intro i hi
  rcases h with h|h
  · exact congrFun h i
  · simpa only [shiftSite4D,Function.update_of_ne hi] using congrFun h i

theorem nat_eq {n k i j : ℕ} [NeZero n] (hkn : k ≤ n) (hi : i < k) (hj : j < k)
    (he : (i : ZMod n) = (j : ZMod n)) : i = j := by
  have h := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (hi.trans_le hkn),ZMod.val_natCast_of_lt (hj.trans_le hkn)] at h
theorem exclusive_grid {k : ℕ} (hk : ∀ i, k ≤ N i)
    (A : Axes) (x d : Λ) (hd : d A.r ≠ 0) :
    Exclusive (grid k) (first A x) (second A x d) := by
  intro i hi j hj
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_product.mp hj
  constructor
  · intro h
    have he := incident h A.r A.rb
    rw [Pi.add_apply,at_r,at_r] at he
    exact hd (add_eq_left.mp he)
  · intro hij h
    apply hij
    have ha := incident h A.a A.ab.ne
    have hc := incident h A.c A.cb
    rw [at_a,at_a] at ha
    rw [at_c,at_c] at hc
    exact Prod.ext (nat_eq (hk _) (mem_range.mp hi₁) (mem_range.mp hj₁)
      (add_left_cancel ha.symm)) (nat_eq (hk _) (mem_range.mp hi₂) (mem_range.mp hj₂)
        (add_left_cancel hc.symm))

def compareAt (d : Shift N) (x : Λ) (k : ℕ) (t : ℝ) :=
  payment (grid k) (first (axes d) x) (second (axes d) x d.val) t

omit [∀ i, NeZero (N i)] in
theorem compare_cont (d : Shift N) (x : Λ) (k : ℕ) (t : ℝ) :
    Continuous (compareAt d x k t) := payment_cont _ _ _ _

omit [∀ i, NeZero (N i)] in
theorem compare_nn (d : Shift N) (x : Λ) (k : ℕ) (t : ℝ) (U : Ω) :
    0 ≤ compareAt d x k t U := payment_nonneg _ _ _ _ _

theorem one_square (hN : ∀ i, 2 ≤ N i) {k : ℕ} (hk : ∀ i, k ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) (d : Shift N) (x : Λ) :
    E t N (compareAt d x k t) ≤ Real.exp (-((k : ℝ) ^ 2) / 156) := by
  have h := payment_le hN (exclusive_grid hk (axes d) x d.val (detects d)) ht
  rw [grid_card,Nat.cast_pow] at h
  exact h
def bill (k : ℕ) (t : ℝ) (U : Ω) := ∑ d : Shift N, ∑ x : Λ, compareAt d x k t U

theorem bill_cont (k : ℕ) (t : ℝ) : Continuous (bill (N := N) k t) :=
  continuous_finsetSum _ fun d _ ↦ continuous_finsetSum _ fun x _ ↦ compare_cont d x k t

theorem bill_nn (k : ℕ) (t : ℝ) (U : Ω) : 0 ≤ bill k t U :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ compare_nn _ _ _ _ _

theorem one_le_bill (k : ℕ) (t : ℝ) (U : Ω) (d : Shift N) (x : Λ) :
    compareAt d x k t U ≤ bill k t U := by
  refine le_trans (single_le_sum (f := fun y ↦ compareAt d y k t U)
    (fun _ _ ↦ compare_nn _ _ _ _ _) (mem_univ x)) ?_
  exact single_le_sum (f := fun e ↦ ∑ y, compareAt e y k t U)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ compare_nn _ _ _ _ _) (mem_univ d)

theorem bill_le (hN : ∀ i, 2 ≤ N i) {k : ℕ} (hk : ∀ i, k ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) :
    E t N (bill k t) ≤ (Fintype.card Λ : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2) / 156) := by
  let F (d : Shift N) (U : Ω) := ∑ x, compareAt d x k t U
  have hc (d : Shift N) : Continuous (F d) :=
    continuous_finsetSum _ fun x _ ↦ compare_cont d x k t
  have hd (d : Shift N) :
      E t N (F d) ≤ (Fintype.card Λ : ℝ) * Real.exp (-((k : ℝ) ^ 2) / 156) := by
    unfold F
    rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ
      (fun x ↦ compareAt d x k t) (fun x _ ↦ compare_cont d x k t)]
    refine (sum_le_sum (s := univ) fun x _ ↦ one_square hN hk ht d x).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  change E t N (fun U ↦ ∑ d, F d U) ≤ _
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ F (fun d _ ↦ hc d)]
  refine (sum_le_sum (s := univ) fun d _ ↦ hd d).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sq (Fintype.card Λ : ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
def Bad (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (k : ℕ) (t : ℝ) : Set (Link4D N → G) :=
  {U | 1 ≤ bill k t U}

theorem bad_measurable (k : ℕ) (t : ℝ) : MeasurableSet (Bad N k t) :=
  measurableSet_le measurable_const (bill_cont _ _).measurable

theorem bad_cost (hN : ∀ i, 2 ≤ N i) {k : ℕ} (hk : ∀ i, k ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) :
    wilsonProb4D G χ t N (Bad N k t) ≤
      (Fintype.card Λ : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2) / 156) :=
  (wilsonProb4D_le_ymExpect4D G (continuous_charPlaq G su2FundRep) t N
    (bad_measurable k t) (bill_cont k t) (bill_nn k t) (fun _ hu ↦ hu)).trans (bill_le hN hk ht)

def localStrength (A : Axes) (d : Λ) (U : Ω) (t : ℝ) (x : Λ) :=
  strength t (plaquetteHolonomy4D U (face A x)) (plaquetteHolonomy4D U (face A (x + d)))

theorem all_squares {U : Ω} {t : ℝ} {k : ℕ} (h : U ∉ Bad N k t)
    (d : Shift N) (x : Λ) :
    (k : ℝ) ^ 2 < 156 * ∑ i ∈ grid k, localStrength (axes d) d.val U t (atCell (axes d) x i) := by
  by_contra! he
  apply h
  apply le_trans _ (one_le_bill k t U d x)
  apply payment_one
  rw [grid_card,Nat.cast_pow]
  exact he
def side (j : ℕ) := (4096*j).sqrt + 1

theorem side_pos (j : ℕ) : 0 < side j := Nat.succ_pos _

theorem side_lower (j : ℕ) : 4096 * (j : ℝ) ≤ (side j : ℝ) ^ 2 := by
  have he : 4096*j < side j ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  exact_mod_cast he.le

theorem side_upper (j : ℕ) : (side j : ℝ) ^ 2 ≤ 8192 * (j : ℝ) + 2 := by
  have hs : ((4096*j).sqrt : ℝ) ^ 2 ≤ 4096 * (j : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (4096*j)
  rw [side,Nat.cast_add,Nat.cast_one]
  nlinarith only [hs,sq_nonneg (((4096*j).sqrt : ℝ) - 1)]

theorem volume_le {j B : ℕ} (hv : ∀ i, N i ≤ 2 ^ j * B) :
    (Fintype.card Λ : ℝ) ≤ (B : ℝ) ^ 4 * Real.exp (3 * j) := by
  have hV : Fintype.card Λ ≤ (2 ^ j * B)^4 := by
    rw [Fintype.card_pi]
    simp_rw [ZMod.card]
    refine (prod_le_prod (s := univ) (fun i _ ↦ hv i)).trans ?_
    simp
  have h : (Fintype.card Λ : ℝ) ≤ ((2 : ℝ)^j * B)^4 := by exact_mod_cast hV
  refine h.trans ?_
  rw [mul_comm ((2 : ℝ)^j),mul_pow]
  gcongr
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2),← Real.exp_nat_mul,
    ← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j]
def charge (B j : ℕ) := (B : ℝ)^8 * Real.exp (j * (-20 : ℝ))

theorem summable_charge (B : ℕ) : Summable (charge B) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-20 : ℝ) < 0)).mul_left _

theorem uniform_bill (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) :
    E t N (bill (side j) t) ≤ charge B j := by
  refine (bill_le hN hk ht).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (volume_le hv) 2)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow,← pow_mul,show 4 * 2 = 8 by decide,← Real.exp_nat_mul,mul_assoc,← Real.exp_add,
    charge]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  norm_num
  linarith only [side_lower j,Nat.cast_nonneg (α := ℝ) j]

theorem uniform_bad (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) : wilsonProb4D G χ t N (Bad N (side j) t) ≤ charge B j :=
  (wilsonProb4D_le_ymExpect4D G (continuous_charPlaq G su2FundRep) t N
    (bad_measurable _ _) (bill_cont _ _) (bill_nn _ _) (fun _ hu ↦ hu)).trans
      (uniform_bill hN hk hv ht)

end
end Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
