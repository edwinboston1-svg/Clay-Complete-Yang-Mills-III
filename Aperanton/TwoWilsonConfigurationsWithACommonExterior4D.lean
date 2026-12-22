/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
import Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D

/-!
# Two connections with a common exterior up to a change of frame

Use the square root of the Wilson plaquette deficit as a bi-invariant
length on SU(2). For two configurations in local frames, align the
frames at the negative corner. Exterior links now control the remaining
relative rotation on every exposed vertex. Its linear contribution to a
signed residual is a gradient. Summation by parts removes that term
exactly, leaving a quadratic error for the signed residual and a cubic
error for the sum of its three squares.
-/

namespace Aperanton.TwoWilsonConfigurationsWithACommonExterior4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Forms Face insideSpace basis_bound)
open Aperanton.TheExteriorOfAFourDimensionalLinkBox
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (Pot)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D (four_characters)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
  (coord_inv product_error)
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.Psychrotes Aperanton.Klitys

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4
local notation "G₂" => SU2Group
local notation "δ" => pairDeficit su2FundRep
local notation "χ" => charPlaq G₂ su2FundRep

variable {s t : ℕ} {E : ℝ}

/-! ## Character estimates -/

def len (x : G₂) := Real.sqrt (δ 1 x)

theorem len_nn (x : G₂) : 0 ≤ len x := Real.sqrt_nonneg _

theorem len_sq (x : G₂) : len x ^ 2 = δ 1 x := Real.sq_sqrt (pairDeficit_nonneg _ _ _)

theorem len_char (x : G₂) : len x ^ 2 = 2 - χ x := by
  rw [len_sq,pairDeficit_one_left]
  norm_num

theorem len_one : len 1 = 0 := by simp [len,pairDeficit_self]

theorem len_inv (x : G₂) : len x⁻¹ = len x := by
  unfold len
  rw [pairDeficit_one_left,pairDeficit_one_left,charPlaq_inv]

theorem len_conj (g x : G₂) : len (g * x * g⁻¹) = len x := by
  unfold len
  rw [pairDeficit_one_left,pairDeficit_one_left,charPlaq_conj]

theorem len_mul (x y : G₂) : len (x * y) ≤ len x + len y := by
  have h := four_characters su2FundRep x 1 y
  rw [one_mul,pairDeficit_comm _ x 1,← len_sq,← len_sq] at h
  have he : χ 1 = 2 := by simpa using CarrierSmallBallRate4D.charPlaq_one_dim su2FundRep
  have hh : -(χ (x * y) - χ y - (χ x - χ 1)) ≤ 2 * len x * len y :=
    le_of_sq_le_sq
      (show (-(χ (x * y) - χ y - (χ x - χ 1))) ^ 2 ≤ (2 * len x * len y) ^ 2 by
        rw [neg_sq]; exact h.trans_eq (by ring))
      (mul_nonneg (mul_nonneg (by norm_num) (len_nn _)) (len_nn _))
  apply le_of_sq_le_sq _ (add_nonneg (len_nn _) (len_nn _))
  linarith only [len_char (x * y),len_char x,len_char y,hh,he]

theorem coord_size (j : Fin 3) (x : G₂) : |coordinate j x| ≤ 2 * len x := by
  have h := Finset.single_le_sum (f := fun i ↦ coordinate i x ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [pauli_square] at h
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (len_nn _))
  rw [sq_abs,mul_pow,len_char]
  linarith only [h,sq_nonneg (2 - χ x)]

theorem coord_mul (j : Fin 3) (x y : G₂) :
    |coordinate j (x * y) - (coordinate j x + coordinate j y)| ≤ 2 * len x * len y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num) (len_nn _)) (len_nn _))
  rw [sq_abs,mul_pow,mul_pow,len_sq,len_sq]
  exact (product_error j x y).trans_eq (by ring)

theorem four_factors (j : Fin 3) {a b c d : G₂}
    (ha : len a ≤ E) (hb : len b ≤ E) (hc : len c ≤ E) (hd : len d ≤ E) :
    len (a * b * c⁻¹ * d⁻¹) ≤ 4 * E ∧
    |coordinate j (a * b * c⁻¹ * d⁻¹) -
      (coordinate j a + coordinate j b - coordinate j c - coordinate j d)| ≤ 12 * E ^ 2 := by
  have he := (len_nn _).trans ha
  have hc' : len c⁻¹ ≤ E := (len_inv _).trans_le hc
  have hd' : len d⁻¹ ≤ E := (len_inv _).trans_le hd
  have hab : len (a * b) ≤ 2 * E := by linarith only [len_mul a b,ha,hb]
  have habc : len (a * b * c⁻¹) ≤ 3 * E := by linarith only [len_mul (a * b) c⁻¹,hab,hc']
  refine ⟨by linarith only [len_mul (a * b * c⁻¹) d⁻¹,habc,hd'],?_⟩
  have h₁ := (coord_mul j a b).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2))
      hb (len_nn _) (by positivity))
  have h₂ := (coord_mul j (a * b) c⁻¹).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 2))
      hc' (len_nn _) (by positivity))
  have h₃ := (coord_mul j (a * b * c⁻¹) d⁻¹).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left habc (by norm_num : (0 : ℝ) ≤ 2))
      hd' (len_nn _) (by positivity))
  rw [coord_inv] at h₂ h₃
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

/-! ## Changes of frame on the exterior -/

abbrev Connection := SiteZ4 → Fin 4 → G₂

variable {A B : Connection} {H : SiteZ4 → G₂}

def Short (s : ℕ) (E : ℝ) (A : Connection) :=
  ∀ x, infNormZ4 x ≤ s → ∀ i, len (A x i) ≤ E

def Matches (t s : ℕ) (A B : Connection) (H : Z → G₂) :=
  H (corner s) = 1 ∧ ∀ x, infNormZ4 x ≤ s → t < infNormZ4 x → ∀ i,
    H x * B x i = A x i * H (shiftZ4 x i)

theorem step {u v a b : G₂} (h : u * b = a * v) (ha : len a ≤ E) (hb : len b ≤ E) :
    |len v - len u| ≤ 2 * E := by
  have h₁ := len_mul a⁻¹ (u * b)
  have h₂ := len_mul (a * v) b⁻¹
  rw [len_inv,h,inv_mul_cancel_left] at h₁
  rw [len_inv,← h,mul_inv_cancel_right] at h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,ha,hb,congrArg len h,len_mul u b,len_mul a v]

theorem aligned (hs : t < s) (he : 0 ≤ E) (ha : Short s E A) (hb : Short s E B)
    (hm : Matches t s A B H) {x : Z} (hx : infNormZ4 x ≤ s) (ho : exposed t x) :
    len (H x) ≤ (8 * (s : ℝ) + 1) * (2 * E) := by
  have h : increments t s (2 * E) (fun y ↦ len (H y)) :=
    fun y hy hut i _ ↦ step (hm.2 y hy hut i) (ha y hy i) (hb y hy i)
  have h' := boundary h (by positivity) hs hx ho
  rwa [hm.1,len_one,sub_zero,abs_of_nonneg (len_nn _)] at h'

def linearized (A : Connection) (j : Fin 3) : Pot := fun x i ↦ coordinate j (A x i)

def relative (A B : Connection) (j : Fin 3) : Pot := linearized A j - linearized B j

def edgeFactor (s : ℕ) := 8 * (8 * (s : ℝ) + 1)

theorem exterior_linear (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (j : Fin 3) (e : Z × I) (hx : e ∈ HarmonicProjectionOfFourDimensionalLatticeCurls.edges (s + 1))
    (ho : t < infNormZ4 e.1) :
    |relative A B j e.1 e.2 - fwdDiffZ4 e.2 (fun x ↦ -coordinate j (H x)) e.1| ≤
      edgeFactor (s + 2) * E ^ 2 := by
  obtain ⟨x,i⟩ := e
  change t < infNormZ4 x at ho
  have h : infNormZ4 x ≤ s + 1 := edge_mem.mp hx
  have h' : infNormZ4 x ≤ s + 2 := by omega
  have hy := (infNormZ4_shift_le x i).1.trans (Nat.succ_le_succ h)
  have hu := aligned hs he ha hb hm h' (exposed_left ho)
  have hv := aligned hs he ha hb hm hy (exposed_right ho i)
  have h₁ := (coord_mul j (H x) (B x i)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
      (hb x h' i) (len_nn _) (by positivity))
  have h₂ := (coord_mul j (A x i) (H (shiftZ4 x i))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (ha x h' i) (by norm_num : (0 : ℝ) ≤ 2))
      hv (len_nn _) (by positivity))
  rw [hm.2 x h' ho i] at h₁
  simp only [relative,linearized,Pi.sub_apply,fwdDiffZ4,edgeFactor]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

def hol (A : Connection) (p : Face) :=
  A p.1 p.2.1.1 * A (shiftZ4 p.1 p.2.1.1) p.2.1.2 *
    (A (shiftZ4 p.1 p.2.1.2) p.2.1.1)⁻¹ * (A p.1 p.2.1.2)⁻¹

theorem face_linear (ha : Short (s + 2) E A) (j : Fin 3)
    (p : Face) (hp : p ∈ faces s) :
    |coordinate j (hol A p)| ≤ 8 * E ∧
    |coordinate j (hol A p) -
      fieldStrengthZ4 (linearized A j) p.2.1.1 p.2.1.2 p.1| ≤ 12 * E ^ 2 := by
  obtain ⟨x,⟨⟨l,k⟩,hl⟩⟩ := p
  have hx : infNormZ4 x ≤ s := face_mem.mp hp
  have hh : infNormZ4 x ≤ s + 2 := by omega
  have hy (i) := (infNormZ4_shift_le x i).1.trans (show infNormZ4 x + 1 ≤ s + 2 by omega)
  obtain ⟨hr,hd⟩ := four_factors j (ha x hh l) (ha _ (hy l) k) (ha _ (hy k) l) (ha x hh k)
  constructor
  · exact (coord_size j _).trans ((mul_le_mul_of_nonneg_left hr
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  simp only [hol,fieldStrengthZ4,linearized,fwdDiffZ4]
  convert hd using 3
  ring

theorem face_difference (ha : Short (s + 2) E A) (hb : Short (s + 2) E B)
    (j : Fin 3) (p : Face) (hp : p ∈ faces s) :
    |(coordinate j (hol A p) - coordinate j (hol B p)) -
      fieldStrengthZ4 (relative A B j) p.2.1.1 p.2.1.2 p.1| ≤ 24 * E ^ 2 := by
  have h₁ := (face_linear ha j p hp).2
  have h₂ := (face_linear hb j p hp).2
  simp only [fieldStrengthZ4,fwdDiffZ4,relative,Pi.sub_apply] at h₁ h₂ ⊢
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

/-! ## Quadratic error in the residual and cubic error in its power -/

variable {F : Forms}

def signedSum (s : ℕ) (F : Forms) (A : Connection) (j : Fin 3) :=
  ∑ p ∈ faces s, F p * coordinate j (hol A p)

def sumPower (s : ℕ) (F : Forms) (A : Connection) :=
  ∑ j, signedSum s F A j ^ 2

def signedPrice (s : ℕ) := price s 24 (edgeFactor (s + 2))

theorem signed_size (ha : Short (s + 2) E A) (hn : ‖F‖ ≤ 1) (j : Fin 3) :
    |signedSum s F A j| ≤ ((faces s).card : ℝ) * (8 * E) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (p) (hp : p ∈ faces s) : |F p * coordinate j (hol A p)| ≤ 8 * E := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ((basis_bound p F).trans hn)
      (abs_nonneg _)).trans (by rw [one_mul]; exact (face_linear ha j p hp).1)
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem signed_difference (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (hf : InBox s F) (hn : ‖F‖ ≤ 1) (hi : F ∈ (insideSpace t)ᗮ) (j : Fin 3) :
    |signedSum s F A j - signedSum s F B j| ≤ signedPrice s * E ^ 2 := by
  have ht := exterior_test hf hn hi (fun p ↦ coordinate j (hol A p) - coordinate j (hol B p))
    (relative A B j) (fun x ↦ -coordinate j (H x))
    (show 0 ≤ edgeFactor (s + 2) * E ^ 2 by unfold edgeFactor; positivity)
    (face_difference ha hb j) (exterior_linear hs he ha hb hm j)
  simp only [mul_sub,Finset.sum_sub_distrib] at ht
  refine ht.trans_eq ?_
  unfold signedPrice price
  ring

def powerPrice (s : ℕ) := 48 * (faces s).card * signedPrice s

theorem power_difference (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (hf : InBox s F) (hn : ‖F‖ ≤ 1) (hi : F ∈ (insideSpace t)ᗮ) :
    |sumPower s F A - sumPower s F B| ≤ powerPrice s * E ^ 3 := by
  let C := ((faces s).card : ℝ) * (8 * E)
  have h (j : Fin 3) : |signedSum s F A j ^ 2 - signedSum s F B j ^ 2| ≤
      (C + C) * (signedPrice s * E ^ 2) := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans
      (add_le_add (signed_size ha hn j) (signed_size hb hn j)))
      (signed_difference hs he ha hb hm hf hn hi j) (abs_nonneg _) (by unfold C; positivity)
  rw [sumPower,sumPower,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (s := Finset.univ) (fun j _ ↦ h j)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold powerPrice C
  push_cast
  ring

end
end Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
