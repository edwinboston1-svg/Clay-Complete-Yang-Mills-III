/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GeneralSimpleLieParaSplit4D
import Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D

/-!
# The trace of the third channel against an inverse that keeps the colour

Namespace `Aperanton.WilsonStepControl`.

## What it proves
A matrix on the pairs (link, colour) is `ColorPreserving` when its entries between different
colours vanish. On a box with every side at least `2`:
* `para_same_color`: if every link of a plaquette `p` has `‖U - 1‖ ≤ M`, the entry of the
  third-channel matrix of `p` between two of its links at one colour `c` is at most
  `12 M ‖T c‖² ‖P_p - 1‖` in absolute value.
* `inv_color`, `free_color`: the inverse of a colour-preserving matrix is colour-preserving;
  for an orthogonal family `T` and a colour-preserving `R`, so is the inverse of the curl
  matrix of the flat field plus `R`.
* `plaq_trace_le`, `inverse_para_trace_le`: for a colour-preserving `D`,
  `|Tr (D * plaqHessPara U T p)| ≤ localTraceCost U T p D M`; and with `D` the inverse of the
  flat curl matrix plus `R`, `|Tr (D * wilsonHessMatPara U T)| ≤ ∑ q, localTraceCost U T q D (M q)`.
* `scalar_regulator_trace`: the same bound for every frame of a Lie subalgebra (root 1343),
  with `R = τ • 1` and `M q` the sum of the four `‖U - 1‖` on the links of `q`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Bound the trace against an inverse that can mix arbitrary links. The flat
transports commute in a single colour. The actual transports are compared with
these, so the trace is bounded, with no assertion that it vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Aperanton.WilsonStepControl
open scoped Matrix
open Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ParamagneticWholeField
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
noncomputable section

variable {N : Fin 4 → ℕ} {d m : ℕ}

private lemma comm_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B - B * A) ≤ 2 * frobNorm A * frobNorm B :=
  (frobNorm_sub_le _ _).trans ((add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)).trans
    (le_of_eq (by ring)))

private lemma comm_near (A B X Y : Matrix (Fin d) (Fin d) ℂ) (h : X * Y = Y * X) {t M : ℝ}
    (ht : 0 ≤ t) (hA : frobNorm A = t) (hY : frobNorm Y = t)
    (ha : frobNorm (A-X) ≤ 6*M*t) (hb : frobNorm (B-Y) ≤ 6*M*t) :
    frobNorm (A * B - B * A) ≤ 24*M*t^2 := by
  have he : A*B - B*A =
      (A*(B-Y) - (B-Y)*A) + ((A-X)*Y - Y*(A-X)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, h]
    abel
  rw [he]
  refine (frobNorm_add_le _ _).trans ((add_le_add (comm_le _ _) (comm_le _ _)).trans ?_)
  rw [hA, hY]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*t))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) ht)).trans
      (le_of_eq (by ring))

lemma sin_le (P : Matrix (Fin d) (Fin d) ℂ) : frobNorm (unitarySinPart P) ≤ frobNorm (P - 1) := by
  have he : unitarySinPart P = (1/2:ℝ) • ((P-1) - (P-1)ᴴ) := by
    unfold unitarySinPart
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_sub_sub_cancel_right]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he, frobNorm_smul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := frobNorm_sub_le (P-1) (P-1)ᴴ
  rw [frobNorm_conjTranspose] at h
  linarith

variable (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N)

private lemma frame_sign (a : Fin 4) (c : Fin m) :
    plaqFrame (fun _ ↦ 1) T p a c = T c ∨ plaqFrame (fun _ ↦ 1) T p a c = -T c := by
  fin_cases a <;> simp [plaqFrame, plaqBaseTransportedLinks]

theorem para_same_color (hN : ∀ μ, 2 ≤ N μ) (a b : Fin 4) (c : Fin m)
    {M : ℝ} (hm : 0 ≤ M) (hu : ∀ k : Fin 4, frobNorm ((U (plaqFourLinks4D p k)).1 - 1) ≤ M) :
    |plaqHessPara U T p (plaqLink p a, c) (plaqLink p b, c)| ≤
      12*M*(frobNorm (T c))^2 * frobNorm ((plaquetteHolonomy4D U p).1 - 1) := by
  let B := plaqFrame (fun _ ↦ 1) T p
  let A := plaqFrame U T p
  have hc : B a c * B b c = B b c * B a c := by
    unfold B
    rcases frame_sign T p a c with h | h <;> rcases frame_sign T p b c with g | g <;>
      simp only [h, g, Matrix.neg_mul, Matrix.mul_neg]
  have hb : frobNorm (B b c) = frobNorm (T c) := by
    unfold B
    rcases frame_sign T p b c with h | h <;> simp only [h, frobNorm_neg]
  have he := plaqBaseTransportedLinks_sub_flat_le U (fun _ ↦ T c) p hm hu
  have hcom := comm_near (A a c) (A b c) (B a c) (B b c) hc
    (frobNorm_nonneg (T c)) (he a).1 hb (he a).2 (he b).2
  have ht := frobNorm_nonneg (T c)
  have hinner := (abs_frobInner_le_frobNorm_mul (A a c * A b c - A b c * A a c)
      (unitarySinPart (plaquetteHolonomy4D U p).1)).trans
    (mul_le_mul hcom (sin_le _) (frobNorm_nonneg _) (by positivity))
  unfold plaqHessPara
  rw [Matrix.of_apply, para_entry hN, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hsign : |if a < b then (1:ℝ) else if b < a then -1 else 0| ≤ 1 := by
    split_ifs <;> norm_num
  refine (mul_le_of_le_one_left (by positivity) hsign).trans ?_
  exact (mul_le_mul_of_nonneg_left hinner (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_of_eq (by ring))

/-- There is no locality condition on the two link indices. -/
def ColorPreserving (K : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) :=
  ∀ i j, i.2 ≠ j.2 → K i j = 0

theorem inv_color [∀ μ, NeZero (N μ)] {K : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hk : ColorPreserving K) :
    ColorPreserving K⁻¹ := by
  by_cases h : IsUnit K.det
  · intro i j hij
    let D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ := Matrix.diagonal fun l ↦ if l.2 = i.2 then 1 else 0
    have e : K * D = D * K := by
      ext u v
      unfold D
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases he : u.2 = v.2
      · rw [he, mul_comm]
      · rw [hk u v he, zero_mul, mul_zero]
    have he : K⁻¹ * D = D * K⁻¹ := by
      calc K⁻¹ * D = K⁻¹ * (D * K * K⁻¹) := by rw [Matrix.mul_nonsing_inv_cancel_right K D h]
           _ = D * K⁻¹ := by rw [← e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left K D h]
    have hz := congrArg (fun M : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ ↦ M i j) he
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hij] at hz
    exact hz.symm
  · rw [Matrix.nonsing_inv_apply_not_isUnit K h]
    exact fun _ _ _ ↦ rfl

theorem free_color [∀ μ, NeZero (N μ)] (hN : ∀ μ, 2 ≤ N μ)
    (hT : ∀ a b, a ≠ b → frobInner (T a) (T b) = 0)
    {R : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hr : ColorPreserving R) :
    ColorPreserving (wilsonHessMatCurl (fun _ ↦ 1) T + R)⁻¹ := by
  apply inv_color
  rintro ⟨e,c⟩ ⟨f,b⟩ h
  rw [Matrix.add_apply, hr _ _ h, add_zero]
  unfold wilsonHessMatCurl
  rw [Matrix.of_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  unfold wilsonPlaqBilinCurl
  by_cases he : ∃ i, plaqLink q i = e
  · obtain ⟨i,rfl⟩ := he
    rw [covCurl_basis hN]
    by_cases hf : ∃ j, plaqLink q j = f
    · obtain ⟨j,rfl⟩ := hf
      rw [covCurl_basis hN]
      have hc : frobInner (T c) (T b) = 0 := hT c b h
      rcases frame_sign T q i c with hi|hi <;> rcases frame_sign T q j b with hj|hj <;>
        simp [hi, hj, frobInner_neg_left, frobInner_neg_right, hc]
    · rw [covCurl_eq_zero_of_not_link _ _ _ (fun i hi ↦ hf ⟨i,hi⟩), frobInner_zero_right]
  · rw [covCurl_eq_zero_of_not_link _ _ _ (fun i hi ↦ he ⟨i,hi⟩), frobInner_zero_left]

variable [∀ μ, NeZero (N μ)]

def localTraceCost (D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) (M : ℝ) :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin m,
    |D (plaqLink p a,c) (plaqLink p b,c)| *
    (12*M*(frobNorm (T c))^2 * frobNorm ((plaquetteHolonomy4D U p).1 - 1))

theorem plaq_trace_le (hN : ∀ μ, 2 ≤ N μ)
    {D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hd : ColorPreserving D)
    {M : ℝ} (hm : 0 ≤ M) (hu : ∀ k : Fin 4, frobNorm ((U (plaqFourLinks4D p k)).1 - 1) ≤ M) :
    |Matrix.trace (D * plaqHessPara U T p)| ≤ localTraceCost U T p D M := by
  let H := plaqHessPara U T p
  let g (e f : Link4D N) (c : Fin m) := D (e,c) (f,c) * H (f,c) (e,c)
  have he : Matrix.trace (D * H) = ∑ e, ∑ f, ∑ c, g e f c := by
    change (∑ i, ∑ j, D i j * H j i) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm (f := fun f c ↦ g e f c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · intro b _ hbc
      rw [hd (e,c) (f,b) (Ne.symm hbc), zero_mul]
    · simp
  have hi := plaqLink_injective hN p
  have hz (e f : Link4D N) (c : Fin m) (h : g e f c ≠ 0) :
      ∃ a b, plaqLink p a = f ∧ plaqLink p b = e := by
    have hn : H (f,c) (e,c) ≠ 0 := fun he ↦ h (by unfold g; rw [he, mul_zero])
    obtain ⟨a,b,_,ha,hb⟩ := exists_positions_of_ne_zero hN U T p hn
    exact ⟨a,b,ha,hb⟩
  change |Matrix.trace (D * H)| ≤ _
  rw [he, sum_links_eq_sum_positions hi _ fun e hn ↦
    Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      by_contra hg
      obtain ⟨a,b,_,hb⟩ := hz e f c hg
      exact hn b hb]
  unfold localTraceCost
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [sum_links_eq_sum_positions hi _ fun f hn ↦ Finset.sum_eq_zero fun c _ ↦ by
    by_contra hg
    obtain ⟨b,_,hb,_⟩ := hz _ f c hg
    exact hn b hb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  unfold g
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (para_same_color U T p hN b a c hm hu) (abs_nonneg _)

/-- The inverse of the flat curl plus a colour-preserving regulator can be fully
nonlocal in its link variables. Only entries on the same plaquette enter the bound. -/
theorem inverse_para_trace_le (hN : ∀ μ, 2 ≤ N μ)
    (hT : ∀ a b, a ≠ b → frobInner (T a) (T b) = 0)
    {R : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hr : ColorPreserving R)
    (M : Plaquette4D N → ℝ) (hm : ∀ q, 0 ≤ M q)
    (hu : ∀ q k, frobNorm ((U (plaqFourLinks4D q k)).1 - 1) ≤ M q) :
    let D := (wilsonHessMatCurl (fun _ ↦ 1) T + R)⁻¹
    |Matrix.trace (D * wilsonHessMatPara U T)| ≤ ∑ q, localTraceCost U T q D (M q) := by
  intro D
  have hd : ColorPreserving D := free_color T hN hT hr
  have he : wilsonHessMatPara U T = ∑ q, plaqHessPara U T q := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he, Matrix.mul_sum, Matrix.trace_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
    plaq_trace_le U T q hN hd (hm q) (hu q))


open Aperanton.GeneralSimpleLieParaSplit4D

/-- Specialization for a scalar regulator, every Lie subalgebra frame, and every field.
The local size is the sum of the four actual link deviations. -/
theorem scalar_regulator_trace (hN : ∀ μ, 2 ≤ N μ) {cR : ℝ}
    (F : LieSubalgebraFrame d m cR) (τ : ℝ) :
    let D := (wilsonHessMatCurl (N := N) (fun _ ↦ 1) F.T + τ • (1 : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ))⁻¹
    |Matrix.trace (D * wilsonHessMatPara U F.T)| ≤
      ∑ q, localTraceCost U F.T q D (∑ k : Fin 4, frobNorm ((U (plaqFourLinks4D q k)).1 - 1)) := by
  intro D
  have ht : ∀ a b, a ≠ b → frobInner (F.T a) (F.T b) = 0 := by
    intro a b h
    exact (F.orth a b).trans (ite_eq_right h)
  have hr : ColorPreserving (τ • (1 : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ)) := by
    intro i j hij
    have h : i ≠ j := fun he ↦ hij (congrArg Prod.snd he)
    simp [h]
  exact inverse_para_trace_le U F.T hN ht hr
    (fun q ↦ ∑ k : Fin 4, frobNorm ((U (plaqFourLinks4D q k)).1 - 1))
    (fun q ↦ Finset.sum_nonneg fun k _ ↦ frobNorm_nonneg _)
    (fun q k ↦ Finset.single_le_sum
      (f := fun j ↦ frobNorm ((U (plaqFourLinks4D q j)).1 - 1))
      (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_univ k))



end
end Aperanton.WilsonStepControl
