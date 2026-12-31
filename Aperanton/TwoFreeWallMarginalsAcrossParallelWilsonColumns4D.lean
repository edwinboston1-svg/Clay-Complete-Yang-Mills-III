/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D

/-!
# Removing the direct column contribution with both endpoint walls free

At a fixed retained configuration, the two end spaces can include entire
walls, and the two end weights can each couple all components on their side.
The product over columns uses the actual integrated Wilson line kernels.
Only the line parameters must be held in common in the four evaluations.

Integrate the pointwise cross comparison to get both true marginals and
the normalizer. The final bound is on a signed pairing with the product
of its conditional means subtracted. The latter product, averaged over
the retained law, still contributes to the physical current.
-/

namespace Aperanton.TwoFreeWallMarginalsAcrossParallelWilsonColumns4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
open Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)

set_option autoImplicit false
noncomputable section
local notation "G" => SU2Group

variable {X Y : Type*} {k : ℕ}

def contact (β : ℝ) (n : ℕ) (d : Fin k → ℕ → Piece)
    (l : X → Fin k → G) (r : Y → Fin k → G) (a : X → ℝ) (b : Y → ℝ) (t : X × Y) :=
  a t.1 * b t.2 * ∏ i, line β (d i) n (l t.1 i) (r t.2 i)

variable {l : X → Fin k → G} {r : Y → Fin k → G} {a : X → ℝ} {b : Y → ℝ}

theorem contact_pos (β : ℝ) (n : ℕ) (d : Fin k → ℕ → Piece)
    (pa : ∀ x, 0 < a x) (pb : ∀ y, 0 < b y) (t : X × Y) :
    0 < contact β n d l r a b t :=
  mul_pos (mul_pos (pa _) (pb _)) (Finset.prod_pos fun i _ ↦
    (positive_line β n (d i)).2 _ _)

theorem contact_cross {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (d : Fin k → ℕ → Piece)
    (pa : ∀ x, 0 < a x) (pb : ∀ y, 0 < b y) (x u : X) (z v : Y) :
    let H := contact β n d l r a b
    H (x, z) * H (u, v) ≤ rowCost β n ^ k * (H (x, v) * H (u,z)) := by
  let K := fun i x z ↦ line β (d i) n (l x i) (r z i)
  have hp (i x z) : 0 < K i x z := (positive_line β n (d i)).2 _ _
  have hh : (∏ i, K i x z * K i u v) ≤
      ∏ i, rowCost β n * (K i x v * K i u z) :=
    Finset.prod_le_prod₀ (fun i _ ↦ (mul_pos (hp _ _ _) (hp _ _ _)).le)
      (fun i _ ↦ line_bound hβ (d i) n (l x i) (l u i) (r z i) (r v i))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hh
  have ht := mul_le_mul_of_nonneg_left hh
    (mul_pos (mul_pos (pa x) (pb z)) (mul_pos (pa u) (pb v))).le
  dsimp only [K] at ht
  dsimp only [contact]
  linarith only [ht]

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem contact_cont (β : ℝ) (n : ℕ) (d : Fin k → ℕ → Piece)
    (hl : Continuous l) (hr : Continuous r) (ha : Continuous a) (hb : Continuous b) :
    Continuous (contact β n d l r a b) := by
  refine ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).mul ?_
  exact continuous_finsetProd _ fun i _ ↦
    (positive_line β n (d i)).1.comp (((continuous_apply i).comp
      (hl.comp continuous_fst)).prodMk ((continuous_apply i).comp (hr.comp continuous_snd)))

variable [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X]
  [SecondCountableTopology Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X]
  [BorelSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def left (ν : Measure Y) (H : X × Y → ℝ) (x : X) := ∫ z, H (x,z) ∂ν
def right (μ : Measure X) (H : X × Y → ℝ) (z : Y) := ∫ x, H (x,z) ∂μ
def total (μ : Measure X) (ν : Measure Y) (H : X × Y → ℝ) := ∫ t, H t ∂μ.prod ν

variable {H : X × Y → ℝ}

theorem marginal_cross {B : ℝ} (ch : Continuous H)
    (he : ∀ x u z v, H (x, z) * H (u, v) ≤ B * (H (x, v) * H (u, z))) (x : X) (z : Y) :
    H (x, z) * total μ ν H ≤ B * (left ν H x * right μ H z) ∧
    left ν H x * right μ H z ≤ B * (H (x, z) * total μ ν H) := by
  have ct : Continuous (fun t : X × Y ↦ H (x, z) * H t) := continuous_const.mul ch
  have cs : Continuous (fun t : X × Y ↦ H (t.1,z) * H (x,t.2)) :=
    (ch.comp (continuous_fst.prodMk continuous_const)).mul
      (ch.comp (continuous_const.prodMk continuous_snd))
  have h₁ : (∫ t, H (x, z) * H t ∂μ.prod ν) = H (x, z) * total μ ν H :=
    integral_const_mul _ _
  have h₂ : (∫ t : X × Y, H (t.1,z) * H (x,t.2) ∂μ.prod ν) =
      left ν H x * right μ H z :=
    (integral_prod_mul (fun u ↦ H (u,z)) (fun v ↦ H (x,v))).trans (mul_comm _ _)
  rw [← h₁, ← h₂, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono (intC ct) (intC (continuous_const.mul cs)) fun t ↦ ?_
    simpa only [mul_comm (H (x,t.2))] using he x t.1 z t.2
  · refine integral_mono (intC cs) (intC (continuous_const.mul ct)) fun t ↦ ?_
    simpa only [mul_comm (H (t.1,t.2))] using he t.1 x z t.2

theorem abs_defect {B : ℝ} (ch : Continuous H) (hp : ∀ t, 0 < H t) (hb : 1 ≤ B)
    (he : ∀ x u z v, H (x, z) * H (u, v) ≤ B * (H (x, v) * H (u, z))) (x : X) (z : Y) :
    |H (x, z) * total μ ν H - left ν H x * right μ H z| ≤
      (B-1) * (left ν H x * right μ H z) := by
  obtain ⟨h₁,h₂⟩ := marginal_cross μ ν ch he x z
  rw [abs_le]
  constructor
  · rcases le_total (left ν H x * right μ H z) (H (x, z) * total μ ν H) with hu|hu
    · have hn : 0 ≤ left ν H x * right μ H z :=
        mul_nonneg (integral_nonneg fun y ↦ (hp (x,y)).le)
          (integral_nonneg fun y ↦ (hp (y,z)).le)
      linarith only [hu, mul_nonneg (sub_nonneg.mpr hb) hn]
    linarith only [h₂, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb)]
  linarith only [h₁]

/-- The conditional signed correlation after both marginal predictions.
The two full moments use one joint denominator, and their product
uses its square. -/
def defect (μ : Measure X) (ν : Measure Y) (H : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  (∫ t, H t * (f t.1 * g t.2) ∂μ.prod ν) / total μ ν H -
  ((∫ x, left ν H x * f x ∂μ) / total μ ν H) *
  ((∫ z, right μ H z * g z ∂ν) / total μ ν H)

theorem signed_pair {B : ℝ} (ch : Continuous H) (hp : ∀ t, 0 < H t) (hb : 1 ≤ B)
    (he : ∀ x u z v, H (x, z) * H (u, v) ≤ B * (H (x, v) * H (u, z)))
    {f : X → ℝ} {g : Y → ℝ} (cf : Continuous f) (cg : Continuous g) :
    |defect μ ν H f g| ≤ (B-1) *
      (((∫ x, left ν H x * |f x| ∂μ) / total μ ν H) *
       ((∫ z, right μ H z * |g z| ∂ν) / total μ ν H)) := by
  let Z := total μ ν H
  have hz : 0 < Z := den_pos (μ.prod ν) ch hp
  have cl : Continuous (left ν H) :=
    continuous_integral_compact ν (fun x y ↦ H (x,y)) ch
  have cr : Continuous (right μ H) :=
    continuous_integral_compact μ (fun y x ↦ H (x,y)) (ch.comp continuous_swap)
  let W := fun t : X × Y ↦ H t * (f t.1 * g t.2)
  let P := fun t : X × Y ↦ (left ν H t.1 * f t.1) * (right μ H t.2 * g t.2)
  let Q := fun t : X × Y ↦ (left ν H t.1 * |f t.1|) * (right μ H t.2 * |g t.2|)
  have cw : Continuous W := ch.mul ((cf.comp continuous_fst).mul (cg.comp continuous_snd))
  have cp : Continuous P :=
    ((cl.mul cf).comp continuous_fst).mul ((cr.mul cg).comp continuous_snd)
  have cq : Continuous Q :=
    ((cl.mul cf.abs).comp continuous_fst).mul ((cr.mul cg.abs).comp continuous_snd)
  have hm (t : X × Y) : |W t * Z - P t| ≤ (B-1) * Q t := by
    have hn := mul_le_mul_of_nonneg_right (abs_defect μ ν ch hp hb he t.1 t.2)
      (abs_nonneg (f t.1 * g t.2))
    rw [← abs_mul, abs_mul (f t.1)] at hn
    have hw : W t * Z - P t =
        (H (t.1,t.2) * total μ ν H - left ν H t.1 * right μ H t.2) * (f t.1 * g t.2) := by
      unfold W Z P
      ring
    rw [hw]
    exact hn.trans_eq (by unfold Q; ring)
  have hh : |(∫ t, W t ∂μ.prod ν) * Z - ∫ t, P t ∂μ.prod ν| ≤
      (B-1) * ∫ t, Q t ∂μ.prod ν := by
    erw [← integral_mul_const, ← integral_sub (intC (cw.mul continuous_const)) (intC cp),
      ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono (intC (((cw.mul continuous_const).sub cp).abs))
        (intC (continuous_const.mul cq)) hm)
  have hP : (∫ t, P t ∂μ.prod ν) =
      (∫ x, left ν H x * f x ∂μ) * (∫ z, right μ H z * g z ∂ν) :=
    integral_prod_mul (fun x ↦ left ν H x * f x) (fun z ↦ right μ H z * g z)
  have hQ : (∫ t, Q t ∂μ.prod ν) =
      (∫ x, left ν H x * |f x| ∂μ) * (∫ z, right μ H z * |g z| ∂ν) :=
    integral_prod_mul (fun x ↦ left ν H x * |f x|) (fun z ↦ right μ H z * |g z|)
  have hd : defect μ ν H f g =
      ((∫ t, W t ∂μ.prod ν) * Z - ∫ t, P t ∂μ.prod ν) / Z^2 := by
    rw [hP]
    change (∫ t, W t ∂μ.prod ν) / Z - (_ / Z) * (_ / Z) = _
    field_simp
  rw [hd, abs_div, abs_of_pos (sq_pos_of_pos hz)]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  rw [hQ]
  change (_ : ℝ) / Z^2 = (B-1) * ((_ / Z) * (_ / Z))
  field_simp

/-- The true many-column bound, including fields depending on common
evidence on the retained links. No product structure within either
endpoint prior or either test is required. -/
theorem parallel {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (d : Fin k → ℕ → Piece)
    (hl : Continuous l) (hr : Continuous r) (ha : Continuous a) (hb : Continuous b)
    (pa : ∀ x, 0 < a x) (pb : ∀ y, 0 < b y)
    {f : X → ℝ} {g : Y → ℝ} (cf : Continuous f) (cg : Continuous g) :
    let J := contact β n d l r a b
    |defect μ ν J f g| ≤ cost β n k *
      (((∫ x, left ν J x * |f x| ∂μ) / total μ ν J) *
       ((∫ z, right μ J z * |g z| ∂ν) / total μ ν J)) :=
  signed_pair μ ν (contact_cont β n d hl hr ha hb) (contact_pos β n d pa pb)
    (one_le_pow₀ (rowCost_ge β n)) (contact_cross hβ n d pa pb) cf cg

/-- The exterior response at this conditioning. -/
def prediction (μ : Measure X) (ν : Measure Y) (H : X × Y → ℝ) (f : X → ℝ) :=
  (∫ x, left ν H x * f x ∂μ) / total μ ν H

theorem right_total (ch : Continuous H) {g : Y → ℝ} (cg : Continuous g) :
    total μ ν (fun t ↦ H t * g t.2) = ∫ z, right μ H z * g z ∂ν := by
  unfold total
  erw [integral_prod_symm _ (intC (ch.mul (cg.comp continuous_snd)))]
  exact integral_congr_ae (ae_of_all _ fun y ↦
    integral_mul_const (g y) (fun x ↦ H (x, y)))

theorem direct_identity (ch : Continuous H) (hp : ∀ t, 0 < H t)
    {f : X → ℝ} {g : Y → ℝ} (cf : Continuous f) (cg : Continuous g)
    (pg : ∀ z, 0 < g z) :
    let K := fun t ↦ H t * g t.2
    defect μ ν H f g = (prediction μ ν K f - prediction μ ν H f) *
      (total μ ν K / total μ ν H) := by
  intro K
  have ck : Continuous K := ch.mul (cg.comp continuous_snd)
  have pk : 0 < total μ ν K :=
    den_pos (μ.prod ν) ck (fun t ↦ mul_pos (hp t) (pg _))
  have h₁ : (∫ t, H t * (f t.1 * g t.2) ∂μ.prod ν) =
      ∫ x, left ν K x * f x ∂μ := by
    calc
      _ = ∫ t, K t * f t.1 ∂μ.prod ν := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        unfold K
        ring
      _ = _ := by
        erw [integral_prod _ (intC (ck.mul (cf.comp continuous_fst)))]
        exact integral_congr_ae (ae_of_all _ fun x ↦
          integral_mul_const (f x) (fun y ↦ K (x, y)))
  have h₂ : total μ ν K = ∫ z, right μ H z * g z ∂ν := right_total μ ν ch cg
  unfold defect prediction
  rw [h₁, ← h₂, sub_mul]
  rw [div_mul_div_comm _ (total μ ν K) (total μ ν K) (total μ ν H),
    mul_comm (total μ ν K) (total μ ν H), mul_div_mul_right _ _ pk.ne']

/-- Positivity cancels the full change of conditional partition function.
The bound has no pointwise upper or lower constant for g. -/
theorem tilt_cancel {B : ℝ} (ch : Continuous H) (hp : ∀ t, 0 < H t) (hb : 1 ≤ B)
    (he : ∀ x u z v, H (x, z) * H (u, v) ≤ B * (H (x, v) * H (u, z)))
    {f : X → ℝ} {g : Y → ℝ} (cf : Continuous f) (cg : Continuous g)
    (pg : ∀ z, 0 < g z) :
    |prediction μ ν (fun t ↦ H t * g t.2) f - prediction μ ν H f| ≤
      (B-1) * prediction μ ν H (fun x ↦ |f x|) := by
  have hh := signed_pair μ ν ch hp hb he cf cg
  have ht := direct_identity μ ν ch hp cf cg pg
  dsimp only at ht
  have hq := div_pos (show 0 < total μ ν (fun t ↦ H t * g t.2) from
    den_pos (μ.prod ν) (ch.mul (cg.comp continuous_snd)) (fun t ↦ mul_pos (hp t) (pg _)))
      (show 0 < total μ ν H from den_pos (μ.prod ν) ch hp)
  rw [ht, abs_mul, abs_of_pos hq] at hh
  simp_rw [show ∀ y, |g y| = g y from fun y ↦ abs_of_pos (pg y)] at hh
  rw [← right_total μ ν ch cg, ← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh hq

theorem prediction_le (ch : Continuous H) (hp : ∀ t, 0 < H t)
    {f : X → ℝ} {A : ℝ} (cf : Continuous f) (hf : ∀ x, |f x| ≤ A) :
    prediction μ ν H (fun x ↦ |f x|) ≤ A := by
  have cl : Continuous (left ν H) :=
    continuous_integral_compact ν (fun x y ↦ H (x,y)) ch
  have pl (x : X) : 0 < left ν H x :=
    den_pos ν (ch.comp (continuous_const.prodMk continuous_id)) (fun z ↦ hp (x,z))
  have ht : total μ ν H = ∫ x, left ν H x ∂μ := integral_prod _ (intC ch)
  rw [prediction, ht]
  exact (le_abs_self _).trans (mean_abs μ cl pl cf.abs (fun x ↦ by
    rw [abs_abs]
    exact hf x))

/-- In particular the positive inner evidence can be the full exponential
at one sign tuple. Both end priors remain present in each denominator. -/
theorem parallel_tilt {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (d : Fin k → ℕ → Piece)
    (hl : Continuous l) (hr : Continuous r) (ha : Continuous a) (hb : Continuous b)
    (pa : ∀ x, 0 < a x) (pb : ∀ y, 0 < b y)
    {f : X → ℝ} {A : ℝ} {S : Y → ℝ} (cf : Continuous f) (hf : ∀ x, |f x| ≤ A)
    (cs : Continuous S) :
    let H := contact β n d l r a b
    |prediction μ ν (fun t ↦ H t * Real.exp (S t.2)) f - prediction μ ν H f| ≤
      cost β n k * A := by
  have ch := contact_cont β n d hl hr ha hb
  have hp := contact_pos (l := l) (r := r) β n d pa pb
  exact (tilt_cancel μ ν ch hp (one_le_pow₀ (rowCost_ge β n))
    (contact_cross hβ n d pa pb) cf (Real.continuous_exp.comp cs)
    (fun z ↦ Real.exp_pos _)).trans (mul_le_mul_of_nonneg_left
      (prediction_le μ ν ch hp cf hf) (cost_nonneg β n k))

end
end Aperanton.TwoFreeWallMarginalsAcrossParallelWilsonColumns4D
