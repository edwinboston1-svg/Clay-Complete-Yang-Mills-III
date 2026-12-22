/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ReflectionEstimateForMovingWilsonDirections4D
import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
import Aperanton.SpanningCutSetMomentCouplingRadii4D

/-!
# Exponential moments of transported Wilson currents

The two endpoint readings on a reflected cut have a signed difference
controlled by a positive sum of the plaquette deficits along the paths.
A tangent inequality bounds the cost of that sum in the reflected
exponential moment. The paths may overlap or repeat links.

For a unit Euclidean source on a finite support S let b be the sum of
the absolute weights times their path lengths. At order k the moving
reflection estimate applies up to 16 k b² ≤ β. From k ≥ |S| the joint
plaquette estimate absorbs the entire cost of the support. Where these
ranges overlap, `su2_exponential_square` gives an absolute exponential
bound on β times the square of the current. The two side conditions on
the torus come from the joint estimate.
-/

namespace Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D
open Aperanton.LayerReflectionConfig4D Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D Aperanton.CarrierSmallBallRate4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D

set_option autoImplicit false
noncomputable section

/-! ## The displacement estimate at finite strength -/

theorem double_mean (x r : ℝ) :
    2 * Real.exp x ≤ Real.exp (x + r) + Real.exp (x - r) := by
  have h := mul_le_mul_of_nonneg_left (Real.one_le_cosh r) (Real.exp_pos x).le
  rw [Real.cosh_eq] at h
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]
  linarith only [h]

theorem split_cosh (x y r : ℝ) :
    2 * Real.cosh x ≤ Real.exp r * Real.cosh (x + y) +
      Real.exp (-r) * Real.cosh (x - y) := by
  have h₁ := double_mean x (r + y)
  have h₂ := double_mean (-x) (r - y)
  rw [show x + (r + y) = r + (x + y) by ring,show x - (r + y) = -r + (x - y) by ring,
    Real.exp_add,Real.exp_add (-r)] at h₁
  rw [show -x + (r - y) = r + -(x + y) by ring,show -x - (r - y) = -r + -(x - y) by ring,
    Real.exp_add,Real.exp_add (-r)] at h₂
  rw [Real.cosh_eq,Real.cosh_eq,Real.cosh_eq]
  linarith only [h₁,h₂]

theorem cosh_comparison (x y : ℝ) {r B : ℝ} (hr : r ≤ B) :
    2 * Real.cosh x + (Real.exp r * Real.cosh (x + y) -
      Real.exp (-r) * Real.cosh (x - y)) ≤ 2 * Real.exp B * Real.cosh (x + y) := by
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr)
    (Real.cosh_pos (x + y)).le
  linarith only [h,split_cosh x y r]

section Finite

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {J : Type*} [Fintype J] {u : X → ℝ} {b v : J → X → ℝ} {β : ℝ}

/-- The integrated bound preserves the coefficient of the exponent.
The price for the full direction is the cosh of the even part. -/
theorem exponential_form (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i))
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hβ : 0 < β) {B : ℝ}
    (hB : ∀ p, contact v p ≤ B) (t : ℝ) :
    (∫ p, base b β u p * Real.cosh (t * cross v b p.1 p.2) ∂(μ.prod μ)) ≤
      Real.exp (t ^ 2 * B / β) *
        ∫ p, base b β u p * Real.cosh (t * evenPart b v p) ∂(μ.prod μ) := by
  let W := base b β u
  let a := t / β
  let r (p : X × X) := β * a ^ 2 * contact v p
  let K := Real.exp (t ^ 2 * B / β)
  let F (p : X × X) := W p * Real.cosh (t * cross v b p.1 p.2)
  let D (p : X × X) := W p * Real.cosh (t * evenPart b v p)
  let H (p : X × X) := W p *
    (Real.exp (r p) * Real.cosh (t * evenPart b v p) -
      Real.exp (-r p) * Real.cosh (t * oddPart b v p))
  let ν := μ.prod μ
  have hw : Continuous W := continuous_base hb β hu
  have he := continuous_even hb hv
  have ho := continuous_odd hb hv
  have hc : Continuous (contact v) := kcont_featK hv
  have hr : Continuous r := continuous_const.mul hc
  have hF : Continuous F :=
    hw.mul (Real.continuous_cosh.comp (continuous_const.mul (continuous_cross hv hb)))
  have hD : Continuous D :=
    hw.mul (Real.continuous_cosh.comp (continuous_const.mul he))
  have hH : Continuous H := by unfold H; fun_prop
  have hi {g : X × X → ℝ} (h : Continuous g) : Integrable g ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : 0 ≤ ∫ p, H p ∂ν := by
    have h := moving_form μ hb hv hu hβ.le a
    rw [show β * a = t from mul_div_cancel₀ _ hβ.ne'] at h
    exact h
  have h : (∫ p, 2 * F p + H p ∂ν) ≤ ∫ p, 2 * K * D p ∂ν := by
    have ht : Integrable (fun p ↦ 2 * F p + H p) ν := ((hi hF).const_mul _).add (hi hH)
    refine integral_mono ht ((hi hD).const_mul _) fun p ↦ ?_
    have hr' : r p ≤ t ^ 2 * B / β := by
      unfold r
      apply le_trans (mul_le_mul_of_nonneg_left (hB p) (by positivity : 0 ≤ β * a ^ 2))
      unfold a
      exact le_of_eq (by field_simp)
    have h₁ := cosh_comparison (t * cross v b p.1 p.2) (t * cross v b p.2 p.1) hr'
    rw [← mul_add,← mul_sub] at h₁
    have hn' : 0 ≤ W p := mul_nonneg (mul_nonneg (hn _) (Real.exp_pos _).le) (hn _)
    dsimp only [F,H,D,K,evenPart,oddPart]
    linarith only [mul_le_mul_of_nonneg_left h₁ hn']
  rw [integral_add ((hi hF).const_mul _) (hi hH),integral_const_mul,integral_const_mul] at h
  change (∫ p, F p ∂ν) ≤ K * ∫ p, D p ∂ν
  linarith only [h,hz]

end Finite

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} {s : G → ℝ}
  {J : Type*} [Fintype J] {b : J → G → ℝ} {β : ℝ}

local notation "X" => Block G Ms m
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Link3D Ms → G)

theorem signed_character (hs : Continuous s) (hj : ∀ a g, s (a * g * a⁻¹) = s g)
    (hb : ∀ i, Continuous (b i)) (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (hβ : 0 < β) (hm : 0 < m) (w : Link3D Ms → ℝ) {P : Link3D Ms → Y → G}
    (hp : ∀ e, Continuous (P e)) (t : ℝ) :
    let A := observation (m := m) s w P
    ymExpect4D G s β N (alignedRead hm fun p ↦ Real.cosh (t * A p)) ≤
      Real.exp (t ^ 2 * (s 1 * ∑ e, w e ^ 2) / β) *
        ymExpect4D G s β N (alignedRead hm fun p ↦ Real.cosh (t * (A p + A p.swap))) := by
  intro A
  let v := direction (m := m) b w P
  have hv : ∀ i, Continuous (v i) := continuous_direction hb w hp
  have hw : Continuous (halfW (wilsonP s β) : X → ℝ) :=
    continuous_halfW (continuous_wilsonP hs β)
  have ha (p : X × X) : cross v (mirFeat b) p.1 p.2 = A p :=
    cross_eq hfeat w P p.1 p.2
  have hA : Continuous A := Continuous.congr (continuous_cross hv (continuous_mirFeat hb)) ha
  have h₁ : Continuous (fun p ↦ Real.cosh (t * A p)) :=
    Real.continuous_cosh.comp (continuous_const.mul hA)
  have h₂ : Continuous (fun p ↦ Real.cosh (t * (A p + A p.swap))) :=
    Real.continuous_cosh.comp (continuous_const.mul (hA.add (hA.comp continuous_swap)))
  have ht := exponential_form (blockHaar G Ms m) (continuous_mirFeat hb) hv hw
    (halfW_nonneg fun _ _ ↦ (Real.exp_pos _).le) hβ (contact_bound hfeat w P) t
  have he : evenPart (mirFeat b) v = fun p ↦ A p + A p.swap :=
    funext fun p ↦ congrArg₂ (· + ·) (ha p) (ha p.swap)
  rw [he] at ht
  simp_rw [ha] at ht
  unfold ymExpect4D
  rw [aligned_features hs hj (feat_inv hfeat) hfeat β hm h₁,
    aligned_features hs hj (feat_inv hfeat) hfeat β hm h₂,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (wilsonPartition4D_pos G hs β _).le

variable {d : ℕ} (R : ContUnitaryRep G d)

theorem wilson_cosh (hm : 0 < m) (hβ : 0 < β)
    (w : Link3D Ms → ℝ) {P : Link3D Ms → Y → G} (hp : ∀ e, Continuous (P e)) (t : ℝ) :
    let s := charPlaq G R
    ymExpect4D G s β N (fun U ↦ Real.cosh (t * measured s w P U)) ≤
      Real.exp (t ^ 2 * (d * ∑ e, w e ^ 2) / β) *
        ymExpect4D G s β N (fun U ↦ Real.cosh (t * mismatch s w P U)) := by
  intro s
  let A := observation (m := m) s w P
  have h (U : Ω) :
      alignedRead hm (fun p ↦ Real.cosh (t * A p)) U = Real.cosh (t * measured s w P U) ∧
      alignedRead hm (fun p ↦ Real.cosh (t * (A p + A p.swap))) U =
        Real.cosh (t * mismatch s w P U) := by
    obtain ⟨h₁,h₂⟩ := aligned_endpoints hm U
    dsimp only [alignedRead,A,observation,Prod.fst_swap,Prod.snd_swap]
    rw [h₁,h₂]
    have h₃ : layer s w P (lo U) (hi U) = measured s w P U := by
      unfold layer measured
      simp only [face_eq,mul_inv_rev,inv_inv]
    rw [h₃]
    refine ⟨rfl,congrArg (fun x ↦ Real.cosh (t * x)) ?_⟩
    unfold measured layer mismatch
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← face_eq]
    unfold s
    rw [reverse_current,reverse_current]
    ring
  rw [← funext (fun U ↦ (h U).1),← funext (fun U ↦ (h U).2),← charPlaq_one_dim R]
  exact signed_character (continuous_charPlaq G R) (charPlaq_conj G R)
    (continuous_charFeat R) (charPlaq_feat R) hβ hm w hp t

end Wilson

/-! ## A positive linear comparison for the two transports -/

section Mismatch

variable {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)]

def budget (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) :=
  ∑ e, |w e| * ((l e).length : ℝ)

def weighted (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (F : Link3D Ms → ℝ) :=
  ∑ e, |w e| * (pathCost F (l e) + ((l e).length : ℝ) * F e)

theorem budget_nn (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) : 0 ≤ budget w l :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

omit [∀ i, NeZero (Ms i)] in
theorem cost_affine {F D : Link3D Ms → ℝ} {r s : ℝ}
    (h : ∀ i, r + s * D i ≤ F i) (l : Word Ms) :
    l.length * r + s * pathCost D l ≤ pathCost F l := by
  induction l with
  | nil => simp [pathCost]
  | cons i l ih =>
    change (↑(l.length + 1) : ℝ) * r + s * (D i.1 + pathCost D l) ≤ F i.1 + pathCost F l
    push_cast
    linarith only [ih,h i.1]

theorem weighted_affine (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms)
    {F D : Link3D Ms → ℝ} {r s : ℝ} (h : ∀ i, r + s * D i ≤ F i) :
    2 * budget w l * r + s * weighted w l D ≤ weighted w l F := by
  unfold budget weighted
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h₁ := cost_affine h (l e)
  have h₂ := mul_le_mul_of_nonneg_left (h e) (Nat.cast_nonneg (α := ℝ) (l e).length)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg (w e))]

theorem tangent (x z : ℝ) : Real.exp z * (1 - z) + Real.exp z * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - z)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

theorem weighted_exp (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms)
    {D : Link3D Ms → ℝ} {z θ t : ℝ} (hθ : 0 ≤ θ) (ht : 4 * |t| * budget w l ≤ θ)
    (hz : z ≤ 2 * |t| * weighted w l D) :
    θ * Real.exp z ≤ (θ - 4 * |t| * budget w l) +
      2 * |t| * weighted w l (fun e ↦ Real.exp (θ * D e)) := by
  have h : ∀ i, Real.exp z * (1 - z) + Real.exp z * θ * D i ≤ Real.exp (θ * D i) := by
    intro i
    rw [mul_assoc]
    exact tangent _ _
  have h₀ : Real.exp z * (1 - z) ≤ 1 := by simpa using tangent 0 z
  have h₁ := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₀)
  have h₂ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ Real.exp z * θ)
  have h₃ := mul_le_mul_of_nonneg_left (weighted_affine w l h) (by positivity : 0 ≤ 2 * |t|)
  linarith only [h₁,h₂,h₃]

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
  {m : ℕ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "Ω" => (Link4D N → G)

omit [∀ i, NeZero (Ms i)] in
theorem perLink_abs (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) (e : Link3D Ms) (U : Ω) :
    |perLink R l a e U| ≤
      2 * (pathCost (fun i ↦ area R i U) (l e) + ((l e).length : ℝ) * area R e U) := by
  let D (i : Link3D Ms) := area R i U
  have hp := path_distance R (lo U) (hi U) (l e)
  simp_rw [← area_deficit] at hp
  have hg := conjugate_distance R (path (lo U) (l e)) (path (hi U) (l e)) (a e)
  have h := current_difference R (rotate l a e (lo U)) (rotate l a e (hi U))
    (plaquetteHolonomy4D U (face m e))⁻¹
  rw [pairDeficit_one_left,charPlaq_inv] at h
  change _ ≤ 4 * pairDeficit R (rotate l a e (lo U)) (rotate l a e (hi U)) * D e at h
  have h' : pairDeficit R (rotate l a e (lo U)) (rotate l a e (hi U)) ≤
      4 * ((l e).length * pathCost D (l e)) := hg.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hd : 0 ≤ D e := area_nn R _ _
  have hw := path_nonneg (D := D) (fun i ↦ area_nn R i U) (l e)
  change |perLink R l a e U| ≤ 2 * (pathCost D (l e) + ((l e).length : ℝ) * D e)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,perLink]
  linarith only [h,mul_le_mul_of_nonneg_right h' hd,
    sq_nonneg (pathCost D (l e) - ((l e).length : ℝ) * D e)]

theorem mismatch_abs (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms)
    (a : Link3D Ms → G) (U : Ω) :
    |mismatch (charPlaq G R) w (rotate l a) U| ≤ 2 * weighted w l (fun i ↦ area R i U) := by
  change |∑ e, w e * perLink R l a e U| ≤ _
  unfold weighted
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (perLink_abs R l a e U) (abs_nonneg _)

theorem cosh_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr (le_abs_self x),Real.exp_le_exp.mpr (neg_le_abs x)]

theorem mismatch_exp (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms)
    (a : Link3D Ms → G) (U : Ω) {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 4 * |t| * budget w l ≤ θ) :
    θ * Real.cosh (t * mismatch (charPlaq G R) w (rotate l a) U) ≤
      (θ - 4 * |t| * budget w l) +
        2 * |t| * weighted w l (fun e ↦ Real.exp (θ * area R e U)) := by
  refine (mul_le_mul_of_nonneg_left (cosh_abs _) hθ).trans (weighted_exp w l hθ ht ?_)
  rw [abs_mul,mul_right_comm 2 |t|,mul_comm _ |t|]
  exact mul_le_mul_of_nonneg_left (mismatch_abs R w l a U) (abs_nonneg _)

omit [∀ i, NeZero (Ms i)] in
theorem continuous_word {α : Type*} [TopologicalSpace α] {F : Link3D Ms → α → ℝ}
    (hf : ∀ e, Continuous (F e)) (l : Word Ms) :
    Continuous (fun U ↦ pathCost (fun e ↦ F e U) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (hf i.1).add ih

theorem continuous_weighted {α : Type*} [TopologicalSpace α] {F : Link3D Ms → α → ℝ}
    (hf : ∀ e, Continuous (F e)) (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) :
    Continuous (fun U ↦ weighted w l (fun e ↦ F e U)) :=
  continuous_finsetSum _ fun e _ ↦ continuous_const.mul
    ((continuous_word hf (l e)).add (continuous_const.mul (hf e)))

variable [IsTopologicalGroup G]

theorem continuous_mismatch (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) :
    Continuous (mismatch (charPlaq G R) w (rotate l a) : Ω → ℝ) :=
  continuous_finsetSum _ fun e _ ↦ continuous_const.mul (continuous_perLink R l a e)

theorem continuous_measured (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) :
    Continuous (measured (charPlaq G R) w (rotate l a) : Ω → ℝ) := by
  refine continuous_finsetSum _ fun e _ ↦ continuous_const.mul ?_
  have h₁ : Continuous (fun U : Ω ↦ rotate l a e (lo U)) :=
    (continuous_rotate l a e).comp continuous_lo
  have h₂ := (continuous_plaquetteHolonomy4D G (face m e)).inv
  exact (((continuous_charPlaq G R).comp (h₁.mul h₂)).sub
    ((continuous_charPlaq G R).comp (h₁.inv.mul h₂))).div_const 2

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {β C : ℝ}

theorem word_mean {F : Link3D Ms → Ω → ℝ} (hf : ∀ e, Continuous (F e))
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (F i) ≤ C) (l : Word Ms) :
    ymExpect4D G (charPlaq G R) β N (fun U ↦ pathCost (fun i ↦ F i U) l) ≤ l.length * C := by
  have hs := continuous_charPlaq G R
  induction l with
  | nil =>
    change ymExpect4D G (charPlaq G R) β N (fun _ ↦ (0 : ℝ)) ≤ (↑(0 : ℕ) : ℝ) * C
    rw [Aperanton.Peristrophe.ymExpect4D_const hs]
    simp
  | cons i l ih =>
    change ymExpect4D G (charPlaq G R) β N (fun U ↦
      F i.1 U + pathCost (fun j ↦ F j U) l) ≤ _
    rw [ymExpect4D_add G hs β _ (hf i.1) (continuous_word hf l),List.length_cons,Nat.cast_add,
      Nat.cast_one]
    linarith only [ih,h i.1]

theorem weighted_mean {F : Link3D Ms → Ω → ℝ} (hf : ∀ e, Continuous (F e))
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (F i) ≤ C)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) :
    ymExpect4D G (charPlaq G R) β N (fun U ↦ weighted w l (fun i ↦ F i U)) ≤
      2 * budget w l * C := by
  have hs := continuous_charPlaq G R
  let H (e : Link3D Ms) (U : Ω) :=
    |w e| * (pathCost (fun i ↦ F i U) (l e) + ((l e).length : ℝ) * F e U)
  have hk (e) : Continuous (fun U ↦ ((l e).length : ℝ) * F e U) := continuous_const.mul (hf _)
  have hh (e) : Continuous (H e) :=
    continuous_const.mul ((continuous_word hf _).add (hk e))
  change ymExpect4D G (charPlaq G R) β N (fun U ↦ ∑ e, H e U) ≤ _
  unfold budget
  rw [Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ H (fun i _ ↦ hh i),
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold H
  rw [ymExpect4D_const_mul,ymExpect4D_add G hs β _ (continuous_word hf _) (hk e),
    ymExpect4D_const_mul]
  have h₁ := word_mean R hf h (l e)
  have h₂ := mul_le_mul_of_nonneg_left (h e) (Nat.cast_nonneg (α := ℝ) (l e).length)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg (w e))).trans_eq (by ring)

theorem transport_cosh {θ t : ℝ} (hθ : 0 < θ)
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (fun U ↦ Real.exp (θ * area R i U)) ≤ C)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G)
    (ht : 4 * |t| * budget w l ≤ θ) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.cosh (t * mismatch (charPlaq G R) w (rotate l a) U)) ≤
      1 + 4 * |t| * budget w l * (C - 1) / θ := by
  let F (i : Link3D Ms) (U : Ω) := Real.exp (θ * area R i U)
  have hf (e) : Continuous (F e) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_area R e))
  have h₁ : Continuous (fun U : Ω ↦ θ * Real.cosh
      (t * mismatch (charPlaq G R) w (rotate l a) U)) :=
    continuous_const.mul (Real.continuous_cosh.comp
      (continuous_const.mul (continuous_mismatch R w l a)))
  have h₂ : Continuous (fun U ↦ 2 * |t| * weighted w l (fun i ↦ F i U)) :=
    continuous_const.mul (continuous_weighted hf _ _)
  have h₃ : Continuous (fun _ : Ω ↦ θ - 4 * |t| * budget w l) := continuous_const
  have hs := continuous_charPlaq G R
  have h₅ : Continuous (fun U : Ω ↦ (θ - 4 * |t| * budget w l) +
      2 * |t| * weighted w l (fun i ↦ F i U)) := h₃.add h₂
  have hi := ymExpect4D_mono G hs β N h₁ h₅
    (fun U ↦ mismatch_exp R w l a U hθ.le ht)
  rw [ymExpect4D_const_mul,ymExpect4D_add G hs β _ h₃ h₂,
    Aperanton.Peristrophe.ymExpect4D_const hs,ymExpect4D_const_mul] at hi
  have h₄ := mul_le_mul_of_nonneg_left (weighted_mean R hf h w l) (by positivity : 0 ≤ 2 * |t|)
  rw [← sub_le_iff_le_add',le_div_iff₀ hθ]
  linarith only [hi,h₄]

theorem transported_cosh (hm : 0 < m) (hb : 0 < β) {θ t : ℝ} (hθ : 0 < θ)
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (fun U ↦ Real.exp (θ * area R i U)) ≤ C)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G)
    (ht : 4 * |t| * budget w l ≤ θ) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.cosh (t * measured (charPlaq G R) w (rotate l a) U)) ≤
      Real.exp (t ^ 2 * (d * ∑ e, w e ^ 2) / β) * (1 + 4 * |t| * budget w l * (C - 1) / θ) := by
  have h₁ := wilson_cosh R hm hb w (continuous_rotate l a) t
  exact h₁.trans (mul_le_mul_of_nonneg_left (transport_cosh R hθ h w l a ht) (Real.exp_pos _).le)

end Mismatch

/-! ## The area bound on the actual SU(2) measure -/

section Fundamental

variable {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)] {m : ℕ} {β : ℝ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

theorem su2_area_exp (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) (e : Link3D Ms) :
    ymExpect4D G₂ χ β N (fun U ↦ Real.exp (β * area su2FundRep e U)) ≤ Real.exp 50 := by
  have h' : ∀ i, 2 ≤ Ms i := by
    intro i
    obtain ⟨k,hk,hl⟩ := hM i
    omega
  have hρ : ∃ ρ : Fin 3, ρ ≠ e.2 := by
    by_cases h : e.2 = 0
    · exact ⟨1,by rw [h]; decide⟩
    exact ⟨0,Ne.symm h⟩
  obtain ⟨ρ,hρ⟩ := hρ
  obtain ⟨k,hk,hl⟩ := hM e.2
  have h : (fun U : Link4D N → G₂ ↦ Real.exp (β * area su2FundRep e U)) =
      fun U ↦ Real.exp (β * (2 - χ (plaquetteHolonomy4D U (face m e)))) := by
    funext U
    unfold area
    norm_num
  rw [h]
  exact su2_exp_plaquette_deficit_le_exp50_4D (face m e) (m₁ := m + 1)
    rfl (by omega) (m₂ := k) hk hl ρ.succ ρ.succ_ne_zero
    (fun h ↦ hρ (Fin.succ_injective _ h)) (h' ρ) hb hb.le le_rfl

theorem su2_cosh (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k) (hb : 0 < β)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    {t : ℝ} (ht : 4 * |t| * budget w l ≤ β) :
    ymExpect4D G₂ χ β N (fun U ↦ Real.cosh (t * measured χ w (rotate l a) U)) ≤
      Real.exp (t ^ 2 * (2 * ∑ e, w e ^ 2) / β) *
        (1 + 4 * |t| * budget w l * (Real.exp 50 - 1) / β) := by
  have h := transported_cosh su2FundRep hm hb hb (su2_area_exp hm hM hb) w l a ht
  push_cast at h
  exact h

theorem abs_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith only [(Real.exp_pos (-x))]
  rw [abs_of_nonpos h]
  linarith only [(Real.exp_pos x)]

theorem budget_sq (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) :
    budget w l ^ 2 ≤ (∑ e, w e ^ 2) * ∑ e, ((l e).length : ℝ) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun e ↦ |w e|) (fun e ↦ ((l e).length : ℝ))
  simp only [sq_abs] at h
  exact h

/-- The factor from the transport stays bounded throughout this range of source strengths. -/
theorem su2_scaled_cosh (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hw : ∑ e, w e ^ 2 ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    (hl : 16 * u * budget w l ^ 2 ≤ β) :
    ymExpect4D G₂ χ β N
        (fun U ↦ Real.cosh (Real.sqrt (β * u) * measured χ w (rotate l a) U)) ≤
      Real.exp (2 * u) * Real.exp 50 := by
  let t := Real.sqrt (β * u)
  have ht : t ^ 2 = β * u := Real.sq_sqrt (by positivity)
  have ht' : 4 * |t| * budget w l ≤ β := by
    apply le_of_sq_le_sq _ hb.le
    rw [mul_pow,mul_pow,sq_abs,ht]
    linarith only [mul_le_mul_of_nonneg_left hl hb.le]
  refine (su2_cosh hm hM hb w l a ht').trans ?_
  have he : 0 ≤ Real.exp 50 - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have h : 0 ≤ 1 + 4 * |t| * budget w l * (Real.exp 50 - 1) / β := by
    have := budget_nn w l
    positivity
  apply mul_le_mul _ _ h (Real.exp_pos _).le
  · rw [Real.exp_le_exp,ht,div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hb.le hu)]
  rw [← le_sub_iff_add_le',div_le_iff₀ hb]
  exact (mul_le_mul_of_nonneg_right ht' he).trans_eq (mul_comm _ _)

theorem scaled_factorial (k j : ℕ) :
    ((k + j).factorial : ℝ) ≤ ((k : ℝ) + j) ^ j * k.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,
      Nat.cast_add,pow_succ]
    have h := ih.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) + j ≤ k + (j + 1)) j)
      (Nat.cast_nonneg (α := ℝ) _))
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k : ℝ) + j + 1)).trans_eq ?_
    ring

theorem cosh_power (x : ℝ) (k : ℕ) :
    (x ^ 2) ^ k ≤ (2 * ((k + k).factorial : ℝ)) * Real.cosh x := by
  have hx := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) (k + k)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k + k).factorial),pow_add,← sq,
    ← pow_mul,mul_comm k 2,pow_mul,sq_abs] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right (abs_cosh x)
    (Nat.cast_nonneg (α := ℝ) (k + k).factorial)]

/-- At moderate orders only the total transport length weighted by the source matters. -/
theorem su2_moderate (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hw : ∑ e, w e ^ 2 ≤ 1) (k : ℕ) (hk : 0 < k)
    (hl : 16 * k * budget w l ^ 2 ≤ β) :
    ymExpect4D G₂ χ β N (fun U ↦ (β * measured χ w (rotate l a) U ^ 2) ^ k) ≤
      2 * Real.exp 50 * (2 * Real.exp 2) ^ k * k.factorial := by
  let t := Real.sqrt (β * k)
  let J := (measured χ w (rotate l a) : (Link4D N → G₂) → ℝ)
  have hj : Continuous J := continuous_measured su2FundRep w l a
  have h₁ : Continuous (fun U ↦ (k : ℝ) ^ k * (β * J U ^ 2) ^ k) :=
    continuous_const.mul ((continuous_const.mul (hj.pow 2)).pow k)
  have h₂ : Continuous (fun U ↦ 2 * ((k + k).factorial : ℝ) * Real.cosh (t * J U)) :=
    continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul hj))
  have h := ymExpect4D_mono G₂ (continuous_charPlaq G₂ su2FundRep) β N h₁ h₂ fun U ↦ by
    have ht : t ^ 2 = β * k := Real.sq_sqrt (by positivity)
    have h := cosh_power (t * J U) k
    rw [mul_pow,ht] at h
    rw [← mul_pow,show (k : ℝ) * (β * J U ^ 2) = β * k * J U ^ 2 by ring]
    exact h
  rw [ymExpect4D_const_mul,ymExpect4D_const_mul] at h
  have hc := su2_scaled_cosh hm hM hb w l a hw (Nat.cast_nonneg k) hl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) ^ k)
  refine h.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scaled_factorial k k)
    (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans_eq ?_))
  rw [show (2 : ℝ) * k = k * (2 : ℝ) by ring,Real.exp_nat_mul]
  rw [show (k : ℝ) + k = 2 * k by ring,mul_pow,mul_pow]
  ring

/-! ## Joint exponential control at the remaining orders -/

open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
  (charge charge_nonneg charge_cont deficit deficit_nonneg siteCost siteCost_pos joint_moment)

omit [∀ i, NeZero (Ms i)] in
theorem face_inj : Function.Injective (face (Ms := Ms) m) := by
  intro e f h
  exact Prod.ext (funext fun i ↦ congrArg (fun p : Plaquette4D N ↦ p.1 i.succ) h)
    (Fin.succ_injective _ (congrArg (fun p : Plaquette4D N ↦ p.2.1.2) h))

omit [∀ i, NeZero (Ms i)] in
theorem su2_current_sq (x : G₂) (e : Link3D Ms) (U : Link4D N → G₂) :
    current χ x (plaquetteHolonomy4D U (face m e))⁻¹ ^ 2 ≤ 4 * deficit (face m e) U := by
  have h := four_characters su2FundRep x x⁻¹ (plaquetteHolonomy4D U (face m e))⁻¹
  rw [charPlaq_inv G₂ su2FundRep x,pairDeficit_one_left,charPlaq_inv] at h
  have h' : pairDeficit su2FundRep x x⁻¹ ≤ 4 := by
    unfold pairDeficit
    have hl := (abs_le.mp (abs_charPlaq_le_dim G₂ su2FundRep (x⁻¹ * x⁻¹))).1
    push_cast at hl ⊢
    linarith only [hl]
  have hd : (2 : ℝ) - χ (plaquetteHolonomy4D U (face m e)) = deficit (face m e) U := rfl
  push_cast at h
  rw [hd] at h
  unfold current
  linarith only [h,mul_le_mul_of_nonneg_right h' (deficit_nonneg (face m e) U)]

theorem su2_charge (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hw : ∑ e, w e ^ 2 ≤ 1) (S : Finset (Link3D Ms)) (hs : ∀ e ∉ S, w e = 0)
    (U : Link4D N → G₂) :
    measured χ w (rotate l a) U ^ 2 ≤ 4 * charge (S.image (face m)) U := by
  let J (e : Link3D Ms) :=
    current χ (rotate l a e (lo U)) (plaquetteHolonomy4D U (face m e))⁻¹
  have he : measured χ w (rotate l a) U = ∑ e ∈ S, w e * J e := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun e _ he ↦ ?_).symm
    rw [hs e he,zero_mul]
  have h₁ : ∑ e ∈ S, w e ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun e _ _ ↦ sq_nonneg _)).trans hw
  rw [he,charge,Finset.sum_image (face_inj (m := m)).injOn,Finset.mul_sum]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S w J).trans ?_
  refine (mul_le_of_le_one_left (Finset.sum_nonneg fun e _ ↦ sq_nonneg (J e)) h₁).trans ?_
  exact Finset.sum_le_sum fun e _ ↦ su2_current_sq _ _ _

theorem su2_large (hdiv : ∀ i, ∃ k, N i = 2 * (2 * k)) (hb : 0 < β)
    (hside : ∀ i, β ≤ N i)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hw : ∑ e, w e ^ 2 ≤ 1) (S : Finset (Link3D Ms)) (hs : ∀ e ∉ S, w e = 0)
    (k : ℕ) (hk : S.card ≤ k) :
    ymExpect4D G₂ χ β N (fun U ↦ (β * measured χ w (rotate l a) U ^ 2) ^ k) ≤
      (192 * Real.exp (siteCost / 6)) ^ k * k.factorial := by
  classical
  choose n hn using hdiv
  let n₁ := fun i ↦ 2 * n i
  have : ∀ i, NeZero (n₁ i) := fun i ↦ ⟨fun he ↦ NeZero.ne (N i)
    ((hn i).trans ((congrArg (2 * ·) he).trans (mul_zero _)))⟩
  let P := S.image (face m)
  have hP : P.card ≤ k := Finset.card_image_le.trans hk
  have h₀ := joint_moment n₁ hn n (fun _ ↦ rfl) hb.le hside P
  have h₁ : 1 ≤ Real.exp (siteCost / 6) :=
    Real.one_le_exp_iff.mpr (div_nonneg siteCost_pos.le (by norm_num))
  have h₂ := h₀.trans (pow_le_pow_right₀ h₁ hP)
  let J := (measured χ w (rotate l a) : (Link4D N → G₂) → ℝ)
  have hj : Continuous J := continuous_measured su2FundRep w l a
  have hf : Continuous (fun U ↦ (β * J U ^ 2) ^ k) :=
    (continuous_const.mul (hj.pow 2)).pow _
  have hg : Continuous (fun U ↦ (192 ^ k * (k.factorial : ℝ)) * Real.exp (β / 48 * charge P U)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (charge_cont P)))
  have hm := ymExpect4D_mono G₂ (continuous_charPlaq G₂ su2FundRep) β N hf hg fun U ↦ by
    have hp : β * J U ^ 2 ≤ 192 * (β / 48 * charge P U) := by
      have h : J U ^ 2 ≤ 4 * charge P U := su2_charge w l a hw S hs U
      linarith only [mul_le_mul_of_nonneg_left h hb.le]
    have h := Real.pow_div_factorial_le_exp (β / 48 * charge P U)
      (mul_nonneg (by positivity) (charge_nonneg P U)) k
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)] at h
    refine (pow_le_pow_left₀ (by positivity) hp k).trans ?_
    rw [mul_pow 192]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 192 ^ k)).trans_eq (by ring)
  rw [ymExpect4D_const_mul] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_)
  rw [mul_pow]
  ring

/-- A universal scale for the square of the normalized current. -/
def momentScale : ℝ := max (2 * Real.exp 2) (192 * Real.exp (siteCost / 6))

theorem momentScale_pos : 0 < momentScale :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- The two ranges overlap when the size of the support times the square of
the weighted length fits in the stated fraction of the coupling. -/
theorem su2_all_orders (hdiv : ∀ i, ∃ k, N i = 2 * (2 * k)) (hb : 0 < β)
    (hside : ∀ i, β ≤ N i)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hw : ∑ e, w e ^ 2 ≤ 1) (S : Finset (Link3D Ms)) (hs : ∀ e ∉ S, w e = 0)
    (hl : 16 * S.card * budget w l ^ 2 ≤ β) (k : ℕ) :
    ymExpect4D G₂ χ β N (fun U ↦ (β * measured χ w (rotate l a) U ^ 2) ^ k) ≤
      2 * Real.exp 50 * momentScale ^ k * k.factorial := by
  have h₀ : 1 ≤ 2 * Real.exp 50 := by
    linarith only [Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 50)]
  by_cases hk : S.card ≤ k
  · refine (su2_large hdiv hb hside w l a hw S hs k hk).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
      (le_mul_of_one_le_left (pow_nonneg momentScale_pos.le _) h₀)
  by_cases hz : k = 0
  · subst k
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
    rw [Aperanton.Peristrophe.ymExpect4D_const (continuous_charPlaq G₂ su2FundRep)]
    exact h₀
  have hm : 0 < m := by
    obtain ⟨k₀,hk₀⟩ := hdiv 0
    rw [cons4_zero] at hk₀
    omega
  have hM (i : Fin 3) : ∃ k, Ms i = 2 * k ∧ 2 ≤ k := by
    obtain ⟨k',hk'⟩ := hdiv i.succ
    rw [cons4_succ] at hk'
    exact ⟨2 * k',hk',by have := NeZero.ne (Ms i); omega⟩
  have h : 16 * k * budget w l ^ 2 ≤ β := by
    have he : (k : ℝ) ≤ S.card := by exact_mod_cast (le_of_lt (lt_of_not_ge hk))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
      (sq_nonneg _)).trans hl
  refine (su2_moderate hm hM hb w l a hw k (Nat.pos_of_ne_zero hz) h).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) k)
      (by positivity)) (by positivity)

/-- Uniform exponential moment of the square, independent of the torus,
the coupling and the support in the full range of the overlap condition. -/
theorem su2_exponential_square (hdiv : ∀ i, ∃ k, N i = 2 * (2 * k)) (hb : 0 < β)
    (hside : ∀ i, β ≤ N i)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hw : ∑ e, w e ^ 2 ≤ 1) (S : Finset (Link3D Ms)) (hs : ∀ e ∉ S, w e = 0)
    (hl : 16 * S.card * budget w l ^ 2 ≤ β) :
    ymExpect4D G₂ χ β N
        (fun U ↦ Real.exp ((2 * momentScale)⁻¹ * (β * measured χ w (rotate l a) U ^ 2))) ≤
      4 * Real.exp 50 := by
  let J := (measured χ w (rotate l a) : (Link4D N → G₂) → ℝ)
  let X (U) := (2 * momentScale)⁻¹ * (β * J U ^ 2)
  have hj : Continuous J := continuous_measured su2FundRep w l a
  have hc : Continuous X := continuous_const.mul (continuous_const.mul (hj.pow 2))
  have hm := momentScale_pos
  have hn (U) : 0 ≤ X U := by unfold X; positivity
  obtain ⟨V,_,hV⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hU (U) : X U ≤ X V := hV (Set.mem_univ _)
  have ht (k : ℕ) : ymExpect4D G₂ χ β N (fun U ↦ X U ^ k) ≤
      2 * Real.exp 50 * (1 / 2) ^ k * k.factorial := by
    have he : (fun U ↦ X U ^ k) =
        fun U ↦ ((2 * momentScale)⁻¹) ^ k * (β * J U ^ 2) ^ k :=
      funext fun U ↦ mul_pow _ _ _
    rw [he,ymExpect4D_const_mul]
    have hp := su2_all_orders hdiv hb hside w l a hw S hs hl k
    refine (mul_le_mul_of_nonneg_left hp (by positivity :
      (0 : ℝ) ≤ ((2 * momentScale)⁻¹) ^ k)).trans_eq ?_
    rw [inv_pow,mul_pow,div_pow,one_pow]
    field_simp
  have h := Aperanton.SpanningCutSetMomentCouplingRadii4D.ymExpect4D_exp_le_of_factorial_moments
    G₂ (continuous_charPlaq G₂ su2FundRep) β N hc (hn V) hn hU (by positivity :
      0 ≤ 2 * Real.exp 50) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ht
  exact h.trans_eq (by ring)

/-- A direct sufficient condition in terms of support size and maximal path length.
Paths assigned to links of zero weight are immaterial. -/
theorem localized_budget (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms)
    (hw : ∑ e, w e ^ 2 ≤ 1) (S : Finset (Link3D Ms)) (hs : ∀ e ∉ S, w e = 0)
    (L : ℕ) (hl : ∀ e ∈ S, (l e).length ≤ L) :
    16 * S.card * budget w l ^ 2 ≤ 16 * ((S.card : ℝ) * L) ^ 2 := by
  have he : budget w l = ∑ e ∈ S, |w e| * ((l e).length : ℝ) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun e _ h ↦ ?_).symm
    rw [hs e h,abs_zero,zero_mul]
  have hw' : ∑ e ∈ S, w e ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun e _ _ ↦ sq_nonneg _)).trans hw
  have hl' : (∑ e ∈ S, ((l e).length : ℝ) ^ 2) ≤ (S.card : ℝ) * L ^ 2 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun e h ↦ pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (hl e h)) _
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun e ↦ |w e|) (fun e ↦ ((l e).length : ℝ))
  simp only [sq_abs] at h
  rw [he]
  have h' := h.trans (mul_le_mul hw' hl' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one)
  exact (mul_le_mul_of_nonneg_left h' (by positivity :
    (0 : ℝ) ≤ 16 * S.card)).trans_eq (by ring)

end Fundamental

end
end Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D
