/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

/-!
# Signed Bianchi estimate for the conditional Wilson curvature

Multiply the five transported faces of a cube to recover the sixth in SU(2).
Keep their orientations and take one Pauli coordinate. Each failure of additivity
costs a product of two deficits. Estimate the changes of frame on the three
opposite faces by moving the axial gauge one edge. The mixed third moment of
the plaquettes then controls the signed exterior derivative tested against any
face, also after conditioning on an arbitrary ball exterior.
-/

namespace Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D
  (current_difference conjugate_distance reverse_current four_characters)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

local notation "δ" => pairDeficit su2FundRep
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ} {a b : ℝ}
/-! ## A quadratic remainder paired with a face -/

variable {F H : (Link4D (cube4 M) → SU2Group) → ℝ}
  {f g : (Link4D (cube4 M) → SU2Group) → SU2Group}

/-- Bound the square with one further face deficit inserted. -/
def Estimate (β a : ℝ) (F : Ω → ℝ) : Prop :=
  Continuous F ∧ ∀ q : P, (∫ U, β ^ 3 * F U ^ 2 * defect q U ∂law M β) ≤ a * thirdBound

theorem Estimate.add (hβ : 0 < β) (hx : Estimate β a F) (hy : Estimate β b H) :
    Estimate β (2 * (a + b)) (fun U ↦ F U + H U) := by
  refine ⟨hx.1.add hy.1,fun q ↦ ?_⟩
  let w (X : Ω → ℝ) (U : Ω) := β ^ 3 * X U ^ 2 * defect q U
  have hi (X : Ω → ℝ) (h : Continuous X) : Integrable (w X) (law M β) :=
    integrable β ((continuous_const.mul (h.pow 2)).mul (defect_cont _))
  have hj : Integrable (fun U ↦ w F U + w H U) (law M β) := (hi F hx.1).add (hi H hy.1)
  have h (U : Ω) : w (fun V ↦ F V + H V) U ≤ 2 * (w F U + w H U) := by
    have ht := mul_nonneg (mul_nonneg (pow_nonneg hβ.le 3) (sq_nonneg (F U - H U)))
      (defect_nn q U)
    unfold w
    linarith only [ht]
  refine (integral_mono (hi (fun U ↦ F U + H U) (hx.1.add hy.1)) (hj.const_mul 2) h).trans ?_
  rw [integral_const_mul,integral_add (hi F hx.1) (hi H hy.1)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hx.2 q) (hy.2 q))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

theorem Estimate.neg (hx : Estimate β a F) :
    Estimate β a (fun U ↦ - F U) := by
  refine ⟨hx.1.neg,fun q ↦ ?_⟩
  simp only [neg_sq]
  exact hx.2 q

theorem Estimate.of_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hf : Continuous f) (hg : Continuous g) (h : AreaBound a f g) (p : P)
    (hc : 0 ≤ b) (hF : Continuous F)
    (hpt : ∀ U, F U ^ 2 ≤ b * δ (f U) (g U) * defect p U) :
    Estimate β (b * a ^ 2) F := by
  refine ⟨hF,fun q ↦ ?_⟩
  have h₁ : Integrable (fun U ↦ β ^ 3 * F U ^ 2 * defect q U) (law M β) :=
    integrable β ((continuous_const.mul (hF.pow 2)).mul (defect_cont q))
  have h₂ := (integrable β (cost_cont β hf hg p q)).const_mul b
  have hh (U) : β ^ 3 * F U ^ 2 * defect q U ≤ b * cost β f g p q U :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpt U) (pow_nonneg hb.le 3))
      (defect_nn q U)).trans_eq (by
        unfold TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.cost
        ring)
  refine (integral_mono h₁ h₂ hh).trans ?_
  rw [integral_const_mul,mul_assoc b]
  exact mul_le_mul_of_nonneg_left (cost_bound he hm hb hf hg h p q) hc

theorem Estimate.pair (hb : 0 < β) (hx : Estimate β a F) (v : S)
    (i : Fin 3) (q : P) :
    (∫ U, β ^ 3 * (F U * field (frame v) i q U) ^ 2 ∂law M β) ≤ 4 * a * thirdBound := by
  have hq := field_cont (frame_cont v) i q
  have h₁ : Integrable (fun U ↦ β ^ 3 * (F U * field (frame v) i q U) ^ 2) (law M β) :=
    integrable β (continuous_const.mul ((hx.1.mul hq).pow 2))
  have h₂ : Integrable (fun U ↦ β ^ 3 * F U ^ 2 * defect q U) (law M β) :=
    integrable β ((continuous_const.mul (hx.1.pow 2)).mul (defect_cont q))
  have hh (U) : β ^ 3 * (F U * field (frame v) i q U) ^ 2 ≤
      4 * (β ^ 3 * F U ^ 2 * defect q U) := by
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left (field_square (frame v) i q U)
      (mul_nonneg (pow_nonneg hb.le 3) (sq_nonneg (F U)))
    linarith only [h]
  refine (integral_mono h₁ (h₂.const_mul 4) hh).trans ?_
  rw [integral_const_mul,mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hx.2 q) (by norm_num)

theorem Estimate.conditional (hb : 0 < β) (hx : Estimate β a F) (v : S)
    (i : Fin 3) (q : P) (r : ℕ) (z : S) :
    β * (∫ W, (β * average β r z (fun U ↦ F U * field (frame v) i q U) W) ^ 2 ∂law M β) ≤
      4 * a * thirdBound := by
  have hc : Continuous (fun U ↦ F U * field (frame v) i q U) :=
    hx.1.mul (field_cont (frame_cont v) i q)
  have h := avg_square β r z hc 0
  simp only [sub_zero] at h
  simp_rw [mul_pow]
  rw [integral_const_mul,← mul_assoc,← pow_succ']
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hb.le 3)).trans ?_
  rw [← integral_const_mul]
  exact Estimate.pair hb hx v i q

/-! ## Nonlinear part of a product of loops -/

theorem coord_char (j : Fin 3) (x : G₂) :
    coordinate j x = -χ (axis j * x) := by
  have h := char_pauli j (Real.pi / 2) x
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two] at h
  unfold axis
  rw [h]
  ring

theorem coord_cont (j : Fin 3) : Continuous (coordinate j) := by
  rw [funext (coord_char j)]
  exact ((continuous_charPlaq G₂ su2FundRep).comp (continuous_const.mul continuous_id)).neg

theorem coord_inv (j : Fin 3) (x : G₂) : coordinate j x⁻¹ = -coordinate j x := by
  unfold coordinate
  rw [inv_inv,reverse_current,neg_neg]

theorem coord_one (j : Fin 3) : coordinate j 1 = 0 := by
  have h := coord_inv j 1
  rw [inv_one] at h
  linarith only [h]

theorem product_error (j : Fin 3) (x y : G₂) :
    (coordinate j (x * y) - (coordinate j x + coordinate j y)) ^ 2 ≤
      4 * δ 1 x * δ 1 y := by
  have h := four_characters su2FundRep (axis j * x) (axis j) y
  have he : δ (axis j * x) (axis j) = δ 1 x := by
    rw [pairDeficit_comm]
    simpa only [mul_one] using pairDeficit_mul_left su2FundRep (axis j) 1 x
  have hz : χ (axis j) = 0 := by
    simpa only [coord_char,mul_one,neg_eq_zero] using coord_one j
  rw [he,hz,mul_assoc] at h
  rw [coord_char,coord_char,coord_char]
  linarith only [h]

/-- A word of group elements read in a common frame. The second
comparison is for one coordinate of its departure from additivity. -/
structure WordBound (β : ℝ) (j : Fin 3) (a b : ℝ) (f : Ω → G₂) (F : Ω → ℝ) : Prop where
  continuous : Continuous f
  distance : AreaBound a (fun _ ↦ 1) f
  error : Estimate β b (fun U ↦ coordinate j (f U) - F U)

variable {j : Fin 3}

theorem WordBound.inv (hf : WordBound β j a b f F) :
    WordBound β j a b (fun U ↦ (f U)⁻¹) (fun U ↦ -F U) := by
  refine ⟨hf.continuous.inv,hf.distance.change (fun U ↦ ?_),?_⟩
  · simpa only [inv_one] using pairDeficit_inv su2FundRep 1 (f U)
  have h : (fun U ↦ coordinate j (f U)⁻¹ - -F U) =
      fun U ↦ -(coordinate j (f U) - F U) := by
    funext U
    rw [coord_inv]
    ring
  rw [h]
  exact hf.error.neg

theorem WordBound.append (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {c : ℝ} (hf : WordBound β j a b f F) (hg : WordBound β j 1 c g H)
    (ha : 0 < a) (p : P) (hp : ∀ U, δ 1 (g U) = defect p U) :
    WordBound β j (a + 1) (2 * (4 * a ^ 2 + 2 * (b + c)))
      (fun U ↦ f U * g U) (fun U ↦ F U + H U) := by
  refine ⟨hf.continuous.mul hg.continuous,?_,?_⟩
  · simpa only [one_mul] using hf.distance.mul hg.distance ha zero_lt_one
  let X (U : Ω) := coordinate j (f U * g U) - (coordinate j (f U) + coordinate j (g U))
  have hc : Continuous X := ((coord_cont j).comp (hf.continuous.mul hg.continuous)).sub
    (((coord_cont j).comp hf.continuous).add ((coord_cont j).comp hg.continuous))
  have hX : Estimate β (4 * a ^ 2) X := by
    refine Estimate.of_cost he hm hb continuous_const hf.continuous hf.distance p
      (by norm_num) hc fun U ↦ ?_
    rw [← hp U]
    exact product_error j _ _
  have hh : (fun U ↦ coordinate j (f U * g U) - (F U + H U)) =
      fun U ↦ X U + ((coordinate j (f U) - F U) + (coordinate j (g U) - H U)) := by
    funext U
    unfold X
    ring
  rw [hh]
  exact Estimate.add hb hX (Estimate.add hb hf.error hg.error)

/-! ## Six signed faces in one frame -/

def loop (x : S) (l k : Fin 4) (U : Ω) :=
  U (x,l) * U (shiftSite4D x l,k) * (U (shiftSite4D x k,l))⁻¹ * (U (x,k))⁻¹

def inFrame (A : Ω → G₂) (x : S) (l k : Fin 4) (U : Ω) :=
  A U * loop x l k U * (A U)⁻¹

def square (v x : S) (l k : Fin 4) := inFrame (site v x) x l k

def component (v : S) (j : Fin 3) (l k : Fin 4) (x : S) (U : Ω) :=
  coordinate j (square v x l k U)

def shifted (v x : S) (l k d : Fin 4) :=
  inFrame (fun U ↦ site v x U * U (x,d)) (shiftSite4D x d) l k

omit [NeZero M] in
theorem loop_swap (x : S) (l k : Fin 4) (U : Ω) :
    loop x k l U = (loop x l k U)⁻¹ := by
  unfold loop
  group

omit [NeZero M] in
theorem frame_swap (A : Ω → G₂) (x : S) (l k : Fin 4) (U : Ω) :
    inFrame A x k l U = (inFrame A x l k U)⁻¹ := by
  unfold inFrame
  rw [loop_swap x l k]
  group

omit [NeZero M] in
theorem component_skew (v : S) (j : Fin 3) (l k : Fin 4) (x : S) (U : Ω) :
    component v j k l x U = -component v j l k x U := by
  unfold component square
  rw [frame_swap _ x l k,coord_inv]

omit [NeZero M] in
theorem component_diag (v : S) (j : Fin 3) (l : Fin 4) (x : S) (U : Ω) :
    component v j l l x U = 0 := by
  linarith only [component_skew v j l l x U]

omit [NeZero M] in
theorem component_face (v : S) (j : Fin 3) (p : P) (U : Ω) :
    component v j p.2.1.1 p.2.1.2 p.1 U = field (frame v) j p U := by
  rw [field,reading_eq]
  rfl

omit [NeZero M] in
theorem loop_cont (x : S) (l k : Fin 4) : Continuous (loop x l k) :=
  by
    have h (e : L) : Continuous (fun U : Ω ↦ U e) := continuous_apply e
    exact (((h (x,l)).mul (h (shiftSite4D x l,k))).mul (h (shiftSite4D x k,l)).inv).mul
      (h (x,k)).inv

omit [NeZero M] in
theorem inFrame_cont (hf : Continuous f) (x : S) (l k : Fin 4) :
    Continuous (inFrame f x l k) := (hf.mul (loop_cont x l k)).mul hf.inv

omit [NeZero M] in
theorem component_cont (v : S) (j : Fin 3) (l k : Fin 4) (x : S) :
    Continuous (component v j l k x) :=
  (coord_cont _).comp (inFrame_cont (site_cont _ _) _ _ _)

omit [NeZero M] in
theorem loop_defect (x : S) {l k : Fin 4} (hl : l ≠ k) :
    ∃ p : P, ∀ (A : Ω → G₂) U, δ 1 (inFrame A x l k U) = defect p U := by
  have he (l k : Fin 4) (A : Ω → G₂) (U : Ω) :
      δ 1 (inFrame A x l k U) = δ 1 (loop x l k U) := by
    rw [pairDeficit_one_left,pairDeficit_one_left,inFrame,charPlaq_conj]
  rcases lt_or_gt_of_ne hl with h|h
  · exact ⟨(x,⟨(l,k),h⟩),fun A U ↦ (he l k A U).trans (defect_dist (x,⟨(l,k),h⟩) U)⟩
  refine ⟨(x,⟨(k,l),h⟩),fun A U ↦ ?_⟩
  rw [he,loop_swap x k l]
  have hx := pairDeficit_inv su2FundRep 1 (loop x k l U)
  rw [inv_one] at hx
  exact hx.trans (defect_dist (x,⟨(k,l),h⟩) U)

omit [NeZero M] in
theorem actual_cube (v x : S) {l k d : Fin 4} (hlk : l ≠ k)
    (hld : l ≠ d) (hkd : k ≠ d) (U : Ω) :
    square v x l k U = shifted v x k d l U * square v x l d U * shifted v x l k d U *
      (square v x k d U)⁻¹ * (shifted v x l d k U)⁻¹ := by
  unfold square shifted inFrame loop
  rw [shiftSite4D_comm x hkd.symm,shiftSite4D_comm x hld.symm,shiftSite4D_comm x hlk.symm]
  group

/-! ## Quantitative comparison with the signed sum of the six faces -/

omit [NeZero M] in
theorem component_distance (A B : Ω → G₂) (x : S) (l k : Fin 4) (j : Fin 3) (U : Ω) :
    (coordinate j (inFrame A x l k U) - coordinate j (inFrame B x l k U)) ^ 2 ≤
      16 * δ (A U) (B U) * δ 1 (loop x l k U) := by
  let V := loop x l k U
  have h := current_difference su2FundRep ((A U)⁻¹ * axis j * A U) ((B U)⁻¹ * axis j * B U) V⁻¹
  have ht : δ 1 V⁻¹ = δ 1 V := by
    simpa only [inv_one] using pairDeficit_inv su2FundRep 1 V
  rw [ht] at h
  unfold inFrame
  rw [← reading_eq,← reading_eq]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pairDeficit_nonneg _ _ _))
  linarith only [conjugate_distance su2FundRep (A U) (B U) (axis j)]

theorem word_frame (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (v x : S) {l k : Fin 4} (hl : l ≠ k) (hf : Continuous f)
    (hc : AreaBound a f (site v x)) :
    WordBound β j 1 (16 * a ^ 2) (inFrame f x l k) (component v j l k x) := by
  obtain ⟨p,hp⟩ := loop_defect x hl
  have h₁ : ∀ U, δ 1 (loop x l k U) = defect p U := by
    intro U
    simpa only [inFrame,inv_one,one_mul,mul_one] using hp (fun _ ↦ 1) U
  have h₂ := inFrame_cont hf x l k
  refine ⟨h₂,AreaBound.of_face p (fun U ↦ (hp f U).le),?_⟩
  refine Estimate.of_cost he hm hb hf (site_cont v x) hc p (by norm_num)
    (((coord_cont j).comp h₂).sub (component_cont v j l k x)) fun U ↦ ?_
  rw [← h₁]
  exact component_distance _ _ _ _ _ _ _

def length (R : ℕ) := 4 * (R:ℝ) + 1

def unitError (R : ℕ) := 16 * length R ^ 2

theorem near_word (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (R : ℕ) (j : Fin 3) (v x : S) {l k : Fin 4} (hl : l ≠ k) :
    WordBound β j 1 (unitError R) (square v x l k) (component v j l k x) :=
  word_frame he hm hb j v x hl (site_cont v x) (AreaBound.refl (length R) _)

theorem far_word (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (j : Fin 3) (v x : S) {l k : Fin 4} (hl : l ≠ k) (d : Fin 4)
    (hx : inBox4D R (x + v)) (hd : ((x + v) d).val + 1 < M) :
    WordBound β j 1 (unitError R) (shifted v x l k d)
      (component v j l k (shiftSite4D x d)) := by
  refine word_frame he hm hb j v (shiftSite4D x d) hl
    (f := fun U ↦ site v x U * U (x,d)) (a := length R)
    ((site_cont _ _).mul (continuous_apply _)) ?_
  have h := (adjacent v x d hd).mono (by positivity)
    (show (height (x + v) : ℝ) + 1 ≤ length R from add_le_add (height_le hx) le_rfl)
  refine h.change fun U ↦ ?_
  simpa only [inv_mul_cancel_right] using pairDeficit_mul_right su2FundRep (site v x U)
    (site v (shiftSite4D x d) U * (U (x,d))⁻¹) (U (x,d))

/-! ## A signed estimate on the original Wilson law -/

/-- Exterior derivative of the skew plaquette coordinates. -/
def cycleDiff (v : S) (j : Fin 3) (x : S) (l k d : Fin 4) (U : Ω) : ℝ :=
  (component v j k d (shiftSite4D x l) U - component v j k d x U) +
  (component v j d l (shiftSite4D x k) U - component v j d l x U) +
  (component v j l k (shiftSite4D x d) U - component v j l k x U)

def bianchiCost (R : ℕ) := 1440 + 596 * unitError R

theorem bianchiCost_nn (R : ℕ) : 0 ≤ bianchiCost R := by
  unfold bianchiCost unitError
  positivity

omit [NeZero M] in
theorem inverted_defect {l k : Fin 4} (hl : l ≠ k) (x : S) (A : Ω → G₂) :
    ∃ p : P, ∀ U, δ 1 (inFrame A x l k U)⁻¹ = defect p U := by
  obtain ⟨p,hp⟩ := loop_defect x hl
  refine ⟨p,fun U ↦ ?_⟩
  rw [← hp A U]
  simpa only [inv_one] using pairDeficit_inv su2FundRep 1 (inFrame A x l k U)

set_option maxHeartbeats 1600000 in
-- Four products in the common frame and reduction of their error polynomial.
theorem signed_estimate_distinct (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (j : Fin 3) (v x : S) {l k d : Fin 4}
    (hlk : l ≠ k) (hld : l ≠ d) (hkd : k ≠ d)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    Estimate β (bianchiCost R) (cycleDiff v j x l k d) := by
  obtain ⟨p₂,h₂⟩ := loop_defect x hld
  obtain ⟨p₃,h₃⟩ := loop_defect (shiftSite4D x d) hlk
  obtain ⟨p₄,h₄⟩ := inverted_defect hkd x (site v x)
  obtain ⟨p₅,h₅⟩ := inverted_defect hld (shiftSite4D x k) (fun U ↦ site v x U * U (x,k))
  have a₁ := far_word he hm hb j v x hkd l hx (h l)
  have a₂ := WordBound.append he hm hb a₁ (near_word he hm hb R j v x hld)
    zero_lt_one p₂ (h₂ (site v x))
  have a₃ := WordBound.append he hm hb a₂ (far_word he hm hb j v x hlk d hx (h d))
    (by norm_num) p₃ (h₃ (fun U ↦ site v x U * U (x,d)))
  have a₄ := WordBound.append he hm hb a₃ (near_word he hm hb R j v x hkd).inv
    (by norm_num) p₄ h₄
  have a₅ := WordBound.append he hm hb a₄ (far_word he hm hb j v x hld k hx (h k)).inv
    (by norm_num) p₅ h₅
  convert a₅.error.neg using 1
  · unfold bianchiCost
    ring
  · funext U
    unfold cycleDiff
    rw [← actual_cube v x hlk hld hkd U,component_skew v j l d,component_skew v j l d]
    unfold component
    ring

theorem signed_estimate (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (j : Fin 3) (v x : S) (l k d : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    Estimate β (bianchiCost R) (cycleDiff v j x l k d) := by
  have hz : Estimate β (bianchiCost R) (fun _ : Ω ↦ (0 : ℝ)) := by
    refine ⟨continuous_const,fun q ↦ ?_⟩
    simpa using mul_nonneg (bianchiCost_nn R) thirdBound_nn
  by_cases hlk : l = k
  · subst k
    convert hz using 1
    funext U
    simp only [cycleDiff,component_diag,component_skew v j l d]
    ring
  by_cases hld : l = d
  · subst d
    convert hz using 1
    funext U
    simp only [cycleDiff,component_diag,component_skew v j l k]
    ring
  by_cases hkd : k = d
  · subst d
    convert hz using 1
    funext U
    simp only [cycleDiff,component_diag,component_skew v j l k]
    ring
  exact signed_estimate_distinct he hm hb j v x hlk hld hkd hx h

/-- After conditioning on the exterior of any ball, a cyclic difference
paired against any test face has a mean square controlled by the chart
side. No summation over the torus occurs in the constant. -/
theorem conditional_bianchi (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (j : Fin 3) (v x : S) (l k d : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M)
    (i : Fin 3) (q : P) (r : ℕ) (z : S) :
    β * (∫ W, (β * average β r z
      (fun U ↦ cycleDiff v j x l k d U * field (frame v) i q U) W) ^ 2 ∂law M β) ≤
        4 * bianchiCost R * thirdBound :=
  (signed_estimate he hm hb j v x l k d hx h).conditional hb v i q r z

end
end Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
