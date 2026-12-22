/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
import Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D
import Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
import Aperanton.AnnulusMeanSecondMomentBound4D

/-!
# Conditional divergence of the Wilson curvature in one axial frame

The same axial gauge is used at every face, for every row of the
conditional second moment. Translate the origin of the coordinates
freely. At a link in the interior of the chart, compare with a frame
that does not read this link. Replace the link by a path along three
sides of a plaquette before forming the frame, at the cost of exactly
one plaquette deficit.

Keep a positive linear combination of deficits at every step. The
sum of its weights is bounded by the square of the total length.
The axial tree identities compare a link with the identity by walking
back towards the tree. The mixed third moments control the mean square
cost of the frame change with no dependence on the number of links.

After multiplying the conditional curvature pairing by β, subtract
the incidence times the conditional character. Its squared mean error
is at most 9216 (8R + 5)² times the third moment bound divided by β.
Replacing the character by two adds the explicit second moment cost
in the final estimate. R is the side of the axial chart. The ball
radius r enters only through the requirement that the link be inside.
-/

namespace Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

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
  (current_difference conjugate_distance reverse_current)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

/-! ## Comparison by weighted plaquette deficits -/

local notation "δ" => pairDeficit su2FundRep
local notation "S" => Site4D N

def defect (p : P) (U : Ω) := 2 - face p U

omit [NeZero M] in
theorem defect_cont (p : P) : Continuous (defect p) := continuous_const.sub (face_cont p)

omit [NeZero M] in
theorem defect_nn (p : P) (U : Ω) : 0 ≤ defect p U :=
  sub_nonneg.mpr ((le_abs_self _).trans (su2_abs_charPlaq_le_two (plaquetteHolonomy4D U p)))

omit [NeZero M] in
theorem defect_dist (p : P) (U : Ω) : δ 1 (plaquetteHolonomy4D U p) = defect p U := by
  rw [pairDeficit_one_left]
  norm_num [defect,face]

/-- The squared pair distance is bounded by a positive linear
combination of the face deficits with total weight at most a². -/
def AreaBound (a : ℝ) (f g : Ω → G₂) : Prop :=
  ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ ∑ p, w p ≤ a ^ 2 ∧
    ∀ U, δ (f U) (g U) ≤ ∑ p, w p * defect p U

variable {a b : ℝ} {f g h : (Link4D (cube4 M) → SU2Group) → SU2Group}

theorem AreaBound.refl (a : ℝ) (f : Ω → G₂) : AreaBound a f f :=
  ⟨fun _ ↦ 0,fun _ ↦ le_rfl,by simpa using sq_nonneg a,fun _ ↦ by simp [pairDeficit_self]⟩

theorem AreaBound.of_face (p : P) (h : ∀ U, δ (f U) (g U) ≤ defect p U) :
    AreaBound 1 f g := by
  refine ⟨fun q ↦ if q = p then 1 else 0,fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    by simp,fun U ↦ by simpa using h U⟩

theorem AreaBound.mono (h : AreaBound a f g) (ha : 0 ≤ a) (hab : a ≤ b) : AreaBound b f g := by
  obtain ⟨w,h₁,h₂,h₃⟩ := h
  exact ⟨w,h₁,h₂.trans (pow_le_pow_left₀ ha hab 2),h₃⟩

theorem AreaBound.change (h : AreaBound a f g) {f' g' : Ω → G₂}
    (he : ∀ U, δ (f' U) (g' U) = δ (f U) (g U)) : AreaBound a f' g' := by
  obtain ⟨w,h₁,h₂,h₃⟩ := h
  exact ⟨w,h₁,h₂,fun U ↦ (he U).trans_le (h₃ U)⟩

theorem AreaBound.symm (h : AreaBound a f g) : AreaBound a g f :=
  h.change fun _ ↦ pairDeficit_comm _ _ _

theorem AreaBound.trans (h₁ : AreaBound a f g) (h₂ : AreaBound b g h) (ha : 0 < a) (hb : 0 < b) :
    AreaBound (a + b) f h := by
  obtain ⟨v,hv,hv',h₁'⟩ := h₁
  obtain ⟨w,hw,hw',h₂'⟩ := h₂
  let c := 1 + b / a
  let d := 1 + a / b
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨fun p ↦ c * v p + d * w p,
    fun p ↦ add_nonneg (mul_nonneg hc (hv p)) (mul_nonneg hd (hw p)),?_,fun U ↦ ?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left hv' hc)
      (mul_le_mul_of_nonneg_left hw' hd)).trans_eq ?_
    unfold c d
    field_simp
    ring
  have hδ := pairDeficit_triangle_weighted su2FundRep (div_pos hb ha)
    (τ := a / b) (by field_simp) (f U) (g U) (h U)
  refine hδ.trans ((add_le_add (mul_le_mul_of_nonneg_left (h₁' U) hc)
    (mul_le_mul_of_nonneg_left (h₂' U) hd)).trans_eq ?_)
  simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

theorem AreaBound.mul {f' g' : Ω → G₂} (h₁ : AreaBound a f g) (h₂ : AreaBound b f' g')
    (ha : 0 < a) (hb : 0 < b) :
    AreaBound (a + b) (fun U ↦ f U * f' U) (fun U ↦ g U * g' U) := by
  have h₃ : AreaBound a (fun U ↦ f U * f' U) (fun U ↦ g U * f' U) :=
    h₁.change fun _ ↦ pairDeficit_mul_right _ _ _ _
  exact h₃.trans (h₂.change fun _ ↦ pairDeficit_mul_left _ _ _ _) ha hb

/-! ## The axial links use only a sum of lengths -/

def axial (x : S) (U : Ω) := axialGaugeSite4D U x

def axialFrame (p : P) (U : Ω) := axial p.1 U

def link (x : S) (i : Fin 4) (U : Ω) := gaugeTransform4D (axialGaugeSite4D U) U (x,i)

def height (x : S) := ∑ i, (x i).val

theorem axial_tree (x : S) (i : Fin 4) (hi : (x i).val + 1 < M)
    (h : ∀ j, j < i → (x j).val = 0) (U : Ω) : link x i U = 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := axialGauge_tree_links_eq_one («N» := N) M (fun _ ↦ le_rfl) U
  fin_cases i
  · exact h₀ x hi
  · exact h₁ x (h _ (by decide)) hi
  · exact h₂ x (h _ (by decide)) (h _ (by decide)) hi
  exact h₃ x (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) hi

theorem preceding (x : S) (j : Fin 4) (hj : 0 < (x j).val) :
    ∃ y : S, x = shiftSite4D y j ∧ (y j).val + 1 < M ∧ height x = height y + 1 := by
  let n := (x j).val - 1
  have hn : n + 1 = (x j).val := Nat.sub_add_cancel hj
  have hm : n + 1 < M := hn.trans_lt (x j).val_lt
  let y : S := Function.update x j (n : ZMod (N j))
  have hy : (y j).val = n := by
    unfold y
    rw [Function.update_self,ZMod.val_natCast_of_lt (show n < N j from Nat.lt_of_succ_lt hm)]
  have he : x = shiftSite4D y j := by
    unfold shiftSite4D y
    rw [Function.update_self,Function.update_idem,← Nat.cast_add_one,hn,
      ZMod.natCast_zmod_val,Function.update_eq_self]
  refine ⟨y,he,by rwa [hy],?_⟩
  have hc (i) : (x i).val = (y i).val + (if i = j then 1 else 0) := by
    by_cases hi : i = j
    · subst i
      simp only [hy,↓reduceIte,hn]
    simp [y,hi]
  unfold height
  simp_rw [hc]
  rw [Finset.sum_add_distrib]
  simp

omit [NeZero M] in
theorem first_nonzero (x : S) (i : Fin 4) (h : ¬∀ j, j < i → (x j).val = 0) :
    ∃ j, j < i ∧ 0 < (x j).val ∧ ∀ k, k < j → (x k).val = 0 := by
  let A := Finset.univ.filter fun j ↦ j < i ∧ (x j).val ≠ 0
  push Not at h
  obtain ⟨u,hu,h'⟩ := h
  have ha : A.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,h'⟩⟩
  have hb := (Finset.mem_filter.mp (Finset.min'_mem A ha)).2
  refine ⟨_,hb.1,Nat.pos_of_ne_zero hb.2,fun k hk ↦ ?_⟩
  by_contra hn
  exact hk.not_ge (Finset.min'_le A k (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hk.trans hb.1,hn⟩))

theorem axial_step (y : S) {j i : Fin 4} (hji : j < i) (hj : (y j).val + 1 < M)
    (h : ∀ k, k < j → (y k).val = 0) :
    AreaBound 1 (link y i) (link (shiftSite4D y j) i) := by
  let p : P := (y,⟨(j,i),hji⟩)
  refine AreaBound.of_face p fun U ↦ ?_
  have hs : (shiftSite4D y i j).val + 1 < M := by
    rwa [shiftSite4D_coord_val_of_ne _ hji.ne]
  have hl (k) (hk : k < j) : (shiftSite4D y i k).val = 0 := by
    rw [shiftSite4D_coord_val_of_ne y (hk.trans hji).ne,h k hk]
  let V := gaugeTransform4D (axialGaugeSite4D U) U
  have hp : plaquetteHolonomy4D V p = link (shiftSite4D y j) i U * (link y i U)⁻¹ := by
    change link y j U * link (shiftSite4D y j) i U * (link (shiftSite4D y i) j U)⁻¹ *
      (link y i U)⁻¹ = _
    rw [axial_tree _ _ hj h,axial_tree _ _ hs hl]
    simp
  have hd : δ 1 (plaquetteHolonomy4D V p) = defect p U := by
    rw [defect_dist,defect,defect,face,face]
    unfold V
    rw [plaquetteHolonomy4D_gaugeTransform,charPlaq_conj]
  rw [← hd,hp,← pairDeficit_mul_right su2FundRep (link y i U)
    (link (shiftSite4D y j) i U) (link y i U)⁻¹,mul_inv_cancel]

theorem axial_length (x : S) (i : Fin 4) (hi : (x i).val + 1 < M) :
    AreaBound ((height x : ℝ) + 1) (fun _ ↦ 1) (link x i) := by
  suffices ∀ n : ℕ, ∀ x : S, height x = n → (x i).val + 1 < M →
      AreaBound ((n:ℝ) + 1) (fun _ ↦ 1) (link x i) from this _ x rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu hu'
    by_cases hn : ∀ j, j < i → (u j).val = 0
    · rw [show link u i = (fun _ ↦ 1) from funext (axial_tree u i hu' hn)]
      exact AreaBound.refl _ _
    obtain ⟨j,hj,hp,hl⟩ := first_nonzero u i hn
    obtain ⟨y,hy,hj',he⟩ := preceding u j hp
    rw [hy,shiftSite4D_coord_val_of_ne y hj.ne'] at hu'
    have ht (k) (hk : k < j) : (y k).val = 0 := by
      rw [← shiftSite4D_coord_val_of_ne y hk.ne,← hy,hl k hk]
    have h₁ := ih (height y) (by omega) y rfl hu'
    rw [hy,← hu,he,Nat.cast_add,Nat.cast_one]
    exact h₁.trans (axial_step y hj hj' ht) (by positivity) zero_lt_one

/-! ## Translating the axial gauge -/

omit [NeZero M] in
theorem shift_cont (v : S) : Continuous (fun U : Ω ↦ shiftConfig v U) := by
  refine continuous_pi fun e ↦ ?_
  obtain ⟨x,i⟩ := e
  have h (U : Ω) : shiftConfig v U (x,i) = U (x - v,i) := by
    simpa only [sub_add_cancel] using shiftConfig_apply v U (x - v) i
  simp_rw [h]
  exact continuous_apply _

theorem AreaBound.shift (h : AreaBound a f g) (v : S) :
    AreaBound a (fun U ↦ f (shiftConfig v U)) (fun U ↦ g (shiftConfig v U)) := by
  obtain ⟨w,h₁,h₂,h₃⟩ := h
  let E := plaqShiftEquiv v
  refine ⟨fun p ↦ w (E p),fun p ↦ h₁ _,(Equiv.sum_comp E w).trans_le h₂,fun U ↦ ?_⟩
  refine (h₃ _).trans_eq ?_
  rw [← Equiv.sum_comp E (fun p ↦ w p * defect p (shiftConfig v U))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hx : defect (E p) (shiftConfig v U) = defect p U := by
    change 2 - χ (plaquetteHolonomy4D (shiftConfig v U) (p.1 + v,p.2)) = _
    rw [plaquetteHolonomy4D_shiftConfig]
    rfl
  rw [hx]

omit [NeZero M] in
theorem leg_cont (x : S) (i : Fin 4) (n : ℕ) :
    Continuous (fun U : Ω ↦ axialLegProd4D U x i n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

omit [NeZero M] in
theorem axial_cont (x : S) : Continuous (axial x) :=
  (((leg_cont _ _ _).mul (leg_cont _ _ _)).mul (leg_cont _ _ _)).mul (leg_cont _ _ _)

def site (v x : S) (U : Ω) := axial (x + v) (shiftConfig v U)

def frame (v : S) (p : P) := site v p.1

omit [NeZero M] in
theorem site_cont (v x : S) : Continuous (site v x) := (axial_cont _).comp (shift_cont v)

omit [NeZero M] in
theorem frame_cont (v : S) (p : P) : Continuous (frame v p) := site_cont _ _

theorem adjacent (v x : S) (i : Fin 4) (hi : ((x + v) i).val + 1 < M) :
    AreaBound ((height (x + v) : ℝ) + 1) (site v x)
      (fun U ↦ site v (shiftSite4D x i) U * (U (x,i))⁻¹) := by
  refine ((axial_length (x + v) i hi).shift v).symm.change fun U ↦ ?_
  dsimp only [link,gaugeTransform4D,site,axial]
  rw [shiftSite4D_add,shiftConfig_apply]
  rw [← pairDeficit_mul_right su2FundRep (axialGaugeSite4D (shiftConfig v U) (x + v))
    (axialGaugeSite4D (shiftConfig v U) (shiftSite4D x i + v) * (U (x,i))⁻¹) (U (x,i))]
  rw [inv_mul_cancel_right]
  rw [← pairDeficit_mul_right su2FundRep _ (axialGaugeSite4D
    (shiftConfig v U) (shiftSite4D x i + v)) (axialGaugeSite4D
      (shiftConfig v U) (shiftSite4D x i + v))⁻¹,mul_inv_cancel]

theorem legs_close {A B : Ω → Ω} (hab : ∀ e : L, AreaBound 1 (fun U ↦ A U e) (fun U ↦ B U e))
    (x : S) (i : Fin 4) (n : ℕ) :
    AreaBound ((n:ℝ)+1) (fun U ↦ axialLegProd4D (A U) x i n)
      (fun U ↦ axialLegProd4D (B U) x i n) := by
  induction n with
  | zero => exact AreaBound.refl _ _
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.mul (hab _) (by positivity) zero_lt_one

theorem frames_close {A B : Ω → Ω} (hab : ∀ e : L, AreaBound 1 (fun U ↦ A U e) (fun U ↦ B U e))
    (x v : S) :
    AreaBound ((height (x + v) : ℝ) + 4) (fun U ↦ site v x (A U)) (fun U ↦ site v x (B U)) := by
  let X (U : Ω) := shiftConfig v (A U)
  let Y (U : Ω) := shiftConfig v (B U)
  have hxy (e : L) : AreaBound 1 (fun U ↦ X U e) (fun U ↦ Y U e) := by
    obtain ⟨y,i⟩ := e
    have h (U : Ω) : shiftConfig v U (y,i) = U (y - v,i) := by
      simpa only [sub_add_cancel] using shiftConfig_apply v U (y - v) i
    unfold X Y
    simp_rw [h]
    exact hab _
  let y := x + v
  have ht : (height (x + v) : ℝ) + 4 =
      (((((y 3).val:ℝ) + 1) + ((y 2).val + 1)) + ((y 1).val + 1)) + ((y 0).val + 1) := by
    dsimp only [height,y]
    rw [Fin.sum_univ_four]
    push_cast
    ring
  rw [ht]
  exact (((legs_close hxy _ 3 (y 3).val).mul (legs_close hxy _ 2 (y 2).val)
    (by positivity) (by positivity)).mul (legs_close hxy _ 1 (y 1).val)
    (by positivity) (by positivity)).mul (legs_close hxy _ 0 (y 0).val)
    (by positivity) (by positivity)

/-! ## Replacing the varied link by a path along three sides -/

def Bypass (e : L) (p : P) : Prop := e = first p ∨ e = fourth p

omit [NeZero M] in
theorem bypass_exists (e : L) : ∃ p : P, Bypass e p := by
  obtain ⟨x,i⟩ := e
  by_cases h : i < 3
  · exact ⟨(x,⟨(i,3),h⟩),Or.inl rfl⟩
  have hi : 0 < i := by omega
  exact ⟨(x,⟨(0,i),hi⟩),Or.inr rfl⟩

def repair (e : L) (p : P) (U : Ω) :=
  if e = first p then (plaquetteHolonomy4D U p)⁻¹ else plaquetteHolonomy4D U p

def erase (e : L) (p : P) (U : Ω) := linkMul e (repair e p U) U

omit [NeZero M] in
theorem erase_cont (e : L) (p : P) : Continuous (erase e p) := by
  apply link_cont
  unfold repair
  split_ifs
  · exact (continuous_plaquetteHolonomy4D _ _).inv
  exact continuous_plaquetteHolonomy4D _ _

omit [NeZero M] in
theorem erase_fixed (hm : 2 ≤ M) {e : L} {p : P} (hp : Bypass e p) :
    Fixed e (erase e p) := by
  intro v U
  rw [erase,erase,linkMul_linkMul]
  have ht : repair e p (linkMul e v U) * v = repair e p U := by
    rcases hp with rfl | rfl
    · unfold repair first
      simp only [↓reduceIte,
        Aperanton.PlaquetteSliceCumulant4D.plaquetteHolonomy4D_linkMul_first p hm]
      group
    have hn := (sides_distinct hm p).2.2.1.symm
    unfold repair
    rw [ite_eq_right hn,ite_eq_right hn]
    unfold fourth
    rw [Aperanton.PlaquetteSliceCumulant4D.plaquetteHolonomy4D_linkMul_fourth p hm]
    group
  rw [ht]

theorem erase_close (e : L) (p : P) (l : L) :
    AreaBound 1 (fun U : Ω ↦ U l) (fun U ↦ erase e p U l) := by
  by_cases hl : l = e
  · subst l
    refine AreaBound.of_face p fun U ↦ ?_
    simp only [erase,linkMul,↓reduceIte]
    have hx : δ (U e) (repair e p U * U e) = δ 1 (repair e p U) := by
      simpa only [one_mul] using pairDeficit_mul_right su2FundRep 1 (repair e p U) (U e)
    rw [hx,← defect_dist]
    unfold repair
    split_ifs
    · simpa only [inv_one] using (pairDeficit_inv su2FundRep 1 (plaquetteHolonomy4D U p)).le
    exact le_rfl
  simp only [erase,linkMul,ite_eq_right hl]
  exact AreaBound.refl _ _

def fixedSite (v : S) (e : L) (p : P) (U : Ω) := site v e.1 (erase e p U)

def fixedFrames (v : S) (e : L) (p q : P) (U : Ω) := frame v q (erase e p U)

def adapted (v : S) (e : L) (p : P) :=
  baseFrame e (fixedSite v e p) (fixedFrames v e p)

omit [NeZero M] in
theorem fixedSite_cont (v : S) (e : L) (p : P) : Continuous (fixedSite v e p) :=
  (site_cont _ _).comp (erase_cont e p)

omit [NeZero M] in
theorem fixedFrames_cont (v : S) (e : L) (p q : P) : Continuous (fixedFrames v e p q) :=
  (frame_cont _ _).comp (erase_cont e p)

theorem adapted_cont (v : S) (e : L) (p q : P) : Continuous (adapted v e p q) :=
  baseFrame_cont e (fixedSite_cont v e p) (fixedFrames_cont v e p) q

omit [NeZero M] in
theorem site_fixed (hm : 2 ≤ M) (v : S) {e : L} {p : P} (hp : Bypass e p) :
    Fixed e (fixedSite v e p) := by
  intro c U
  unfold fixedSite
  rw [erase_fixed hm hp]

omit [NeZero M] in
theorem frames_fixed (hm : 2 ≤ M) (v : S) {e : L} {p : P} (hp : Bypass e p) (q : P) :
    Fixed e (fixedFrames v e p q) := by
  intro c U
  unfold fixedFrames
  rw [erase_fixed hm hp]

/-! ## One frame for an entire box -/

def inside (v : S) (R : ℕ) (e : L) :=
  ∀ i : Fin 4, 0 < ((e.1 + v) i).val ∧ ((e.1 + v) i).val < R

omit [NeZero M] in
theorem height_le {x : S} {R : ℕ} (hx : inBox4D R x) :
    (height x : ℝ) ≤ 4 * (R : ℝ) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hx i).le)
  have hn : height x ≤ 4 * R := by simpa [height] using hh
  exact_mod_cast hn

theorem step_inside {v x : S} {R : ℕ} {i j : Fin 4}
    (h : inside v R (shiftSite4D x i, j)) :
    inBox4D R (x + v) ∧ ((x + v) i).val + 1 < M := by
  have he (a : Fin 4) :
      0 < (shiftSite4D (x + v) i a).val ∧ (shiftSite4D (x + v) i a).val < R := by
    rw [shiftSite4D_add]
    exact h a
  have hi : ((x + v) i).val + 1 < M := by
    have h₁ := (he i).1
    have h₂ : ((x + v) i).val < M := ((x + v) i).val_lt
    by_contra hn
    have h₃ : ((x + v) i).val + 1 = M := by omega
    simp only [shiftSite4D,Function.update_self,ZMod.val_add,ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod,h₃] at h₁
    change 0 < M % M at h₁
    simp at h₁
  refine ⟨fun a ↦ ?_,hi⟩
  have h₁ := (he a).2
  by_cases ha : a = i
  · subst a
    rw [shiftSite4D_coord_val_of_lt _ _ hi] at h₁
    exact (Nat.lt_succ_self _).trans h₁
  rwa [shiftSite4D_coord_val_of_ne _ ha] at h₁

omit [NeZero M] in
theorem inside_base {v : S} {R : ℕ} {e : L} (h : inside v R e) :
    inBox4D R (e.1 + v) := fun i ↦ (h i).2

theorem face_base {v : S} {R : ℕ} {e : L} (h : inside v R e)
    {q : P} (hq : q ∈ linkStaplePlaquettes N e) :
    inBox4D R (q.1 + v) := by
  rcases (Finset.mem_filter.mp hq).2 with rfl | rfl | rfl | rfl
  · exact inside_base h
  · exact (step_inside h).1
  · exact (step_inside h).1
  exact inside_base h

def lengthBound (R : ℕ) := 8 * (R : ℝ) + 5

theorem length_nn (R : ℕ) : 0 ≤ lengthBound R := by unfold lengthBound; positivity

theorem frame_close {v : S} {R : ℕ} {e : L} (h : inside v R e)
    (p q : P) (hq : inBox4D R (q.1 + v)) :
    AreaBound (lengthBound R) (frame v q) (adapted v e p q) := by
  have hc (x : S) (hx : inBox4D R (x + v)) :
      AreaBound (4 * (R:ℝ) + 4) (site v x) (fun U ↦ site v x (erase e p U)) :=
    (frames_close (A := id) (B := erase e p) (erase_close e p) x v).mono
      (by positivity) (add_le_add_left (height_le hx) _)
  have hg : AreaBound (4 * (R:ℝ) + 4) (site v e.1) (fixedSite v e p) := hc _ (inside_base h)
  have hd (i j : Fin 4) (he : e = (shiftSite4D q.1 i,j)) :
      AreaBound (lengthBound R) (frame v q) (fun U ↦ fixedSite v e p U * (U (q.1,i))⁻¹) := by
    have h' := (step_inside (show inside v R (shiftSite4D q.1 i,j) from he ▸ h)).2
    have ha := adjacent v q.1 i h'
    have hs : AreaBound (4 * (R:ℝ) + 4) (fun U ↦ site v (shiftSite4D q.1 i) U * (U (q.1,i))⁻¹)
        (fun U ↦ fixedSite v e p U * (U (q.1,i))⁻¹) := by
      refine hg.change fun U ↦ ?_
      rw [pairDeficit_mul_right,he]
    exact (ha.trans hs (by positivity) (by positivity)).mono (by positivity)
      (by unfold lengthBound; linarith only [height_le hq])
  have hmono : 4 * (R:ℝ) + 4 ≤ lengthBound R := by
    unfold lengthBound
    linarith only [show 0 ≤ (R:ℝ) by positivity]
  by_cases hm : q ∈ linkStaplePlaquettes N e
  · by_cases hB : e = sideB q
    · have ht : adapted v e p q = fun U ↦ fixedSite v e p U * (U (first q))⁻¹ := by
        funext U
        simp only [adapted,baseFrame,ite_eq_left hm,ite_eq_left hB]
      rw [ht]
      exact hd q.2.1.1 q.2.1.2 hB
    by_cases hC : e = sideC q
    · have ht : adapted v e p q = fun U ↦ fixedSite v e p U * (U (fourth q))⁻¹ := by
        funext U
        simp only [adapted,baseFrame,ite_eq_left hm,ite_eq_right hB,ite_eq_left hC]
      rw [ht]
      exact hd q.2.1.2 q.2.1.1 hC
    have hy : e.1 = q.1 := by
      rcases (Finset.mem_filter.mp hm).2 with h₁ | h₁ | h₁ | h₁
      · exact congrArg Prod.fst h₁.symm
      · exact (hB h₁.symm).elim
      · exact (hC h₁.symm).elim
      exact congrArg Prod.fst h₁.symm
    have ht : adapted v e p q = fixedSite v e p := by
      funext U
      simp only [adapted,baseFrame,ite_eq_left hm,ite_eq_right hB,ite_eq_right hC]
    rw [ht]
    exact (hg.change (f' := frame v q) (g' := fixedSite v e p) fun U ↦ by
      unfold frame
      rw [hy]).mono (by positivity) hmono
  have ht : adapted v e p q = fixedFrames v e p q := by
    funext U
    simp only [adapted,baseFrame,ite_eq_right hm]
  rw [ht]
  exact (hc q.1 hq).mono (by positivity) hmono

/-! ## Error from using a single frame in the quadratic pairing -/

variable {B C : Plaquette4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → SU2Group}
  {β : ℝ}

omit [NeZero M] in
theorem field_square (B : P → Ω → G₂) (i : Fin 3) (p : P) (U : Ω) :
    field B i p U ^ 2 ≤ 4 * defect p U := by
  let H := plaquetteHolonomy4D U p
  have hi : field B i p U ^ 2 ≤ power (B p U) H :=
    Finset.single_le_sum (f := fun j ↦ reading (B p U) j H ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hx := split (B p U) H
  change _ ≤ 4 * (2 - χ H)
  linarith only [hi,hx,sq_nonneg (2 - χ H)]

omit [NeZero M] in
theorem field_distance (B C : P → Ω → G₂) (i : Fin 3) (p : P) (U : Ω) :
    (field B i p U - field C i p U) ^ 2 ≤ 16 * δ (B p U) (C p U) * defect p U := by
  have h := current_difference su2FundRep ((B p U)⁻¹ * axis i * B p U)
    ((C p U)⁻¹ * axis i * C p U) (plaquetteHolonomy4D U p)⁻¹
  have ht : δ 1 (plaquetteHolonomy4D U p)⁻¹ = defect p U := by
    simpa only [inv_one,defect_dist] using pairDeficit_inv su2FundRep 1 (plaquetteHolonomy4D U p)
  rw [ht] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (defect_nn _ _))
  linarith only [conjugate_distance su2FundRep (B p U) (C p U) (axis i)]

def changePair (B C : P → Ω → G₂) (i : Fin 3) (p q : P) (U : Ω) :=
  field B i p U * field B i q U - field C i p U * field C i q U

omit [NeZero M] in
theorem changePair_cont (hB : ∀ p, Continuous (B p)) (hC : ∀ p, Continuous (C p))
    (i : Fin 3) (p q : P) : Continuous (changePair B C i p q) :=
  ((field_cont hB i p).mul (field_cont hB i q)).sub ((field_cont hC i p).mul (field_cont hC i q))

omit [NeZero M] in
theorem changePair_square (B C : P → Ω → G₂) (i : Fin 3) (p q : P) (U : Ω) :
    changePair B C i p q U ^ 2 ≤
      128 * (δ (B p U) (C p U) + δ (B q U) (C q U)) * defect p U * defect q U := by
  have hp := mul_le_mul (field_distance B C i p U) (field_square B i q U)
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pairDeficit_nonneg _ _ _))
      (defect_nn _ _))
  have hq := mul_le_mul (field_distance B C i q U) (field_square C i p U)
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pairDeficit_nonneg _ _ _))
      (defect_nn _ _))
  have h := sq_nonneg ((field B i p U - field C i p U) * field B i q U -
    (field B i q U - field C i q U) * field C i p U)
  unfold changePair
  linarith only [hp,hq,h]

def thirdBound := 3125 / (4 * Real.exp 1 ^ 3)

theorem thirdBound_nn : 0 ≤ thirdBound := by unfold thirdBound; positivity

theorem third_moment {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p : P) :
    (∫ U, (β * defect p U) ^ 3 ∂law M β) ≤ thirdBound := by
  have hc : Continuous (fun U ↦ (β * defect p U) ^ 3) :=
    (continuous_const.mul (defect_cont p)).pow 3
  rw [full β hc]
  exact (su2_plaquette_moment_bound_4D («N» := N) (p := p) p.2.1.1 (Or.inl rfl)
    he hm hb 3).trans_eq (by unfold thirdBound; push_cast; ring)

theorem mixed_third {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p q l : P) :
    (∫ U, β ^ 3 * defect p U * defect q U * defect l U ∂law M β) ≤ thirdBound := by
  let A (p : P) (U : Ω) := (β * defect p U) ^ 3
  let F (U : Ω) := β ^ 3 * defect p U * defect q U * defect l U
  have hc (t : P) : Continuous (A t) := (continuous_const.mul (defect_cont t)).pow 3
  have hi (t) := integrable β (hc t)
  have hf : Continuous F :=
    ((continuous_const.mul (defect_cont p)).mul (defect_cont q)).mul (defect_cont l)
  have hj : Integrable (fun U ↦ A p U + A q U) (law M β) := (hi p).add (hi q)
  have hk : ∀ U, 3 * F U ≤ (A p U + A q U) + A l U := by
    intro U
    let x := β * defect p U
    let y := β * defect q U
    let z := β * defect l U
    have hx : 0 ≤ x := mul_nonneg hb.le (defect_nn p U)
    have hy : 0 ≤ y := mul_nonneg hb.le (defect_nn q U)
    have hz : 0 ≤ z := mul_nonneg hb.le (defect_nn l U)
    have h := mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
      (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z))) (sq_nonneg (z-x)))
    unfold x y z at h
    unfold F A
    linarith only [h]
  have hk' : (∫ U, 3 * F U ∂law M β) ≤ ∫ U, (A p U + A q U) + A l U ∂law M β :=
    integral_mono ((integrable β hf).const_mul 3) (hj.add (hi l)) hk
  rw [integral_const_mul,integral_add hj (hi l),integral_add (hi p) (hi q)] at hk'
  have hh (t : P) : (∫ U, A t U ∂law M β) ≤ thirdBound := third_moment he hm hb t
  change (∫ U, F U ∂law M β) ≤ _
  linarith only [hk',hh p,hh q,hh l]

def cost (β : ℝ) (f g : Ω → G₂) (p q : P) (U : Ω) :=
  β ^ 3 * δ (f U) (g U) * defect p U * defect q U

omit [NeZero M] in
theorem cost_cont (β : ℝ) (hf : Continuous f) (hg : Continuous g) (p q : P) :
    Continuous (cost β f g p q) := by
  have h : Continuous (fun U ↦ δ (f U) (g U)) :=
    continuous_const.sub ((continuous_charPlaq G₂ su2FundRep).comp (hf.inv.mul hg))
  exact ((continuous_const.mul h).mul (defect_cont p)).mul (defect_cont q)

theorem cost_bound {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hf : Continuous f) (hg : Continuous g) (h : AreaBound a f g) (p q : P) :
    (∫ U, cost β f g p q U ∂law M β) ≤ a ^ 2 * thirdBound := by
  obtain ⟨w,hw,hs,hc⟩ := h
  let Z (l : P) (U : Ω) := β ^ 3 * defect l U * defect p U * defect q U
  have hz (l) : Continuous (Z l) :=
    ((continuous_const.mul (defect_cont l)).mul (defect_cont p)).mul (defect_cont q)
  have hi (l) : Integrable (fun U ↦ w l * Z l U) (law M β) :=
    (integrable β (hz l)).const_mul _
  have hh (U : Ω) : cost β f g p q U ≤ ∑ l, w l * Z l U := by
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc U) (pow_nonneg hb.le 3)) (defect_nn p U)) (defect_nn q U)
    refine h'.trans_eq ?_
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by unfold Z; ring
  have ht : Integrable (fun U ↦ ∑ l, w l * Z l U) (law M β) :=
    integrable_finsetSum _ fun l _ ↦ hi l
  refine (integral_mono (integrable β (cost_cont β hf hg p q)) ht hh).trans ?_
  rw [integral_finsetSum _ (fun l _ ↦ hi l)]
  refine le_trans (b := (∑ l, w l) * thirdBound) ?_
    (mul_le_mul_of_nonneg_right hs thirdBound_nn)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mixed_third he hm hb l p q) (hw l)

theorem changePair_bound {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (hC : ∀ p, Continuous (C p))
    (i : Fin 3) {p q : P} (hp : AreaBound a (B p) (C p)) (hq : AreaBound a (B q) (C q)) :
    (∫ U, β ^ 3 * changePair B C i p q U ^ 2 ∂law M β) ≤
      256 * a ^ 2 * thirdBound := by
  let F := changePair B C i p q
  let X (l : P) := cost β (B l) (C l) p q
  have hf : Continuous F := changePair_cont hB hC i p q
  have hx (l) : Continuous (X l) := cost_cont β (hB l) (hC l) p q
  have hu : Integrable (fun U ↦ X p U + X q U) (law M β) :=
    (integrable β (hx p)).add (integrable β (hx q))
  have hh (U) : β ^ 3 * F U ^ 2 ≤ 128 * (X p U + X q U) :=
    (mul_le_mul_of_nonneg_left (changePair_square B C i p q U)
      (pow_nonneg hb.le 3)).trans_eq (by unfold X cost; ring)
  have hi : Integrable (fun U ↦ β ^ 3 * F U ^ 2) (law M β) :=
    (integrable β (show Continuous (fun U ↦ F U ^ 2) from hf.pow 2)).const_mul _
  refine (integral_mono hi (hu.const_mul 128) hh).trans ?_
  rw [integral_const_mul,integral_add (integrable β (hx p)) (integrable β (hx q))]
  have h (l : P) (hl : AreaBound a (B l) (C l)) :
      (∫ U, X l U ∂law M β) ≤ a ^ 2 * thirdBound :=
    cost_bound he hm hb (hB l) (hC l) hl p q
  linarith only [h p hp,h q hq]

/-! ## The divergence estimate for any fixed exterior radius -/

def flux (e : L) (B : P → Ω → G₂) (i : Fin 3) (q : P) (U : Ω) :=
  field B i q U * row e B i U

theorem flux_cont (e : L) (hB : ∀ p, Continuous (B p)) (i : Fin 3) (q : P) :
    Continuous (flux e B i q) :=
  (field_cont hB i q).mul (continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (field_cont hB i p))

theorem flux_difference (e : L) (B C : P → Ω → G₂) (i : Fin 3) (q : P) (U : Ω) :
    flux e B i q U - flux e C i q U =
      ∑ p ∈ linkStaplePlaquettes N e, incidence e p * changePair B C i p q U := by
  unfold flux row divergence
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (linkStaplePlaquettes N e))
    (f := fun p ↦ incidence e p * changePair B C i p q U)
    (fun p _ hp ↦ by rw [incidence,ite_eq_right hp,zero_mul])).symm
  exact Finset.sum_congr rfl fun p _ ↦ by unfold changePair; ring

theorem flux_square (hm : 2 ≤ M) (e : L) (B C : P → Ω → G₂) (i : Fin 3) (q : P) (U : Ω) :
    (flux e B i q U - flux e C i q U) ^ 2 ≤
      6 * ∑ p ∈ linkStaplePlaquettes N e, changePair B C i p q U ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (linkStaplePlaquettes N e) (incidence e)
    (fun p ↦ changePair B C i p q U)
  have hu : ∑ p ∈ linkStaplePlaquettes N e, incidence e p ^ 2 = 6 := by
    rw [Finset.sum_congr rfl (fun p hp ↦ incidence_sq hp),Finset.sum_const,nsmul_eq_mul,
      card_linkStaplePlaquettes («N» := N) (fun _ ↦ hm)]
    norm_num
  rw [flux_difference]
  rwa [hu] at h

def fluxBound (R : ℕ) := 9216 * lengthBound R ^ 2 * thirdBound

theorem flux_error {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {v : S} {R : ℕ} {e : L} (h : inside v R e) (p : P) (i : Fin 3)
    {q : P} (hq : inBox4D R (q.1 + v)) :
    (∫ U, β ^ 3 * (flux e (frame v) i q U - flux e (adapted v e p) i q U) ^ 2 ∂law M β) ≤
      fluxBound R := by
  let A := frame v
  let D := adapted v e p
  let Y (l : P) (U : Ω) := β ^ 3 * changePair A D i l q U ^ 2
  let F (U : Ω) := β ^ 3 * (flux e A i q U - flux e D i q U) ^ 2
  have ha : ∀ p, Continuous (A p) := frame_cont v
  have hd : ∀ p, Continuous (D p) := adapted_cont _ _ _
  have hf : Continuous F := continuous_const.mul (((flux_cont e ha i q).sub
    (flux_cont e hd i q)).pow 2)
  have hy (l) : Continuous (Y l) :=
    continuous_const.mul ((changePair_cont ha hd i l q).pow 2)
  have h₂ : 2 ≤ M := by omega
  have h₁ (U) : F U ≤ 6 * ∑ l ∈ linkStaplePlaquettes N e, Y l U := by
    unfold F Y
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (flux_square h₂ e A D i q U) (by positivity)
  have ht : Continuous (fun U ↦ ∑ l ∈ linkStaplePlaquettes N e, Y l U) :=
    continuous_finsetSum _ fun l _ ↦ hy l
  refine (integral_mono (integrable β hf) ((integrable β ht).const_mul 6) h₁).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun l _ ↦ integrable β (hy l))]
  have hl (l) (hl : l ∈ linkStaplePlaquettes N e) :
      (∫ U, Y l U ∂law M β) ≤ 256 * lengthBound R ^ 2 * thirdBound :=
    changePair_bound he hm hb ha hd i (frame_close h p l (face_base h hl)) (frame_close h p q hq)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl) (by norm_num : (0 : ℝ) ≤ 6)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,card_linkStaplePlaquettes («N» := N) (fun _ ↦ h₂)]
  unfold fluxBound
  push_cast
  ring

def average (β : ℝ) (r : ℕ) (z : S) (F : Ω → ℝ) :=
  ballCondExpect G₂ χ β M r z F

theorem avg_cont (β : ℝ) (r : ℕ) (z : S) {F : Ω → ℝ} (hF : Continuous F) :
    Continuous (average β r z F) :=
  (continuous_ballCondExpect G₂ (continuous_charPlaq G₂ su2FundRep) β M r z hF).2

theorem avg_square (β : ℝ) (r : ℕ) (z : S) {F : Ω → ℝ} (hF : Continuous F) (c : ℝ) :
    (∫ W, (average β r z F W - c) ^ 2 ∂law M β) ≤ ∫ U, (F U - c) ^ 2 ∂law M β := by
  have hl : Continuous (fun W ↦ (average β r z F W - c) ^ 2) :=
    ((avg_cont β r z hF).sub continuous_const).pow 2
  have hr : Continuous (fun U ↦ (F U - c) ^ 2) := (hF.sub continuous_const).pow 2
  rw [full β hl,full β hr]
  exact ymExpect4D_sq_ballCondExpect_sub_const_le G₂ (continuous_charPlaq G₂ su2FundRep)
    β z hF c

def remainder (β : ℝ) (r : ℕ) (z v : S) (e : L) (i : Fin 3) (q : P) (W : Ω) :=
  β * average β r z (flux e (frame v) i q) W - incidence e q * average β r z (face q) W

theorem remainder_eq (hm : 2 ≤ M) (β : ℝ) (z v : S) {e : L} (he : ballLinkPred M r z e)
    {p : P} (hp : Bypass e p) (i : Fin 3) (q : P) (W : Ω) :
    remainder β r z v e i q W =
      β * average β r z (fun U ↦ flux e (frame v) i q U - flux e (adapted v e p) i q U) W := by
  have h := contact_identity hm β z he W (fixedSite_cont v e p) (site_fixed hm v hp)
    (fixedFrames_cont v e p) (fun l _ ↦ frames_fixed hm v hp l) i q
  let X := flux e (frame v) i q
  let Y := flux e (adapted v e p) i q
  have hx : Continuous X := flux_cont e (frame_cont v) i q
  have hy : Continuous Y := flux_cont e (adapted_cont v e p) i q
  have hc := continuous_charPlaq G₂ su2FundRep
  have hi := (ballCondExpect_eq_integral_gibbs G₂ hc β M r z W).2 Y hy
  have heq : β * average β r z Y W = incidence e q * average β r z (face q) W := by
    unfold average
    rw [← hi]
    exact h
  change β * average β r z X W - _ =
    β * average β r z (fun U ↦ X U - Y U) W
  rw [← heq]
  unfold average
  rw [NestedBallConditionalTowerLaw4D.ballCondExpect_sub G₂ hc β (r := r) z hx hy,mul_sub]

/-- The mean squared remainder of the signed divergence equation in
the translated axial gauge, multiplied by β, costs only a quadratic
polynomial in the chart side. All exteriors use this same chart. -/
theorem axial_divergence {m : ℕ} (hM : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (z : S) {v : S} {R : ℕ} {e : L} (he : ballLinkPred M r z e) (h : inside v R e)
    (i : Fin 3) {q : P} (hq : inBox4D R (q.1 + v)) :
    β * (∫ W, remainder β r z v e i q W ^ 2 ∂law M β) ≤ fluxBound R := by
  obtain ⟨p,hp⟩ := bypass_exists e
  let F (U : Ω) := flux e (frame v) i q U - flux e (adapted v e p) i q U
  have hf : Continuous F := (flux_cont e (frame_cont v) i q).sub
    (flux_cont e (adapted_cont v e p) i q)
  have ht := avg_square β r z hf 0
  simp only [sub_zero] at ht
  have hr (W : Ω) : remainder β r z v e i q W = β * average β r z F W :=
    remainder_eq (by omega) β z v he hp i q W
  simp_rw [hr,mul_pow]
  rw [integral_const_mul,← mul_assoc,← pow_succ']
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hb.le 3)).trans ?_
  rw [← integral_const_mul]
  exact flux_error hM hm hb h p i hq

def flatError (β : ℝ) (r : ℕ) (z v : S) (e : L) (i : Fin 3) (q : P) (W : Ω) :=
  β * average β r z (flux e (frame v) i q) W - 2 * incidence e q

theorem flatError_cont (β : ℝ) (r : ℕ) (z v : S) (e : L) (i : Fin 3) (q : P) :
    Continuous (flatError β r z v e i q) :=
  (continuous_const.mul (avg_cont β r z (flux_cont e (frame_cont v) i q))).sub continuous_const

theorem face_second {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (r : ℕ) (z : S) (q : P) :
    β ^ 2 * (∫ W, (average β r z (face q) W - 2) ^ 2 ∂law M β) ≤ 64 / Real.exp 1 ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (avg_square β r z (face_cont q) 2) (sq_nonneg β)).trans ?_
  rw [← integral_const_mul]
  have heq : (fun U ↦ β ^ 2 * (face q U - 2) ^ 2) = fun U ↦ (β * defect q U) ^ 2 := by
    funext U
    unfold defect
    ring
  have hc : Continuous (fun U ↦ (β * defect q U) ^ 2) :=
    (continuous_const.mul (defect_cont q)).pow 2
  rw [heq,full β hc]
  exact (su2_plaquette_moment_bound_4D («N» := N) (p := q) q.2.1.1 (Or.inl rfl)
    he hm hb 2).trans_eq (by push_cast; ring)

theorem flat_bound {m : ℕ} (hM : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (z : S) {v : S} {R : ℕ} {e : L} (he : ballLinkPred M r z e) (h : inside v R e)
    (i : Fin 3) {q : P} (hq : inBox4D R (q.1 + v)) :
    β ^ 2 * (∫ W, flatError β r z v e i q W ^ 2 ∂law M β) ≤
      2 * β * fluxBound R + 128 / Real.exp 1 ^ 2 := by
  let F := flatError β r z v e i q
  let Y := remainder β r z v e i q
  let D (W : Ω) := average β r z (face q) W - 2
  have hf : Continuous (fun W ↦ F W ^ 2) := (flatError_cont _ _ _ _ _ _ _).pow 2
  have hy : Continuous (fun W ↦ Y W ^ 2) :=
    ((continuous_const.mul (avg_cont β r z (flux_cont e (frame_cont v) i q))).sub
      (continuous_const.mul (avg_cont β r z (face_cont q)))).pow 2
  have hd : Continuous (fun W ↦ D W ^ 2) :=
    ((avg_cont β r z (face_cont q)).sub continuous_const).pow 2
  have hs : incidence e q ^ 2 ≤ 1 := by
    unfold incidence
    split_ifs <;> norm_num
  have ht (W : Ω) : F W ^ 2 ≤ 2 * Y W ^ 2 + 2 * D W ^ 2 := by
    have he' : F W = Y W + incidence e q * D W := by
      unfold F Y D flatError remainder
      ring
    rw [he']
    linarith only [sq_nonneg (Y W - incidence e q * D W),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (D W))]
  have hu : (∫ W, F W ^ 2 ∂law M β) ≤ ∫ W, 2 * Y W ^ 2 + 2 * D W ^ 2 ∂law M β :=
    integral_mono (integrable β hf)
      (((integrable β hy).const_mul _).add ((integrable β hd).const_mul _)) ht
  rw [integral_add ((integrable β hy).const_mul _) ((integrable β hd).const_mul _),
    integral_const_mul,integral_const_mul] at hu
  have h₁ : β * (∫ W, Y W ^ 2 ∂law M β) ≤ fluxBound R :=
    axial_divergence hM hm hb z he h i hq
  have h₂ : β ^ 2 * (∫ W, D W ^ 2 ∂law M β) ≤ 64 / Real.exp 1 ^ 2 :=
    face_second hM hm hb r z q
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg β)).trans ?_
  refine le_trans (b := 2 * β * fluxBound R + 2 * (64 / Real.exp 1 ^ 2))
    ?_ (le_of_eq (by ring))
  linarith only [mul_le_mul_of_nonneg_left h₁ hb.le,h₂]

end
end Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
