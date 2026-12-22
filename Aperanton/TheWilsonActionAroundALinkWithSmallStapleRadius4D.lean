/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D
import Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D

/-!
# The local action on the periodic Wilson lattice at small staple radius

Use a signed transverse basis at an arbitrary link. Pull back the
Wilson links to the four slices of the finite patch. Changing either
orientation moves the lower corner but preserves the squared distance
of the two transports. The same distances give the character sum as
a function of the link being integrated.
-/

namespace Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.SchurOneLinkRow4D (card_filter_plaqBoundary)
open Aperanton.PlaquetteFourthCumulant4D (planeOf planeOf_of_lt planeOf_of_gt)
open Aperanton.PlaquetteSliceCumulant4D (planeOf_eq)
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D (int_eq_of_intCast_eq)
open Aperanton.ClayCompleteJaffeWittenTarget4D (shiftSite4D_eq_add_single)
open Aperanton.PerfectCoverDecimation4D
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius radius_pole radius_range)
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (spin spin_unit pair_value act)
open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D
open Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "D" => inner ℝ

variable {N : Fin 4 → ℕ}

local notation "Λ" => Site4D N
local notation "Ω" => Link4D N → G

def unitStep (a : Fin 4) : Λ := Pi.single a 1

def offset (a : Fin 4) (s : Bool) : Λ := if s then 0 else -unitStep a

def stride (a : Fin 4) (s : Bool) : Λ := if s then unitStep a else -unitStep a

def leg (U : Ω) (x : Λ) (a : Fin 4) (s : Bool) :=
  if s then U (x,a) else (U (x - unitStep a,a))⁻¹

def sqr (U : Ω) (x : Λ) (a : Fin 4) (s : Bool) (b : Fin 4) (r : Bool) :=
  distU (leg U x a s * leg U (x + stride a s) b r)
    (leg U x b r * leg U (x + stride b r) a s) ^ 2

def fixed (U : Ω) (x : Λ) (a b : Fin 4) := sqr U x a true b true

theorem transpose (U : Ω) (x : Λ) (a : Fin 4) (s : Bool) (b : Fin 4) (r : Bool) :
    sqr U x a s b r = sqr U x b r a s := congrArg (· ^ 2) (flipU _ _)

theorem turn (a b c d : G) : distU (a⁻¹ * b) (c * d⁻¹) = distU (a * c) (b * d) := by
  rw [← dist_left a,mul_inv_cancel_left,← dist_right d,← mul_assoc a c,
    inv_mul_cancel_right,flipU]

theorem reverse_leg (U : Ω) (x : Λ) (a b : Fin 4) (r : Bool) :
    sqr U x a false b r = sqr U (x - unitStep a) a true b r := by
  have e : x + stride b r - unitStep a = x - unitStep a + stride b r := by abel
  unfold sqr
  simp only [show ∀ y : Λ, leg U y a false = (U (y - unitStep a,a))⁻¹ from fun _ ↦ rfl,
    show ∀ y : Λ, leg U y a true = U (y,a) from fun _ ↦ rfl,
    show stride (N := N) a false = -unitStep a by rfl,
    show stride (N := N) a true = unitStep a by rfl,sub_add_cancel, e]
  rw [← sub_eq_add_neg,turn]

theorem start_leg (U : Ω) (x : Λ) (a : Fin 4) (s : Bool) (b : Fin 4) (r : Bool) :
    sqr U x a s b r = sqr U (x + offset a s) a true b r := by
  cases s
  · simpa only [offset,Bool.false_eq_true,ite_false,sub_eq_add_neg] using reverse_leg U x a b r
  · simp [offset]

theorem corners (U : Ω) (x : Λ) (a : Fin 4) (s : Bool) (b : Fin 4) (r : Bool) :
    sqr U x a s b r = fixed U (x + offset a s + offset b r) a b := by
  rw [start_leg U x a s,transpose, start_leg U _ b r,transpose]
  rfl

def loss (U : Ω) (p : Plaquette4D N) := 2 - χ (plaquetteHolonomy4D U p)

theorem loss_eq (U : Ω) (x : Λ) {a b : Fin 4} (h : a < b) :
    loss U (x,⟨(a,b),h⟩) = fixed U x a b := by
  simp only [loss,plaquetteHolonomy4D,fixed,sqr,leg, stride,ite_true,deficit,unitStep,
    Aperanton.ClayCompleteJaffeWittenTarget4D.shiftSite4D_eq_add_single,mul_inv_rev,mul_assoc]

theorem loss_swap (U : Ω) (x : Λ) (a b : Fin 4) (h : b ≠ a) :
    loss U (x,planeOf a b h) = fixed U x a b := by
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [planeOf_of_gt h',loss_eq]
    exact transpose _ _ _ _ _ _
  · rw [planeOf_of_lt h',loss_eq]

def vec (t : ℤ) (p : P) : Fin 4 → ℤ := Fin.cons t p

def point (x : Λ) (σ : Equiv.Perm (Fin 4)) (t : ℤ) (p : P) : Λ :=
  fun a ↦ x a + (vec t p (σ.symm a) : ZMod (N a))

variable (x : Site4D N) (σ : Equiv.Perm (Fin 4))

theorem center : point x σ 0 0 = x := by
  funext a
  have hv : ∀ q, vec 0 0 q = 0 := by
    intro q
    cases q using Fin.cases <;> simp [vec]
  simp [point,hv]

theorem unit_val (a b : Fin 4) :
    unitStep (N := N) a b = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst b
    simp [unitStep]
  · simp [unitStep,h,Pi.single_eq_of_ne]

theorem advance (t : ℤ) (p : P) :
    point x σ (t + 1) p = point x σ t p + unitStep (σ 0) := by
  funext a
  obtain ⟨b,rfl⟩ := σ.surjective a
  cases b using Fin.cases with
  | zero => simp [point,vec,unit_val, add_assoc]
  | succ b => simp [point,vec,unit_val]

theorem axis_step (t : ℤ) (p : P) (i : Arm) :
    point x σ t (p + step i) = point x σ t p + stride (σ i.1.succ) i.2 := by
  rcases i with ⟨d,s⟩
  funext a
  obtain ⟨b,rfl⟩ := σ.surjective a
  cases b using Fin.cases with
  | zero => cases s <;> simp [point,vec,stride,unit_val,(Fin.succ_ne_zero d).symm]
  | succ b =>
    by_cases h : b = d <;> cases s <;> simp [point,vec,stride,unit_val,step,h,add_assoc]

theorem axis_bottom (t : ℤ) (p : P) (i : Arm) :
    point x σ t (p + bottom i) = point x σ t p + offset (σ i.1.succ) i.2 := by
  rcases i with ⟨d,s⟩
  cases s
  · exact axis_step x σ t p (d,false)
  · simp [bottom,offset]

def pull (U : Ω) : Patch where
  s t p i := leg U (point x σ t p) (σ i.1.succ) i.2
  t t p := U (point x σ t p,σ 0)

def cost (U : Ω) (q : Tile) := fixed U (point x σ q.t q.p) (σ q.a) (σ q.b)

theorem fixed_sym (U : Ω) (y : Λ) (a b : Fin 4) :
    fixed U y (σ (min a b)) (σ (max a b)) = fixed U y (σ a) (σ b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact transpose _ _ _ _ _ _

theorem pull_time (U : Ω) : timeSq (pull x σ U) = vt (cost x σ U) := by
  funext t p i
  simp only [timeSq,side,pull,axis_step,advance,vt,cost,vertical,axis_bottom]
  rw [show point x σ t p + offset (σ i.1.succ) i.2 =
    point x σ t p + offset (σ 0) true + offset (σ i.1.succ) i.2 by simp [offset],
    ← corners,transpose]
  rfl

theorem pull_space (U : Ω) : spaceSq (pull x σ U) = hz (cost x σ U) := by
  funext t p i j
  simp only [spaceSq,face,pull,axis_step,hz,cost,horizontal,axis_bottom]
  rw [fixed_sym,← corners]
  rfl

theorem total (U : Ω) (hr : ‖∑ i, spin (via (pull x σ U) 0 i)‖ ≤ 1 / 16) :
    108 / 5 ≤ ∑ q ∈ patch, cost x σ U q := by
  rw [eval_patch,← pull_time,← pull_space]
  exact local_cost _ hr

def core (y : Λ) := ∀ a, ∃ m : ℤ, -2 ≤ m ∧ m ≤ 2 ∧ y a = x a + m

theorem patch_small (q : Tile) (hq : q ∈ patch) (a : Fin 4) :
    -2 ≤ vec q.t q.p a ∧ vec q.t q.p a ≤ 2 := by
  obtain ⟨_,ht,ht',hp⟩ := patch_spec hq
  cases a using Fin.cases with
  | zero => simpa [vec] using And.intro (show -2 ≤ q.t by omega) ht'
  | succ b => simpa [vec] using hp b

theorem in_core (q : Tile) (hq : q ∈ patch) : core x (point x σ q.t q.p) := by
  intro a
  have h := patch_small q hq (σ.symm a)
  exact ⟨_,h.1,h.2,rfl⟩

theorem point_injective (hN : ∀ a, 5 ≤ N a) {q r : Tile} (hq : q ∈ patch) (hr : r ∈ patch)
    (h : point x σ q.t q.p = point x σ r.t r.p) : q.t = r.t ∧ q.p = r.p := by
  have hc (b : Fin 4) : vec q.t q.p b = vec r.t r.p b := by
    have he := congrFun h (σ b)
    simp only [point,Equiv.symm_apply_apply,add_right_inj] at he
    apply int_eq_of_intCast_eq _ he
    have hq' := patch_small q hq b
    have hr' := patch_small r hr b
    have hn := hN (σ b)
    rw [abs_lt]
    constructor <;> omega
  exact ⟨by simpa [vec] using hc 0,funext fun b ↦ by simpa [vec] using hc b.succ⟩

def imageTile (q : Tile) (hq : q ∈ patch) : Plaquette4D N :=
  (point x σ q.t q.p,planeOf (σ q.a) (σ q.b) (σ.injective.ne (patch_spec hq).1.ne'))

theorem no_repeat (hN : ∀ a, 5 ≤ N a) (q : Tile) (hq : q ∈ patch)
    (r : Tile) (hr : r ∈ patch) (h : imageTile x σ q hq = imageTile x σ r hr) : q = r := by
  obtain ⟨ht,hp⟩ := point_injective x σ hN hq hr (congrArg Prod.fst h)
  have hq' := (patch_spec hq).1
  have hr' := (patch_spec hr).1
  rcases planeOf_eq (hσ := σ.injective.ne hq'.ne') (hτ := σ.injective.ne hr'.ne')
      (congrArg Prod.snd h) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have ea := σ.injective ha
    have eb := σ.injective hb
    cases q
    cases r
    congr 1
  · have ea := σ.injective ha
    have eb := σ.injective hb
    omega

theorem image_cost (U : Ω) (q : Tile) (hq : q ∈ patch) :
    cost x σ U q = loss U (imageTile x σ q hq) := (loss_swap _ _ _ _ _).symm

theorem nn_loss (U : Ω) (p : Plaquette4D N) : 0 ≤ loss U p := by
  obtain ⟨z,⟨⟨a,b⟩,h⟩⟩ := p
  rw [loss_eq]
  exact sq_nonneg _

theorem patch_to_box (hN : ∀ a, 5 ≤ N a) (U : Ω) (W : Finset (Plaquette4D N))
    (hW : ∀ p : Plaquette4D N, core x p.1 → p ∈ W) :
    ∑ q ∈ patch, cost x σ U q ≤ ∑ p ∈ W, loss U p := by
  classical
  let I := patch.attach.image fun q ↦ imageTile x σ q.val q.property
  have hI : I ⊆ W := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact hW _ (in_core x σ _ q.property)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hI fun p _ _ ↦ nn_loss U p)
  rw [← sum_attach]
  unfold I
  rw [sum_image]
  · exact le_of_eq (sum_congr rfl fun q _ ↦ image_cost x σ U q.val q.property)
  · exact fun q _ r _ e ↦ Subtype.ext (no_repeat x σ hN _ q.property _ r.property e)

theorem at_origin (i : Arm) : vertical 0 0 i ∈ patch := by
  change vertical 0 0 i ∈ tiles
  have hi : i ∈ arms := List.mem_toFinset.mp (by rw [arms_valid.2]; exact mem_univ i)
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_append.mpr (.inl (List.mem_cons_self))⟩

def incident (i : Arm) := imageTile x σ (vertical 0 0 i) (at_origin i)

theorem image_incident (i : Arm) :
    incident x σ i = (x + offset (σ i.1.succ) i.2,
      planeOf (σ 0) (σ i.1.succ) (σ.injective.ne (Fin.succ_ne_zero _))) := by
  simp only [incident,imageTile,vertical,axis_bottom,center]

theorem incident_mem (i : Arm) : (x, σ 0) ∈ plaqBoundary (incident x σ i) := by
  rw [image_incident]
  obtain ⟨a,s⟩ := i
  rcases lt_or_gt_of_ne (σ.injective.ne (Fin.succ_ne_zero a)) with h|h
  · rw [planeOf_of_gt h]
    cases s <;> simp [plaqBoundary,offset,shiftSite4D_eq_add_single, unitStep]
  · rw [planeOf_of_lt h]
    cases s <;> simp [plaqBoundary,offset,shiftSite4D_eq_add_single,unitStep]

theorem key_inj (i j : Arm) (he : vertical 0 0 i = vertical 0 0 j) : i = j := by
  have hd : i.1 = j.1 := Fin.succ_injective _ (congrArg Tile.b he)
  have hp : bottom i = bottom j := by simpa [vertical] using congrArg Tile.p he
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  change i = j at hd
  subst j
  have h := congrFun hp i
  cases u <;> cases v <;> simp_all [bottom,step]

theorem incident_inj (hN : ∀ a, 5 ≤ N a) : Function.Injective (incident x σ) :=
  fun i j h ↦ key_inj i j (no_repeat x σ hN _ (at_origin i) _ (at_origin j) h)

variable [∀ a, NeZero (N a)]

theorem six_faces (hN : ∀ a, 5 ≤ N a) :
    univ.filter (fun p : Plaquette4D N ↦ (x, σ 0) ∈ plaqBoundary p) =
    univ.image (incident x σ) := by
  symm
  apply eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,incident_mem x σ i⟩
  · rw [card_image_of_injective _ (incident_inj x σ hN), card_univ,arm_count,
      card_filter_plaqBoundary (fun a ↦ (by decide : 2 ≤ 5).trans (hN a))]


omit [∀ a, NeZero (N a)] in
theorem central_value (U : Ω) (i : Arm) :
    χ (plaquetteHolonomy4D U (incident x σ i)) =
      2 * D (spin (via (pull x σ U) 0 i)) (spin (U (x, σ 0))) := by
  have h := image_cost x σ U _ (at_origin i)
  change vt (cost x σ U) 0 0 i = loss U (incident x σ i) at h
  rw [← pull_time, timeSq,← via_side,deficit,loss] at h
  have he : (pull x σ U).t 0 0 = U (x, σ 0) := by simp only [pull,center]
  rw [he] at h
  rw [pair_value]
  linarith only [h]

omit [∀ a, NeZero (N a)] in
theorem not_origin (hN : ∀ a, 5 ≤ N a) (i : Arm) : point x σ 0 (step i) ≠ x := by
  intro h
  have he := congrFun h (σ i.1.succ)
  simp only [point,Equiv.symm_apply_apply,vec,Fin.cons_succ,add_eq_left] at he
  have hn := hN (σ i.1.succ)
  have hd : step i i.1 = 0 := int_eq_of_intCast_eq (m := N (σ i.1.succ))
    (by unfold step; split_ifs <;> norm_num <;> omega) (by rw [Int.cast_zero]; exact he)
  simp [step] at hd
  split at hd <;> norm_num at hd

omit [∀ a, NeZero (N a)] in
theorem fixed_staples (hN : ∀ a, 5 ≤ N a) (U V : Ω)
    (he : ∀ l, l ≠ (x, σ 0) → U l = V l) (i : Arm) :
    via (pull x σ U) 0 i = via (pull x σ V) 0 i := by
  have hs (z : Λ) : leg U z (σ i.1.succ) i.2 = leg V z (σ i.1.succ) i.2 := by
    have hd (w : Λ) : (w,σ i.1.succ) ≠ (x, σ 0) := fun h ↦
      Fin.succ_ne_zero _ (σ.injective (congrArg Prod.snd h))
    unfold leg
    rw [he _ (hd z),he _ (hd _)]
  have ht : (point x σ 0 (step i),σ 0) ≠ (x, σ 0) :=
    fun h ↦ not_origin x σ hN i (congrArg Prod.fst h)
  simp only [via,act,pair,pull,hs,zero_add,he _ ht]

theorem star_formula (hN : ∀ a, 5 ≤ N a) (U : Ω) :
    (∑ p ∈ univ.filter (fun p : Plaquette4D N ↦ (x, σ 0) ∈ plaqBoundary p),
      χ (plaquetteHolonomy4D U p)) =
    2 * D (∑ i, spin (via (pull x σ U) 0 i)) (spin (U (x, σ 0))) := by
  rw [six_faces x σ hN, sum_image (incident_inj x σ hN).injOn,sum_inner,mul_sum]
  exact sum_congr rfl fun i _ ↦ central_value x σ U i

theorem keep_merge (a : CoverLink N) (V : CoverLink N → G) (U : KeptLink N → G)
    (g : G) (l : Link4D N) (hl : l ≠ a.val) :
    merge (Function.update V a g) U l = merge V U l := by
  by_cases h : IsCover l
  · rw [merge_cover _ _ h,merge_cover _ _ h,Function.update_of_ne]
    exact fun e ↦ hl (congrArg Subtype.val e)
  · rw [merge_kept _ _ h,merge_kept _ _ h]

theorem staple_response (hN : ∀ b, 5 ≤ N b) (hE : ∀ b, Even (N b)) (a : CoverLink N)
    (ha : a.val = (x, σ 0)) (V : CoverLink N → G) (U : KeptLink N → G) (g : G) :
    starEnergy χ a U g =
      2 * D (∑ i, spin (via (pull x σ (merge V U)) 0 i)) (spin g) := by
  let V' := Function.update V a g
  have he : ∀ l, l ≠ (x, σ 0) → merge V' U l = merge V U l := by
    rw [← ha]
    exact keep_merge a V U g
  have eh : V' a = g := Function.update_self _ _ _
  have hu : merge V' U (x, σ 0) = g := by
    rw [← ha, merge_cover _ _ a.property]
    exact eh
  have e := star_merge_eq (fun b ↦ (by decide : 2 ≤ 5).trans (hN b)) hE χ a V' U
  rw [eh,ha,star_formula x σ hN,hu] at e
  simp only [fixed_staples x σ hN _ _ he] at e
  exact e.symm

theorem pole_value (g v : G) :
    χ (v * g) = 2 * D (spin v⁻¹) (spin g) := by
  rw [real_inner_comm,pair_value,inv_inv]
  have h := charPlaq_conj G su2FundRep v (g * v)
  rw [← mul_assoc,mul_inv_cancel_right] at h
  exact h

theorem length_eq (hN : ∀ b, 5 ≤ N b) (hE : ∀ b, Even (N b)) (a : CoverLink N)
    (ha : a.val = (x, σ 0)) (V : CoverLink N → G) (U : KeptLink N → G) :
    ‖∑ i, spin (via (pull x σ (merge V U)) 0 i)‖ =
      radius (fun b ↦ (by decide : 2 ≤ 5).trans (hN b)) U a := by
  let h₂ := fun b ↦ (by decide : 2 ≤ 5).trans (hN b)
  obtain ⟨v,hv⟩ := radius_pole h₂ U a
  have he : (∑ i, spin (via (pull x σ (merge V U)) 0 i)) =
      radius h₂ U a • spin v⁻¹ := by
    apply spin_ext
    intro g
    rw [real_inner_smul_left]
    have e := hv g
    rw [staple_response x σ hN hE a ha V U,pole_value] at e
    linarith only [e]
  rw [he,norm_smul,Real.norm_eq_abs, abs_of_nonneg (radius_range h₂ U a).1,spin_unit,mul_one]

/-- In any periodic box with even sides of length at least five, the
    action deficit in the radius-two neighbourhood of the link pays
    108/5 whenever the radius in the exact cover integral is ≤ 1/16. -/
theorem action_at_small_radius (hN : ∀ b, 5 ≤ N b) (hE : ∀ b, Even (N b))
    (a : CoverLink N) (V : CoverLink N → G) (U : KeptLink N → G)
    (hr : radius (fun b ↦ (by decide : 2 ≤ 5).trans (hN b)) U a ≤ 1 / 16)
    (W : Finset (Plaquette4D N)) (hW : ∀ p : Plaquette4D N, core a.val.1 p.1 → p ∈ W) :
    108 / 5 ≤ ∑ p ∈ W, loss (merge V U) p := by
  let π := Equiv.swap (0 : Fin 4) a.val.2
  have ha : a.val = (a.val.1,π 0) := by simp [π]
  refine le_trans (total a.val.1 π _ ?_) (patch_to_box _ π hN _ W hW)
  rw [length_eq _ _ hN hE a ha]
  exact hr

end
end Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D
