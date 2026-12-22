/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D

/-!
# Inverse volume for the squared magnetic average under the Wilson measure

Construct a hierarchy of forward paths. The three tangential directions
take steps at even offsets. There are eight times as many separated
endpoints at each doubling. Apply the reflected slice estimate
to the resulting average. In the normal direction apply reflection
positivity again to all the disjoint pairs of subintervals.
-/

namespace Aperanton.VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont Plane quat_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.LatticeGroup4D
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (terminalPart residue)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (terminal_cont)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (same_step field_mean mass_green fall_green after_green green_pos)
open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (potential potential_cont)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (identity)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.Peristrophe (shiftConfig shiftConfig_apply ymExpect4D_shiftConfig)

open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D renaming moment → avgMass

open Aperanton.OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (Axes axes_of nat_eq)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (even_lower)
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "F" => ((Link4D N → G) → Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

structure Family where
  Index : Type
  [finite : Fintype Index]
  path : Index → Route

attribute [instance] Family.finite

def base : Family where
  Index := Unit
  path _ := []

def grow (d : Fin 4) (r : ℕ) (P : Family) : Family where
  Index := Bool × P.Index
  path z := if z.1 then List.replicate r d ++ P.path z.2 else P.path z.2

def grow3 (A : Axes) (r : ℕ) (P : Family) :=
  grow A.c r (grow A.b r (grow A.a r P))

def frame (A : Axes) : ℕ → Family
  | 0 => base
  | k+1 => grow3 A (2*2^k) (frame A k)

def spanAt (P : Family) (z : P.Index) (d : Fin 4) := (P.path z).count d

theorem span_step (d : Fin 4) (r : ℕ) (P : Family) (z : (grow d r P).Index) (j : Fin 4) :
    spanAt (grow d r P) z j = spanAt P z.2 j + if z.1 ∧ j = d then r else 0 := by
  change Bool × P.Index at z
  rcases z with ⟨b,z⟩
  cases b <;> by_cases h : j = d <;> simp [spanAt,grow,List.count_replicate,h,add_comm]
  grind

def Unique (P : Family) := Function.Injective (spanAt P)

def Limit (P : Family) (j : Fin 4) (r : ℕ) := ∀ z, spanAt P z j < r

theorem grow_unique {P : Family} {d : Fin 4} {r : ℕ} (hu : Unique P) (hl : Limit P d r) :
    Unique (grow d r P) := by
  intro z v he
  change Bool × P.Index at z v
  have hb : z.1 = v.1 := by
    have hh := congrFun he d
    erw [span_step,span_step] at hh
    have ha := hl z.2
    have hc := hl v.2
    cases hez : z.1 <;> cases hev : v.1 <;> simp [hez,hev] at hh ⊢ <;> omega
  refine Prod.ext hb (hu ?_)
  funext j
  have hh := congrFun he j
  erw [span_step,span_step,hb] at hh
  exact Nat.add_right_cancel hh

theorem grow_other {P : Family} {d j : Fin 4} (h : j ≠ d) {r : ℕ} (hl : Limit P j r) :
    Limit (grow d r P) j r := by
  intro z
  erw [span_step,ite_eq_right (fun e ↦ h e.2),add_zero]
  exact hl _

theorem grow_bounded {P : Family} {r : ℕ} (hl : ∀ j, Limit P j r)
    (A : Axes) : ∀ j, Limit (grow3 A r P) j (2*r) := by
  intro j z
  change Bool × Bool × Bool × P.Index at z
  erw [span_step A.c r,span_step A.b r,span_step A.a r]
  have hh := hl j z.2.2.2
  by_cases ha : j = A.a
  · subst j
    simp only [A.ab.ne,A.ac,and_false,ite_false,add_zero]
    split <;> omega
  by_cases hb : j = A.b
  · subst j
    simp only [ha,Ne.symm A.cb,and_false,ite_false,add_zero]
    split <;> omega
  simp only [ha,hb,and_false,ite_false,add_zero]
  split <;> omega

theorem frame_bound (A : Axes) (k : ℕ) : ∀ j, Limit (frame A k) j (2*2^k) := by
  induction k with
  | zero => intro j z; simp [spanAt,frame,base]
  | succ k ih =>
    rw [frame,show 2 * 2^(k+1) = 2 * (2*2^k) by ring]
    exact grow_bounded ih A

theorem frame_unique (A : Axes) (k : ℕ) : Unique (frame A k) := by
  induction k with
  | zero =>
    intro z v _
    change Unit at z v
    exact Subsingleton.elim (α := Unit) z v
  | succ k ih =>
    have hh := frame_bound A k
    exact grow_unique (grow_unique (grow_unique ih (hh A.a))
      (grow_other A.ab.ne' (hh A.b))) (grow_other A.cb (grow_other A.ac.symm (hh A.c)))

theorem frame_even (A : Axes) (k : ℕ) (z : (frame A k).Index) (j : Fin 4) :
    Even (spanAt (frame A k) z j) := by
  induction k with
  | zero => simp [spanAt,frame,base]
  | succ k ih =>
    change Bool × Bool × Bool × (frame A k).Index at z
    erw [span_step A.c (2*2^k),span_step A.b (2*2^k),span_step A.a (2*2^k)]
    have he (b : Bool) (d : Fin 4) : Even (if b = true ∧ j = d then 2 * 2^k else 0) := by
      split
      · exact even_two_mul _
      exact Even.zero
    exact (((ih z.2.2.2).add (he _ _)).add (he _ _)).add (he _ _)

theorem frame_normal (A : Axes) (k : ℕ) (z : (frame A k).Index) :
    A.r ∉ (frame A k).path z := by
  have h : spanAt (frame A k) z A.r = 0 := by
    induction k with
    | zero => simp [spanAt,frame,base]
    | succ k ih =>
      change Bool × Bool × Bool × (frame A k).Index at z
      erw [span_step A.c (2*2^k),span_step A.b (2*2^k),span_step A.a (2*2^k)]
      simp only [A.ra,A.rb,A.rc,and_false,ite_false,add_zero]
      exact ih z.2.2.2
  exact List.count_eq_zero.mp h

theorem frame_count (A : Axes) (k : ℕ) : Fintype.card (frame A k).Index = 8 ^ k := by
  have hh (d : Fin 4) (r : ℕ) (P : Family) :
      Fintype.card (grow d r P).Index = 2 * Fintype.card P.Index := by
    change Fintype.card (Bool × P.Index) = _
    rw [Fintype.card_prod,Fintype.card_bool]
  induction k with
  | zero => change Fintype.card Unit = _; simp
  | succ k ih => rw [frame,grow3,hh,hh,hh,ih]; ring

variable [∀ a, NeZero (N a)]

theorem frame_injective (A : Axes) {k : ℕ} (hk : ∀ d, 2 * 2 ^ k ≤ N d) :
    Function.Injective (fun z ↦ endpoint (N := N) ((frame A k).path z)) := by
  intro a b he
  refine frame_unique A k ?_
  funext d
  exact nat_eq (hk d) (frame_bound A k d a) (frame_bound A k d b) (congrFun he d)

theorem disjoint_step (A : Axes) {k : ℕ} (hk : ∀ d, 2 * 2 ^ k ≤ N d)
    (a b : (frame A k).Index) (d : Fin 4) :
    endpoint (N := N) ((frame A k).path a) + unitStep d ≠ endpoint ((frame A k).path b) := by
  intro he
  have hg := congrFun he d
  rw [Pi.add_apply,unit_val,ite_eq_left rfl] at hg
  have hh : ((spanAt (frame A k) a d + 1 : ℕ) : ZMod (N d)) =
      (spanAt (frame A k) b d : ZMod (N d)) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact hg
  obtain ⟨u,hu⟩ := frame_even A k a d
  obtain ⟨v,hv⟩ := frame_even A k b d
  have ha := frame_bound A k d a
  have hx := nat_eq (hk d) (by omega : spanAt (frame A k) a d + 1 < 2*2^k)
    (frame_bound A k d b) hh
  omega

theorem frame_separated (A : Axes) {k : ℕ} (hk : ∀ d, 2 * 2 ^ k ≤ N d) (j : Fin 4) :
    Separated (N := N) j (frame A k).path := by
  intro x a b hab h
  simp only [Reach] at h
  rcases h with he|⟨d,_,he|he⟩
  · exact hab (frame_injective A hk (add_left_cancel he))
  · rw [add_assoc] at he
    exact disjoint_step A hk a b d (add_left_cancel he)
  · have hh := (sub_eq_iff_eq_add.mp he).symm
    rw [add_assoc] at hh
    exact disjoint_step A hk b a d (add_left_cancel hh)

def expandLine (i : Fin 4) (X : F) : ℕ → F
  | 0 => X
  | k+1 => extend i (2^k) (expandLine i X k)

omit [∀ a, NeZero (N a)] in
theorem expand_field (i : Fin 4) {X : F} (hx : Regular X) (k : ℕ) :
    Regular (expandLine i X k) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact extend_field ih i _

omit [∀ a, NeZero (N a)] in
theorem expand_odd {i : Fin 4} {X : F} (hx : mirror i X = -X) (k : ℕ) :
    mirror i (expandLine i X k) = -expandLine i X k := by
  induction k with
  | zero => exact hx
  | succ k ih => exact extend_odd ih i _

theorem expand_fits {i : Fin 4} {m : ℕ} (hn : N i = 2 * m) {X : F}
    (hx : Fits i m 1 1 X) (k : ℕ) :
    Fits i m (2^k) (2^k) (expandLine i X k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ',expandLine]
    exact fits_extend hn ih

theorem expand_mass {i : Fin 4} {m : ℕ} (hn : N i = 2 * m) {X : F}
    (hx : Regular X) (ho : mirror i X = -X) (hs : Fits i m 1 1 X)
    (t : ℝ) {k : ℕ} (hk : 2 ^ k ≤ m) :
    2^k * avgMass t (expandLine i X k) ≤ avgMass t X := by
  induction k with
  | zero => simp [expandLine]
  | succ k ih =>
    rw [pow_succ'] at hk
    have hh := extend_half (expand_field i hx k) (expand_odd ho k) hn hk
      (expand_fits hn hs k) t
    rw [expandLine,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (ih (by omega))

variable {I : Type} [Fintype I]

omit [∀ a, NeZero (N a)] in
theorem collect_odd {i : Fin 4} {X : F} (hx : mirror i X = -X)
    {p : I → Route} (hs : ∀ a, i ∉ p a) (w : I → ℝ) :
    mirror i (collect p w X) = -collect p w X := by
  rw [collect_mirror _ hs,hx]
  funext U x
  simp only [collect,relay_val,Pi.neg_apply,map_neg,smul_neg,sum_neg_distrib]

theorem weighted (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N i = 2 * m)
    {p : I → Route} (hs : ∀ u, i ∉ p u) (hp : ∀ a, (p a).count j < N j)
    (hd : Separated (N := N) j p) (w : I → ℝ) {k : ℕ} (hk : 2 ^ k ≤ m) :
    4 * t * 2^k * avgMass (N := N) t
        (expandLine i (collect p w (centre i (raw i j))) k) ≤ 9 * V * ∑ a, w a ^ 2 := by
  have hc := centre_field (N := N) (raw_field i j) i
  have ho := collect_odd (N := N) (odd_centre i (mirror_raw h)) hs w
  have hf := collect_fits (fits_centre hn (raw_fits h hn)) hs w
  rw [mul_assoc (4*t)]
  exact (mul_le_mul_of_nonneg_left (expand_mass hn (collect_regular hc p w) ho hf t hk)
    (by positivity)).trans (magnetic_slice hN ht h hn hs hp hd w)

def sample (A : Axes) (k : ℕ) (X : F) :=
  collect (frame A k).path (fun _ ↦ (8^k : ℝ)⁻¹) X

def blockField (A : Axes) (j : Fin 4) (k r : ℕ) : F :=
  expandLine A.r (sample A k (centre A.r (raw A.r j))) r

omit [∀ a, NeZero (N a)] in
theorem sample_field (A : Axes) (k : ℕ) {X : F} (hx : Regular X) : Regular (sample A k X) :=
  collect_regular hx _ _

omit [∀ a, NeZero (N a)] in
theorem block_regular (A : Axes) (j : Fin 4) (k r : ℕ) :
    Regular (N := N) (blockField A j k r) :=
  expand_field _ (sample_field A k (centre_field (raw_field _ _) _)) _

theorem rectangular (A : Axes) (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {m : ℕ} (hn : N A.r = 2 * m)
    {k r : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i) (hr : 2 ^ r ≤ m) :
    4 * t * 8^k * 2^r * avgMass (N := N) t (blockField A j k r) ≤ 9 * V := by
  have hh (a : (frame A k).Index) : ((frame A k).path a).count j < N j :=
    (frame_bound A k j a).trans_le (hk j)
  have hw := weighted hN ht h hn (frame_normal A k) hh (frame_separated A hk j)
    (fun _ ↦ (8^k : ℝ)⁻¹) hr
  rw [sum_const,card_univ,frame_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hw
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hw
    (by positivity : (0:ℝ) ≤ 8^k)).trans_eq ?_)
  · unfold blockField sample
    ring
  field_simp

theorem spatial (A : Axes) (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {m : ℕ} (hn : N A.r = 2 * m)
    {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i) :
    4 * t * 8^k * avgMass (N := N) t (sample A k (centre A.r (raw A.r j))) ≤ 9 * V := by
  have hh := rectangular A hN ht h hn hk (r := 0)
    (by have := hN A.r; simp; omega)
  rw [pow_zero,mul_one] at hh
  exact hh

theorem volume_decay (A : Axes) (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i) :
    4 * t * 16^k * avgMass (N := N) t (blockField A j k k) ≤ 9 * V := by
  obtain ⟨m,hn,_⟩ := he A.r
  have hh := rectangular A (even_lower he) ht h hn hk (r := k) (by have := hk A.r; omega)
  rw [mul_assoc (4*t),← mul_pow,show (8:ℝ) * 2 = 16 by norm_num] at hh
  exact hh

theorem at_each_site (A : Axes) (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i) (x : Λ) :
    4 * t * 16^k * E t N (fun U ↦ ‖blockField A j k k U x‖^2) ≤ 9 := by
  have hh := volume_decay A he ht h hk
  rw [at_site (block_regular _ _ _ _) x] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < V)
  linarith only [hh]

def halfShift (d : Fin 4) (r : ℕ) (X : F) := mid X (forwardN d r X)

def groupMean (P : Family) (c : ℝ) := collect (N := N) P.path (fun _ ↦ c)

omit [∀ a, NeZero (N a)] in
theorem shifted (P : Family) (d : Fin 4) (r : ℕ) (c : ℝ) (X : F) (U : Ω) :
    forwardN d r (groupMean P c X) U =
      ∑ z, c • relay (List.replicate r d ++ P.path z) X U := by
  induction r with
  | zero =>
    funext x
    rw [forwardN,Finset.sum_apply]
    simp only [List.replicate_zero,List.nil_append,Pi.smul_apply]
    rfl
  | succ r ih =>
    rw [forwardN,front,ih,map_sum]
    simp only [List.replicate_succ,List.cons_append,relay,front,map_smul]

omit [∀ a, NeZero (N a)] in
theorem growth (P : Family) (d : Fin 4) (r : ℕ) (c : ℝ) (X : F) :
    groupMean (grow d r P) (1/2*c) X = halfShift d r (groupMean P c X) := by
  funext U x
  rw [halfShift,mid,Pi.smul_apply,Pi.add_apply,shifted,Finset.sum_apply]
  change (∑ z : Bool × P.Index, (1/2*c) • relay
    (if z.1 then List.replicate r d ++ P.path z.2 else P.path z.2) X U x) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,groupMean,collect,
    Pi.smul_apply,smul_add,smul_sum,smul_smul]
  exact add_comm _ _

omit [∀ a, NeZero (N a)] in
theorem sample_zero (A : Axes) (X : F) : sample A 0 X = X := by
  funext U x
  change (∑ _ : Unit, ((8:ℝ)^0)⁻¹ • relay [] X U x) = X U x
  simp [relay]

omit [∀ a, NeZero (N a)] in
theorem sample_next (A : Axes) (k : ℕ) (X : F) :
    sample A (k+1) X = halfShift A.c (2*2^k)
      (halfShift A.b (2*2^k) (halfShift A.a (2*2^k) (sample A k X))) := by
  change groupMean (frame A (k+1)) _ X = _
  rw [frame,grow3,show ((8:ℝ)^(k+1))⁻¹ =
    1/2 * (1/2 * (1/2 * (8^k:ℝ)⁻¹)) by rw [pow_succ,mul_inv]; ring,
    growth,growth,growth]
  rfl

end
end Aperanton.VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D
