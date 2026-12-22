/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D

/-!
# Second moments on dyadic squares of the four-dimensional Wilson lattice

Transport all face values to an integer centre. The initial average
of four faces changes sign under both site reflections. The two
possible transports of the opposite face agree because the rotation
around that very face fixes its imaginary part.

Double first along one axis then along the other. The splitting
plane passes through the centre. The inner product of the two
halves has nonpositive Wilson mean. The sum of the two transported
readings retains both reflection laws, including the other axis.
No commutation of arbitrary transports is used.

After q doublings along each axis the second moment per site is
at most 3 divided by the coupling and by 4^q. The square may have
side as large as the smaller of the two periods.
-/

namespace Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D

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
open Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (same_step field_mean)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (identity)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.Peristrophe (shiftConfig shiftConfig_apply ymExpect4D_shiftConfig)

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

def front (i : Fin 4) (X : F) (U : Ω) := advance U i (X U)
def rear (i : Fin 4) (X : F) (U : Ω) := retreat U i (X U)
def mid (X Z : F) (U : Ω) := (1/2 : ℝ) • (X U + Z U)
def mirror (i : Fin 4) (X : F) (U : Ω) (x : Λ) := X (reflLinkConfigAxis i U) (reflSiteAxis i x)

def forwardN (i : Fin 4) : ℕ → F → F
  | 0, X => X
  | n+1, X => front i (forwardN i n X)

def backwardN (i : Fin 4) : ℕ → F → F
  | 0, X => X
  | n+1, X => rear i (backwardN i n X)

def extend (i : Fin 4) (r : ℕ) (X : F) := mid (forwardN i r X) (backwardN i r X)
def centre (i : Fin 4) (X : F) := mid X (rear i X)
def raw (i j : Fin 4) (U : Ω) := magnetic U i j
def seed (i j : Fin 4) : F := centre j (centre i (raw i j))

def tile (i j : Fin 4) : ℕ → F
  | 0 => seed i j
  | k+1 => extend j (2^k) (extend i (2^k) (tile i j k))

theorem front_rear (i : Fin 4) (X : F) : front i (rear i X) = X :=
  funext fun U ↦ advance_retreat U i (X U)

theorem front_neg (i : Fin 4) (X : F) : front i (-X) = -front i X := by
  funext U
  exact map_neg (advance U i) (X U)

theorem rear_neg (i : Fin 4) (X : F) : rear i (-X) = -rear i X := by
  funext U
  exact map_neg (retreat U i) (X U)

theorem mid_neg (X Z : F) : mid (-X) (-Z) = -mid X Z := by
  funext U
  rw [mid,Pi.neg_apply,Pi.neg_apply,← neg_add,smul_neg,Pi.neg_apply,mid]

theorem mid_comm (X Z : F) : mid X Z = mid Z X := by
  funext U
  rw [mid,mid,add_comm]

theorem mirror_mid (i : Fin 4) (X Z : F) :
    mirror i (mid X Z) = mid (mirror i X) (mirror i Z) := by
  funext U x
  rfl

theorem mirror_front (i : Fin 4) (X : F) :
    mirror i (front i X) = rear i (mirror i X) := by
  funext U x
  rw [mirror,front,advance_at,reversed_axis,reflSiteAxis_involutive,rear,retreat_at,mirror]
  have he : reflSiteAxis i (x-unitStep i) = reflSiteAxis i x + unitStep i := by
    apply Function.Involutive.injective (reflSiteAxis_involutive i)
    rw [reflSiteAxis_involutive,reflect_forward,reflSiteAxis_involutive]
  rw [he]

theorem mirror_rear (i : Fin 4) (X : F) :
    mirror i (rear i X) = front i (mirror i X) := by
  have he := mirror_front i (rear i X)
  rw [front_rear] at he
  rw [he,front_rear]

theorem other_front {i j : Fin 4} (h : i ≠ j) (X : F) :
    mirror i (front j X) = front j (mirror i X) := by
  funext U x
  rw [mirror,front,advance_at,reversed_transverse U h,reflSiteAxis_involutive,
    front,advance_at,mirror,reflect_other h]

theorem other_rear {i j : Fin 4} (h : i ≠ j) (X : F) :
    mirror i (rear j X) = rear j (mirror i X) := by
  have he := other_front h (rear j X)
  rw [front_rear] at he
  rw [he]
  funext U
  exact (retreat_advance U j _).symm

theorem mirror_raw {i j : Fin 4} (h : i ≠ j) :
    mirror (N := N) i (raw i j) = -rear i (raw i j) := by
  funext U x
  rw [mirror,raw,reversed_magnetic U h,reflSiteAxis_involutive,
    Pi.neg_apply,Pi.neg_apply,rear,retreat_at,raw]

theorem mirror_second {i j : Fin 4} (h : i ≠ j) :
    mirror (N := N) j (raw i j) = -rear j (raw i j) := by
  funext U x
  rw [mirror,raw,magnetic_anti,Pi.neg_apply,reversed_magnetic U h.symm,
    reflSiteAxis_involutive,Pi.neg_apply,Pi.neg_apply,rear,retreat_at,raw,
    magnetic_anti U i j,Pi.neg_apply,map_neg]

theorem own_rotation (U : Ω) (i j : Fin 4) (x : Λ) :
    rotate (squareQ U i j x) (magnetic U i j x) = magnetic U i j x := by
  rw [magnetic,← rotate_im (square_nonzero _ _ _ _),rotate_val,mul_assoc,
    mul_inv_cancel₀ (square_nonzero _ _ _ _),mul_one]

theorem rear_square (i j : Fin 4) :
    rear (N := N) j (rear i (raw i j)) = rear i (rear j (raw i j)) := by
  funext U
  have he : advance U j (advance U i (retreat U i (retreat U j (magnetic U i j)))) =
      magnetic U i j := by rw [advance_retreat,advance_retreat]
  have hh : advance U i (advance U j (retreat U i (retreat U j (magnetic U i j)))) =
      magnetic U i j := by
    funext x
    rw [two_squares,he,own_rotation]
  have hh' := congrArg (fun Z ↦ retreat U j (retreat U i Z)) hh
  rw [retreat_advance,retreat_advance] at hh'
  exact hh'.symm

theorem odd_centre (i : Fin 4) {X : F} (h : mirror i X = -rear i X) :
    mirror i (centre i X) = -centre i X := by
  rw [centre,mirror_mid,mirror_rear,h,front_neg,front_rear,mid_neg,mid_comm]

theorem seed_first {i j : Fin 4} (h : i ≠ j) :
    mirror (N := N) i (seed i j) = -seed i j := by
  rw [seed,centre,mirror_mid,other_rear h,odd_centre i (mirror_raw h),rear_neg,mid_neg]

theorem seed_second {i j : Fin 4} (h : i ≠ j) :
    mirror (N := N) j (seed i j) = -seed i j := by
  refine odd_centre _ ?_
  rw [centre,mirror_mid,other_rear h.symm,mirror_second h,rear_neg,← rear_square,mid_neg]
  funext U
  simp only [mid,Pi.neg_apply,rear,map_smul,map_add]

theorem extend_odd {i : Fin 4} {X : F} (hx : mirror i X = -X)
    (j : Fin 4) (r : ℕ) :
    mirror i (extend j r X) = -extend j r X := by
  rw [extend,mirror_mid]
  by_cases h : i = j
  · subst j
    have he : mirror i (forwardN i r X) = -backwardN i r X ∧
        mirror i (backwardN i r X) = -forwardN i r X := by
      induction r with
      | zero => simpa only [forwardN,backwardN] using And.intro hx hx
      | succ r ih =>
        simp only [forwardN,backwardN,mirror_front,mirror_rear,ih.1,ih.2,front_neg,rear_neg,
          and_self]
    rw [he.1,he.2,mid_neg,mid_comm]
  have he : mirror i (forwardN j r X) = -forwardN j r X ∧
      mirror i (backwardN j r X) = -backwardN j r X := by
    induction r with
    | zero => simpa only [forwardN,backwardN] using And.intro hx hx
    | succ r ih =>
      simp only [forwardN,backwardN,other_front h,other_rear h,ih.1,ih.2,front_neg,rear_neg,
        and_self]
  rw [he.1,he.2,mid_neg]

theorem tile_odd {i j : Fin 4} (h : i ≠ j) (k : ℕ) :
    mirror (N := N) i (tile i j k) = -tile i j k ∧
      mirror (N := N) j (tile i j k) = -tile i j k := by
  induction k with
  | zero => rw [tile]; exact ⟨seed_first h,seed_second h⟩
  | succ k ih =>
    rw [tile]
    exact ⟨extend_odd (extend_odd ih.1 _ _) _ _,extend_odd (extend_odd ih.2 _ _) _ _⟩

structure Regular (X : F) : Prop where
  cont : ∀ x, Continuous (fun U ↦ X U x)
  pure : ∀ U, Traceless (X U)
  shift : ∀ U x v, X (shiftConfig v U) (x+v) = X U x

theorem raw_field (i j : Fin 4) : Regular (N := N) (raw i j) where
  cont := magnetic_cont i j
  pure U := magnetic_pure _ _ _
  shift U x v := by rw [raw,raw,magnetic,magnetic,square_shift]

theorem mid_field {X Z : F} (hx : Regular X) (hz : Regular Z) : Regular (mid X Z) where
  cont x := by
    simp only [mid,Pi.smul_apply,Pi.add_apply]
    exact ((hx.cont x).add (hz.cont x)).const_smul (1/2 : ℝ)
  pure U := by
    apply pure_smul
    intro x
    rw [Pi.add_apply,Quaternion.re_add,hx.pure U x,hz.pure U x,zero_add]
  shift U x v := by
    simp only [mid,Pi.smul_apply,Pi.add_apply,hx.shift,hz.shift]

theorem front_field {X : F} (hx : Regular X) (i : Fin 4) : Regular (front i X) where
  cont := adv_cont (X := X) hx.cont i
  pure U x := by rw [front,advance_at,rotate_re (u_ne _ _ _),hx.pure _ _]
  shift U x v := by
    rw [front,advance_at,u,shiftConfig_apply,add_right_comm x v,hx.shift,front,advance_at,u]

theorem rear_field {X : F} (hx : Regular X) (i : Fin 4) : Regular (rear i X) where
  cont x := by
    simp only [rear,retreat_at,rotate_val,inv_inv]
    exact ((inv_cont_u _ _).mul (hx.cont _)).mul (u_cont _ _)
  pure U x := by rw [rear,retreat_at,rotate_re (inv_ne_zero (u_ne _ _ _)),hx.pure _ _]
  shift U x v := by
    rw [rear,retreat_at,show x+v-unitStep i = x-unitStep i+v by abel,
      u,shiftConfig_apply,hx.shift,rear,retreat_at,u]

theorem forward_field {X : F} (hx : Regular X) (i : Fin 4) (r : ℕ) :
    Regular (forwardN i r X) := by
  induction r with
  | zero => exact hx
  | succ r ih => exact front_field ih _

theorem backward_field {X : F} (hx : Regular X) (i : Fin 4) (r : ℕ) :
    Regular (backwardN i r X) := by
  induction r with
  | zero => exact hx
  | succ r ih => exact rear_field ih _

theorem extend_field {X : F} (hx : Regular X) (i : Fin 4) (r : ℕ) :
    Regular (extend i r X) := mid_field (forward_field hx _ _) (backward_field hx _ _)

theorem centre_field {X : F} (hx : Regular X) (i : Fin 4) :
    Regular (centre i X) := mid_field hx (rear_field hx _)

theorem tile_field (i j : Fin 4) (k : ℕ) : Regular (N := N) (tile i j k) := by
  induction k with
  | zero => exact centre_field (centre_field (raw_field _ _) _) _
  | succ k ih => exact extend_field (extend_field ih _ _) _ _

/-- Room required on the two sides of the base point inside a positive half. -/
def Fits (i : Fin 4) (m a b : ℕ) (X : F) :=
  ∀ (U W : Ω), (∀ e, ¬isNegHalfLinkAxis i m e → U e = W e) →
    ∀ x : Λ, a ≤ (x i).val → (x i).val + b ≤ m → X U x = X W x

theorem fits_mono {i : Fin 4} {m a b c d : ℕ} {X : F}
    (hx : Fits i m a b X) (ha : a ≤ c) (hb : b ≤ d) : Fits i m c d X :=
  fun U W he x hl hr ↦ hx U W he x (ha.trans hl) (by omega)

theorem fits_mid {i : Fin 4} {m a b : ℕ} {X Z : F}
    (hx : Fits i m a b X) (hz : Fits i m a b Z) : Fits i m a b (mid X Z) := by
  intro U W he x hl hr
  simp only [mid,Pi.smul_apply,Pi.add_apply,hx U W he x hl hr,hz U W he x hl hr]

theorem fits_front {i : Fin 4} {m a b : ℕ} {X : F} (hn : N i = 2 * m)
    (hx : Fits i m (a + 1) b X) : Fits i m a (b + 1) (front i X) := by
  intro U W he x hl hr
  have ho := ZMod.val_one'' (show N i ≠ 1 by omega)
  have ht : (x i).val + (1 : ZMod (N i)).val < N i := by omega
  have hv : ((x + unitStep i : Λ) i).val = (x i).val + 1 := by
    simp only [Pi.add_apply,unit_val,↓reduceIte,ZMod.val_add_of_lt ht,ho]
  have hh := hx U W he (x+unitStep i) (by omega) (by omega)
  rw [front,front,advance_at,advance_at,hh,u,u,he (x,i) (by simp [isNegHalfLinkAxis]; omega)]

variable [∀ a, NeZero (N a)]

theorem fits_rear {i : Fin 4} {m a b : ℕ} {X : F} (hn : N i = 2 * m)
    (hx : Fits i m a (b + 1) X) : Fits i m (a + 1) b (rear i X) := by
  intro U W he x hl hr
  have ho := ZMod.val_one'' (show N i ≠ 1 by omega)
  have ht : (1 : ZMod (N i)).val ≤ (x i).val := by omega
  have hv : ((x - unitStep i : Λ) i).val = (x i).val - 1 := by
    simp only [Pi.sub_apply,unit_val,↓reduceIte,ZMod.val_sub ht,ho]
  have hh := hx U W he (x-unitStep i) (by omega) (by omega)
  have hs : ¬isNegHalfLinkAxis i m (x-unitStep i,i) := by
    simp only [isNegHalfLinkAxis,↓reduceIte,hv,not_le]
    omega
  rw [rear,rear,retreat_at,retreat_at,hh,u,u,he _ hs]

omit [∀ a, NeZero (N a)] in
theorem fits_across {i j : Fin 4} (h : i ≠ j) {m a b : ℕ} {X : F}
    (hx : Fits i m a b X) : Fits i m a b (front j X) ∧ Fits i m a b (rear j X) := by
  constructor
  · intro U W he x hl hr
    have hv : (x + unitStep j : Λ) i = x i := by simp [unit_val,h]
    have hs : ¬isNegHalfLinkAxis i m (x,j) := by simp [isNegHalfLinkAxis,h.symm]; omega
    rw [front,front,advance_at,advance_at,u,u,he _ hs,
      hx U W he (x+unitStep j) (by rw [hv]; exact hl) (by rw [hv]; exact hr)]
  intro U W he x hl hr
  have hv : (x - unitStep j : Λ) i = x i := by simp [unit_val,h]
  have hs : ¬isNegHalfLinkAxis i m (x-unitStep j,j) := by
    simp only [isNegHalfLinkAxis,ite_eq_right h.symm,hv,not_lt]
    omega
  rw [rear,rear,retreat_at,retreat_at,u,u,he _ hs,
    hx U W he (x-unitStep j) (by rw [hv]; exact hl) (by rw [hv]; exact hr)]

omit [∀ a, NeZero (N a)] in
theorem across_extend {i j : Fin 4} (h : i ≠ j) {m a b : ℕ} {X : F}
    (hx : Fits i m a b X) (r : ℕ) : Fits i m a b (extend j r X) := by
  have he : Fits i m a b (forwardN j r X) ∧ Fits i m a b (backwardN j r X) := by
    induction r with
    | zero => exact ⟨hx,hx⟩
    | succ r ih => exact ⟨(fits_across h ih.1).1,(fits_across h ih.2).2⟩
  exact fits_mid he.1 he.2

omit [∀ a, NeZero (N a)] in
theorem fits_forward {i : Fin 4} {m a b : ℕ} {X : F} (hn : N i = 2 * m)
    (r : ℕ) (hx : Fits i m (a + r) b X) : Fits i m a (b + r) (forwardN i r X) := by
  induction r generalizing a with
  | zero => exact hx
  | succ r ih =>
    apply fits_front hn
    apply ih
    rwa [show a+1+r = a+(r+1) by omega]

theorem fits_backward {i : Fin 4} {m a b : ℕ} {X : F} (hn : N i = 2 * m)
    (r : ℕ) (hx : Fits i m a (b + r) X) : Fits i m (a + r) b (backwardN i r X) := by
  induction r generalizing b with
  | zero => exact hx
  | succ r ih =>
    apply fits_rear hn
    apply ih
    rwa [show b+1+r = b+(r+1) by omega]

theorem fits_extend {i : Fin 4} {m r : ℕ} {X : F} (hn : N i = 2 * m)
    (hx : Fits i m r r X) : Fits i m (2*r) (2*r) (extend i r X) := by
  have hl : Fits i m 0 (r+r) (forwardN i r X) := fits_forward hn r (by simpa using hx)
  have hr : Fits i m (r+r) 0 (backwardN i r X) := fits_backward hn r (by simpa using hx)
  exact fits_mid (fits_mono hl (by omega) (by omega)) (fits_mono hr (by omega) (by omega))

theorem fits_centre {i : Fin 4} {m : ℕ} {X : F} (hn : N i = 2 * m)
    (hx : Fits i m 0 1 X) : Fits i m 1 1 (centre i X) :=
  fits_mid (fits_mono hx (by decide) le_rfl)
    (fits_mono (fits_rear (a := 0) (b := 0) hn hx) le_rfl (by decide))

theorem raw_fits {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N i = 2 * m) :
    Fits (N := N) i m 0 1 (raw i j) := by
  intro U W he x _ hr
  have hh := reads_line h (by omega) he (x := x) (k := 0) (by omega)
  rw [line_start,line_start] at hh
  exact hh

theorem tile_first {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N i = 2 * m) (k : ℕ) :
    Fits (N := N) i m (2^k) (2^k) (tile i j k) := by
  induction k with
  | zero =>
    have he := fits_centre hn (raw_fits (N := N) h hn)
    exact fits_mid he (fits_across h he).2
  | succ k ih =>
    rw [tile,pow_succ']
    exact across_extend h (fits_extend hn ih) _

theorem tile_second {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N j = 2 * m) (k : ℕ) :
    Fits (N := N) j m (2^k) (2^k) (tile i j k) := by
  induction k with
  | zero =>
    have he : Fits (N := N) j m 0 1 (raw i j) := by
      intro U W huv x hl hr
      rw [raw,raw,magnetic_anti U i j,magnetic_anti W i j,Pi.neg_apply,Pi.neg_apply]
      exact congrArg Neg.neg (raw_fits h.symm hn U W huv x hl hr)
    exact fits_centre hn (fits_mid he (fits_across h.symm he).2)
  | succ k ih =>
    rw [tile,pow_succ']
    exact fits_extend hn (across_extend h.symm ih _)

def moment (t : ℝ) (X : F) := E t N (fun U ↦ mass (X U))

def bracket (t : ℝ) (X Z : F) := E t N (fun U ↦ pairing (X U) (Z U))

theorem bracket_at_zero {X Z : F} (hx : Regular X) (hz : Regular Z) (t : ℝ) :
    bracket t X Z = V * E t N (fun U ↦ D (X U 0) (Z U 0)) := by
  let f (x : Λ) (U : Ω) := D (X U x) (Z U x)
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) := (hx.cont x).inner (hz.cont x)
  have he (x : Λ) : E t N (f x) = E t N (f 0) := by
    have hs (U : Ω) : f x (shiftConfig x U) = f 0 U := by
      have h1 := hx.shift U 0 x
      have h2 := hz.shift U 0 x
      rw [zero_add] at h1 h2
      unfold f
      rw [h1,h2]
    rw [← ymExpect4D_shiftConfig χ t x (f x)]
    simp_rw [hs]
  unfold bracket pairing
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hf]
  simp_rw [he,sum_const,card_univ,nsmul_eq_mul]
  rfl

omit [∀ a, NeZero (N a)] in
theorem opposite {i : Fin 4} {X : F} (ho : mirror i X = -X) (r : ℕ) :
    mirror i (forwardN i r X) = -backwardN i r X := by
  induction r with
  | zero => exact ho
  | succ r ih => rw [forwardN,backwardN,mirror_front,ih,rear_neg]

theorem halves {X : F} (hx : Regular X) {i : Fin 4} (ho : mirror i X = -X)
    {m r : ℕ} (hn : N i = 2 * m) (hr : 2 * r ≤ m) (hs : Fits i m r r X) (t : ℝ) :
    bracket t (backwardN i r X) (forwardN i r X) ≤ 0 := by
  have hm : 0 < m := by have h := NeZero.pos (N i); omega
  have hf := forward_field hx i r
  have hg := backward_field hx i r
  have hl : Fits i m 0 (r+r) (forwardN i r X) := fits_forward hn r (by simpa using hs)
  have hb : ((0 : Λ) i).val + (r+r) ≤ m := by simp; omega
  have hp := reflected_vector hn hm («F» := fun U ↦ forwardN i r X U 0)
    (hf.cont 0) (fun U ↦ hf.pure _ _) (fun U W he ↦ hl U W he 0 (by simp) hb) t
  have he (U : Ω) :
      forwardN i r X (reflLinkConfigAxis i U) 0 = -backwardN i r X U 0 := by
    have h := congrFun (congrFun (opposite ho r) U) (0 : Λ)
    rw [mirror,show reflSiteAxis i (0 : Λ) = 0 by simp [reflSiteAxis]] at h
    exact h
  simp_rw [he,inner_neg_left] at hp
  rw [ymExpect4D_neg] at hp
  rw [bracket_at_zero hg hf]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonneg.mp hp)

theorem front_mass (i : Fin 4) (X : F) (U : Ω) :
    mass (front i X U) = mass (X U) := by
  rw [← identity,front,same_step,identity]

theorem rear_mass (i : Fin 4) (X : F) (U : Ω) :
    mass (rear i X U) = mass (X U) := by
  rw [← front_mass i (rear i X),front_rear]

theorem forward_mass (i : Fin 4) (r : ℕ) (X : F) (U : Ω) :
    mass (forwardN i r X U) = mass (X U) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [forwardN,front_mass,ih]

theorem backward_mass (i : Fin 4) (r : ℕ) (X : F) (U : Ω) :
    mass (backwardN i r X U) = mass (X U) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [backwardN,rear_mass,ih]

theorem mid_mass (X Z : F) (U : Ω) :
    4 * mass (mid X Z U) = mass (X U) + mass (Z U) + 2 * pairing (Z U) (X U) := by
  rw [← identity,mid,pairing_smul,pairing_symm,pairing_smul,pairing_add_right,
    pairing_symm _ (X U),pairing_symm _ (Z U),pairing_add_right,pairing_add_right,
    identity,identity,pairing_symm (X U)]
  ring

theorem moment_mid {X Z : F} (hx : Regular X) (hz : Regular Z) (t : ℝ) :
    4 * moment t (mid X Z) = moment t X + moment t Z + 2 * bracket t Z X := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun U ↦ mass (X U) + mass (Z U)) :=
    (mass_cont hx.cont).add (mass_cont hz.cont)
  have hb : Continuous (fun U ↦ 2 * pairing (Z U) (X U)) :=
    continuous_const.mul (pairing_cont hz.cont hx.cont)
  unfold moment bracket
  rw [← ymExpect4D_const_mul]
  simp_rw [mid_mass]
  rw [ymExpect4D_add G hc t N ha hb,ymExpect4D_const_mul,
    ymExpect4D_add G hc t N (mass_cont hx.cont) (mass_cont hz.cont)]

theorem centre_le {X : F} (hx : Regular X) (i : Fin 4) (t : ℝ) :
    moment t (centre i X) ≤ moment t X := by
  apply ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (mass_cont (centre_field hx i).cont) (mass_cont hx.cont)
  intro U
  have he := mid_mass X (rear i X) U
  rw [rear_mass] at he
  have hh := mass_nn (X U - rear i X U)
  rw [← identity,pairing_sub_right,pairing_symm,pairing_sub_right,
    pairing_symm (_ - _),pairing_sub_right,identity,identity,rear_mass,
    pairing_symm (X U)] at hh
  rw [centre]
  linarith only [he,hh]

theorem extend_half {X : F} (hx : Regular X) {i : Fin 4} (ho : mirror i X = -X)
    {m r : ℕ} (hn : N i = 2 * m) (hr : 2 * r ≤ m) (hs : Fits i m r r X) (t : ℝ) :
    2 * moment t (extend i r X) ≤ moment t X := by
  have hh := moment_mid (forward_field hx i r) (backward_field hx i r) t
  have h1 : moment t (forwardN i r X) = moment t X := by simp only [moment,forward_mass]
  have h2 : moment t (backwardN i r X) = moment t X := by simp only [moment,backward_mass]
  rw [h1,h2] at hh
  rw [extend]
  linarith only [hh,halves hx ho hn hr hs t]

theorem tile_step {i j : Fin 4} (h : i ≠ j) {m n : ℕ}
    (hi : N i = 2 * m) (hj : N j = 2 * n)
    {k : ℕ} (hl : 2 * 2 ^ k ≤ m) (hr : 2 * 2 ^ k ≤ n) (t : ℝ) :
    4 * moment (N := N) t (tile i j (k+1)) ≤ moment (N := N) t (tile i j k) := by
  have hx := tile_field (N := N) i j k
  have ho := tile_odd (N := N) h k
  have ha := extend_half hx ho.1 hi hl (tile_first h hi k) t
  have hb := extend_half (extend_field hx i (2 ^ k)) (extend_odd ho.2 i (2 ^ k))
    hj hr (across_extend h.symm (tile_second h hj k) (2 ^ k)) t
  rw [tile]
  linarith only [ha,hb]

theorem area {i j : Fin 4} (h : i ≠ j) {m n : ℕ}
    (hi : N i = 2 * m) (hj : N j = 2 * n)
    {k : ℕ} (hl : 2 ^ k ≤ m) (hr : 2 ^ k ≤ n) (t : ℝ) :
    4^k * moment (N := N) t (tile i j k) ≤ moment (N := N) t (raw i j) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,tile]
    have hx := raw_field (N := N) i j
    exact (centre_le (centre_field hx i) j t).trans (centre_le hx i t)
  | succ k ih =>
    rw [pow_succ'] at hl hr
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (tile_step h hi hj hl hr t)
      (by positivity : (0 : ℝ) ≤ 4^k)).trans (ih (by omega) (by omega))

theorem area_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j) :
    t * 4^k * moment (N := N) t (tile i j k) ≤ 3 * V := by
  obtain ⟨m,hi,_⟩ := he i
  obtain ⟨n,hj,_⟩ := he j
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (area (k := k) h hi hj (by omega) (by omega) t) ht.le).trans
    (field_mean he ht i j)

theorem at_site {X : F} (hx : Regular X) (x : Λ) (t : ℝ) :
    moment t X = V * E t N (fun U ↦ ‖X U x‖^2) := by
  have hh := bracket_at_zero hx hx t
  simp only [bracket,identity,real_inner_self_eq_norm_sq] at hh
  have hs (U : Ω) : X (shiftConfig x U) x = X U 0 := by
    simpa only [zero_add] using hx.shift U 0 x
  rw [← ymExpect4D_shiftConfig χ t x (fun U ↦ ‖X U x‖^2)]
  simp_rw [hs]
  exact hh

theorem area_per_site (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j)
    (x : Λ) :
    t * 4^k * E t N (fun U ↦ ‖tile i j k U x‖^2) ≤ 3 := by
  have ha := area_estimate he ht h hl hr
  rw [at_site (tile_field _ _ _) x] at ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < V)
  linarith only [ha]

end
end Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D
