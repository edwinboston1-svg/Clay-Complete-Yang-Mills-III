/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
import Aperanton.WilsonLatticeGroup4D
import Aperanton.LatticeSchwingerO4
import Aperanton.ReflectionEstimateForMovingWilsonDirections4D
import Aperanton.LayerReflectionConfig4D
import Aperanton.ClaySpecFieldChecks4D
import Aperanton.MonopoleFreeOpenCylinder4D

/-!
# Nonpositive magnetic correlations along a straight line

Take a face in directions i and j and transport its imaginary part
back along the i axis. Reflecting reverses the face. The resulting
inverse link completes the transport between the two readings.
Site reflection positivity in the three Pauli components therefore
gives a nonpositive expectation for a pair at any odd separation
strictly below the period, at arbitrary Wilson coupling.

For the even distances, use reflection through a layer. The change
of variables on the two blocks introduces the adjoint of the cut
link in the pairing. This is exactly the missing transport step.
The result holds at every nonnegative coupling in every direction.
-/

namespace Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D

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
local notation "V" => (Fintype.card (Site4D N) : ℝ)

def line (U : Ω) (i j : Fin 4) (k : ℕ) := (advance U i ^ k) (magnetic U i j)

def pair (i j : Fin 4) (k : ℕ) (x : Λ) (U : Ω) :=
  D (magnetic U i j x) (line U i j k x)

theorem line_start (U : Ω) (i j : Fin 4) : line U i j 0 = magnetic U i j := by
  rw [line,pow_zero]
  rfl

theorem line_next (U : Ω) (i j : Fin 4) (k : ℕ) :
    line U i j (k+1) = advance U i (line U i j k) := by
  rw [line,pow_succ']
  rfl

theorem line_pure (U : Ω) (i j : Fin 4) (k : ℕ) : Traceless (line U i j k) := by
  induction k with
  | zero => rw [line_start]; exact magnetic_pure _ _ _
  | succ k ih =>
    intro y
    rw [line_next,advance_at,rotate_re (u_ne _ _ _)]
    exact ih _

theorem line_cont (i j : Fin 4) (k : ℕ) (x : Λ) :
    Continuous (fun U : Ω ↦ line U i j k x) := by
  induction k generalizing x with
  | zero => simp_rw [line_start]; exact magnetic_cont _ _ _
  | succ k ih =>
    simp_rw [line_next]
    exact adv_cont (X := fun U ↦ line U i j k) ih i x

theorem pair_cont (i j : Fin 4) (k : ℕ) (x : Λ) : Continuous (pair i j k x) :=
  (magnetic_cont i j x).inner (line_cont i j k x)

theorem square_shift (U : Ω) (i j : Fin 4) (x v : Λ) :
    squareQ (shiftConfig v U) i j (x+v) = squareQ U i j x := by
  simp only [squareQ,loop,path,add_right_comm x v,shiftConfig_apply]

theorem line_shift (U : Ω) (i j : Fin 4) (k : ℕ) (x v : Λ) :
    line (shiftConfig v U) i j k (x+v) = line U i j k x := by
  induction k generalizing x with
  | zero => rw [line_start,line_start,magnetic,square_shift,magnetic]
  | succ k ih =>
    rw [line_next,line_next,advance_at,advance_at,add_right_comm x v,ih,u,shiftConfig_apply,u]

theorem pair_shift (i j : Fin 4) (k : ℕ) (x v : Λ) (U : Ω) :
    pair i j k (x+v) (shiftConfig v U) = pair i j k x U := by
  rw [pair,pair,line_shift,magnetic,square_shift,magnetic]

theorem pair_mean [∀ a, NeZero (N a)] (i j : Fin 4) (k : ℕ) (x y : Λ) (t : ℝ) :
    E t N (pair i j k x) = E t N (pair i j k y) := by
  rw [← ymExpect4D_shiftConfig χ t (x-y) (pair i j k x)]
  exact congrArg (E t N) (funext fun U ↦ by
    simpa only [show y + (x-y) = x by abel] using pair_shift i j k y (x-y) U)

theorem reflect_forward (i : Fin 4) (x : Λ) :
    reflSiteAxis i (x+unitStep i) = reflSiteAxis i x - unitStep i := by
  funext a
  by_cases h : a = i
  · subst a
    simp [reflSiteAxis,unit_val,sub_eq_add_neg,add_comm]
  simp [reflSiteAxis,h,unit_val]

theorem reflect_other {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    reflSiteAxis i (x+unitStep j) = reflSiteAxis i x + unitStep j := by
  funext a
  by_cases ha : a = i
  · subst a; simp [reflSiteAxis,h,unit_val]
  simp [reflSiteAxis,ha]

theorem reversed_axis (U : Ω) (i : Fin 4) (x : Λ) :
    u (reflLinkConfigAxis i U) i x = (u U i (reflSiteAxis i x-unitStep i))⁻¹ := by
  have he : Function.update x i (-x i - 1) = reflSiteAxis i x - unitStep i := by
    funext a
    by_cases ha : a = i
    · subst a; simp [reflSiteAxis,unit_val]
    simp [reflSiteAxis,unit_val,ha]
  rw [u,reflLinkConfigAxis_apply,ite_eq_left rfl,he,quat_inv,u]

theorem reversed_transverse (U : Ω) {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    u (reflLinkConfigAxis i U) j x = u U j (reflSiteAxis i x) := by
  rw [u,reflLinkConfigAxis_apply,ite_eq_right h.symm,u]

theorem reversed_square (U : Ω) {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    squareQ (reflLinkConfigAxis i U) i j x =
      rotate (u U i (reflSiteAxis i x-unitStep i))⁻¹
        (squareQ U j i (reflSiteAxis i x-unitStep i)) := by
  rw [square_formula,reversed_axis,reversed_transverse U h,reversed_transverse U h,
    reversed_axis,reflect_forward,reflect_other h,
    show reflSiteAxis i x + unitStep j - unitStep i =
      reflSiteAxis i x - unitStep i + unitStep j by abel,
    rotate_val,square_formula,sub_add_cancel,inv_inv,mul_inv_rev,inv_inv,mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel₀ (u_ne _ _ _),mul_one]

theorem reversed_magnetic (U : Ω) {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    magnetic (reflLinkConfigAxis i U) i j x =
      -rotate (u U i (reflSiteAxis i x-unitStep i))⁻¹
        (magnetic U i j (reflSiteAxis i x-unitStep i)) := by
  rw [magnetic,reversed_square U h,rotate_im (inv_ne_zero (u_ne _ _ _)),
    ← magnetic,magnetic_anti U j i,Pi.neg_apply,map_neg]

theorem rotate_back (U : Ω) (i : Fin 4) (x : Λ) (v : ℍ) (Z : Y) :
    D (rotate (u U i (x-unitStep i))⁻¹ v) (Z x) =
      D v (advance U i Z (x-unitStep i)) := by
  rw [rotate_dual (show ‖(u U i (x-unitStep i))⁻¹‖ = 1 by rw [norm_inv,length_u,inv_one]),
    inv_inv,advance_at,sub_add_cancel]

theorem mirrored_pair (U : Ω) {i j : Fin 4} (h : i ≠ j) (k l : ℕ) (x : Λ) :
    D (line (reflLinkConfigAxis i U) i j k x) (line U i j l (reflSiteAxis i x)) =
      -pair i j (k+l+1) (reflSiteAxis i x - (k+1) • unitStep i) U := by
  induction k generalizing x l with
  | zero =>
    rw [line_start,reversed_magnetic U h,inner_neg_left,rotate_back,← line_next,pair,
      zero_add,zero_add,one_smul]
  | succ k ih =>
    rw [line_next,advance_at,reversed_axis,rotate_back,← line_next,← reflect_forward,ih,
      reflect_forward,show k+(l+1)+1 = k+1+l+1 by omega,
      show reflSiteAxis i x - unitStep i - (k+1) • unitStep i =
        reflSiteAxis i x - (k+1+1) • unitStep i by simp only [succ_nsmul]; abel]

variable [∀ a, NeZero (N a)]

theorem reads_line {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hm : N i ≠ 1)
    {U W : Ω} (he : ∀ e, ¬isNegHalfLinkAxis i m e → U e = W e)
    {k : ℕ} {x : Λ} (hk : (x i).val + k < m) :
    line U i j k x = line W i j k x := by
  induction k generalizing x with
  | zero =>
    have hl : (x i).val < m := by omega
    have ho := ZMod.val_one'' hm
    have hv : ((x + unitStep i : Λ) i).val ≤ m := by
      simp only [Pi.add_apply,unit_val,↓reduceIte,ZMod.val_add,ho]
      exact (Nat.mod_le _ _).trans hl
    have hw : ((x + unitStep j : Λ) i).val < m := by simpa [unit_val,h] using hl
    rw [line_start,line_start,magnetic,magnetic,squareQ,squareQ,loop,loop,path,path,path,path,
      he (x,i) (by simp [isNegHalfLinkAxis,hl]),
      he (x,j) (by simp [isNegHalfLinkAxis,h.symm,hl.le]),
      he (x+unitStep i,j) (by simpa only [isNegHalfLinkAxis,ite_eq_right h.symm,not_lt] using hv),
      he (x+unitStep j,i) (by simpa only [isNegHalfLinkAxis,↓reduceIte,not_le] using hw)]
  | succ k ih =>
    have hl : (x i).val < m := by omega
    have ho := ZMod.val_one'' hm
    have hv : ((x + unitStep i : Λ) i).val + k < m := by
      simp only [Pi.add_apply,unit_val,↓reduceIte,ZMod.val_add,ho]
      have hb := Nat.mod_le ((x i).val+1) (N i)
      omega
    rw [line_next,line_next,advance_at,advance_at,ih hv,u,u,he (x,i)
      (by simp [isNegHalfLinkAxis,hl])]

theorem pauli_dot {q : ℍ} (h : q.re = 0) (v : ℍ) :
    D q v = ∑ a, D (basis a) q * D (basis a) v := by
  conv_lhs => rw [← expand_pure h,sum_inner]
  simp only [real_inner_smul_left]

theorem reflected_vector {i : Fin 4} {m : ℕ} (hm : N i = 2 * m) (hp : 0 < m)
    {F : Ω → ℍ} (hf : Continuous F) (hq : ∀ U, (F U).re = 0)
    (hs : ∀ U W, (∀ e, ¬isNegHalfLinkAxis i m e → U e = W e) → F U = F W) (t : ℝ) :
    0 ≤ E t N (fun U ↦ D (F (reflLinkConfigAxis i U)) (F U)) := by
  let f (a : Fin 3) (U : Ω) := D (basis a) (F U)
  let g (a : Fin 3) (U : Ω) := f a (reflLinkConfigAxis i U) * f a U
  have hc (a : Fin 3) : Continuous (f a) := continuous_const.inner hf
  have hd : Continuous (reflLinkConfigAxis i : Ω → Ω) :=
    continuous_actConf G _ (reflAxisCompat i N)
  have hg (a : Fin 3) (_ : a ∈ univ) : Continuous (g a) := ((hc a).comp hd).mul (hc a)
  have he : (fun U ↦ D (F (reflLinkConfigAxis i U)) (F U)) = fun U ↦ ∑ a, g a U :=
    funext fun U ↦ pauli_dot (hq _) _
  rw [he,Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ g hg]
  exact sum_nonneg fun a _ ↦ ymExpect4D_site_reflection_positive_axis G i hm hp
    (continuous_charPlaq G su2FundRep) (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) t (hc a) (fun U W hw ↦ by unfold f; rw [hs U W hw])

theorem odd_pair {i j : Fin 4} (h : i ≠ j) {m k : ℕ} (hm : N i = 2 * m)
    (hk : k < m) (x : Λ) (t : ℝ) :
    E t N (pair i j (k+k+1) x) ≤ 0 := by
  have h0 : ((0 : Λ) i).val + k < m := by simpa using hk
  have hh := reflected_vector hm (by omega) (F := fun U ↦ line U i j k 0)
    (line_cont i j k 0) (fun U ↦ line_pure U i j k 0)
    (fun _ _ he ↦ reads_line h (by omega) he h0) t
  have he (U : Ω) : D (line (reflLinkConfigAxis i U) i j k 0) (line U i j k 0) =
      -pair i j (k+k+1) (0 - (k+1) • unitStep i) U := by
    simpa only [show reflSiteAxis i (0 : Λ) = 0 by simp [reflSiteAxis]] using
      mirrored_pair U h k k 0
  simp_rw [he] at hh
  rw [ymExpect4D_neg,pair_mean i j _ _ x] at hh
  exact neg_nonneg.mp hh

open Aperanton.ClaySpecFieldChecks4D (shiftSite4D_eq_add_single)

omit [∀ a, NeZero (N a)] in
theorem gauge_path (g : Λ → G) (U : Ω) (i j : Fin 4) (x : Λ) :
    path (gaugeTransform4D g U) i j x =
      g x * path U i j x * (g (x+unitStep i+unitStep j))⁻¹ := by
  simp only [path,gaugeTransform4D,shiftSite4D_eq_add_single,unitStep]
  group

omit [∀ a, NeZero (N a)] in
theorem gauge_magnetic (g : Λ → G) (U : Ω) (i j : Fin 4) (x : Λ) :
    magnetic (gaugeTransform4D g U) i j x = rotate (quat (g x)) (magnetic U i j x) := by
  have he : loop (gaugeTransform4D g U) i j x = g x * loop U i j x * (g x)⁻¹ := by
    rw [loop,gauge_path,gauge_path,add_right_comm x (unitStep j),loop]
    group
  rw [magnetic,squareQ,he,quat_mul,quat_mul,quat_inv,← rotate_val,
    rotate_im (quat_ne _),magnetic,squareQ]

omit [∀ a, NeZero (N a)] in
theorem gauge_line (g : Λ → G) (U : Ω) (i j : Fin 4) (k : ℕ) (x : Λ) :
    line (gaugeTransform4D g U) i j k x = rotate (quat (g x)) (line U i j k x) := by
  induction k generalizing x with
  | zero => rw [line_start,line_start,gauge_magnetic]
  | succ k ih =>
    have he : u (gaugeTransform4D g U) i x =
        quat (g x) * u U i x * (quat (g (x+unitStep i)))⁻¹ := by
      simp only [u,gaugeTransform4D,shiftSite4D_eq_add_single,unitStep,quat_mul,quat_inv]
    rw [line_next,line_next,advance_at,advance_at,he,ih]
    simp only [rotate_val,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left₀ (quat_ne _)]

section Layer

open MeasureTheory
open Aperanton.ContinuumRungBridge4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.LayerReflectionForm4D
open Aperanton.LayerReflectionConfig4D Aperanton.PositiveFormShift
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D (aligned alignedRead aligned_form)

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
local notation "T" => cons4 (2 * (m + 1)) Ms
local notation "X" => Block G Ms m
local notation "W" => (Link4D T → G)

/-- After alignment one can square a reading carrying colour at the cut. -/
theorem positive_aligned (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    {A : X → ℝ} (ha : Continuous A) :
    0 ≤ E t T (alignedRead hm fun p ↦ A p.1 * A p.2) := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (fun p : X × X ↦ A p.1 * A p.2) :=
    (ha.comp continuous_fst).mul (ha.comp continuous_snd)
  let H : X → ℝ := halfW (wilsonP χ t)
  have hh : Continuous H := continuous_halfW (continuous_wilsonP hc t)
  have hp := isPosForm_kMir (Ms := Ms) (m := m)
    (continuous_charFeat su2FundRep) (charPlaq_feat su2FundRep) ht (fun x ↦ A x * H x) (ha.mul hh)
  unfold ymExpect4D
  rw [aligned_form hc (charPlaq_conj G su2FundRep) (charPlaq_inv G su2FundRep) t hm hf]
  refine div_nonneg (hp.trans_eq ?_) (wilsonPartition4D_pos G hc t _).le
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p ↦ ?_
  dsimp only [H]
  ring

omit [∀ a, NeZero (Ms a)] in
/-- Keep the rotation of the initial slice in the half-block identity. -/
theorem bottom_rotation (hm : 0 < m) {F : W → ℝ} (hs : ReadsHalf m F)
    (g : Site3D Ms → G) (x y : X) :
    halfFn F (gaugeBot hm g x) =
      F (gaugeTransform4D (sliceGauge (0 : Fin (m + 1)) g) (blockEquiv G Ms m (x,y))) := by
  unfold halfFn
  refine hs _ _ (eq_off_negHalf (fun j ↦ ?_) (fun j ↦ ?_))
  · rw [sliceAt_blockEquiv_lo, sliceAt_gaugeTransform4D, sliceAt_blockEquiv_lo]
    by_cases hj : j = 0
    · subst hj
      exact (bS_gaugeBot_zero hm g x).trans
        (gauge3D_of_eq (fun y ↦ (sliceGauge_cons_self (0 : Fin (m + 1)) g y).symm) (bS x 0))
    · exact (bS_gaugeBot_of_ne hm g x hj).trans
        (gauge3D_of_eq_one (fun y ↦ sliceGauge_cons_ne hj g y) (bS x j)).symm
  · funext y
    rw [timeAt_blockEquiv_lo_inner, timeAt_gaugeTransform4D, timeAt_blockEquiv_lo_inner,
      timeLo_castSucc_add_one, sliceGauge_cons_ne (Fin.succ_ne_zero j) g y, inv_one, mul_one]
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      have h0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
      rw [h0, sliceGauge_cons_self]
      exact congrFun (bI_gaugeBot_zero hm g x) y
    · have hc : j.castSucc ≠ (0 : Fin (m + 1)) := fun h ↦ by
        have hv : (j.castSucc : ℕ) = ((0 : Fin (m + 1)) : ℕ) := congrArg Fin.val h
        have hv' : (j : ℕ) = ((⟨0, hm⟩ : Fin m) : ℕ) := hv
        exact hj (Fin.ext hv')
      rw [sliceGauge_cons_ne hc g y, one_mul]
      exact congrFun (bI_gaugeBot_of_ne hm g x hj) y

omit [∀ a, NeZero (Ms a)] in
/-- At the opposite end the same rotation acts on the last slice. -/
theorem top_rotation (hm : 0 < m) {F : W → ℝ} (hs : ReadsHalf m F)
    (g : Site3D Ms → G) (x : X) :
    halfFn F (revBlock (gaugeBot hm g x)) =
      F (gaugeTransform4D (sliceGauge (Fin.last m) g)
        (blockEquiv G Ms m (revBlock x, fun _ ↦ 1))) := by
  unfold halfFn
  refine hs _ _ (eq_off_negHalf (fun j ↦ ?_) (fun j ↦ ?_))
  · rw [sliceAt_blockEquiv_lo, sliceAt_gaugeTransform4D, sliceAt_blockEquiv_lo, bS_revBlock,
      bS_revBlock]
    by_cases hj : j = Fin.last m
    · subst hj
      rw [Fin.rev_last]
      exact (bS_gaugeBot_zero hm g x).trans
        (gauge3D_of_eq (fun y ↦ (sliceGauge_cons_self (Fin.last m) g y).symm) (bS x 0))
    · have hr : j.rev ≠ 0 := fun h ↦ hj (by
        have h1 := congrArg Fin.rev h
        rwa [Fin.rev_rev, Fin.rev_zero] at h1)
      exact (bS_gaugeBot_of_ne hm g x hr).trans
        (gauge3D_of_eq_one (fun y ↦ sliceGauge_cons_ne hj g y) (bS x j.rev)).symm
  · funext y
    rw [timeAt_blockEquiv_lo_inner, timeAt_gaugeTransform4D, timeAt_blockEquiv_lo_inner,
      timeLo_castSucc_add_one, sliceGauge_cons_ne (Fin.castSucc_ne_last j) g y, one_mul]
    have hjlt := j.isLt
    by_cases hs : j.succ = Fin.last m
    · have h1 : (j : ℕ) + 1 = m := by
        have h2 := congrArg Fin.val hs
        rwa [Fin.val_succ, Fin.val_last] at h2
      have hr : j.rev = ⟨0, hm⟩ := Fin.ext (by
        change (j.rev : ℕ) = 0
        rw [Fin.val_rev]
        omega)
      have hL : bI (revBlock (gaugeBot hm g x)) j y = (g y * bI x ⟨0, hm⟩ y)⁻¹ := by
        change (bI (gaugeBot hm g x) j.rev y)⁻¹ = (g y * bI x ⟨0, hm⟩ y)⁻¹
        rw [hr]
        exact congrArg (fun u : G ↦ u⁻¹) (congrFun (bI_gaugeBot_zero hm g x) y)
      have hR : bI (revBlock x) j y = (bI x ⟨0, hm⟩ y)⁻¹ := by
        change (bI x j.rev y)⁻¹ = (bI x ⟨0, hm⟩ y)⁻¹
        rw [hr]
      rw [hs, sliceGauge_cons_self, hL, hR, mul_inv_rev]
    · have hr : j.rev ≠ ⟨0, hm⟩ := fun h ↦ hs (Fin.ext (by
        have h1 : (j.rev : ℕ) = ((⟨0, hm⟩ : Fin m) : ℕ) := congrArg Fin.val h
        have h2 : (j.rev : ℕ) = 0 := h1
        rw [Fin.val_rev] at h2
        rw [Fin.val_succ, Fin.val_last]
        omega))
      rw [sliceGauge_cons_ne hs g y, inv_one, mul_one]
      change (bI (gaugeBot hm g x) j.rev y)⁻¹ = (bI x j.rev y)⁻¹
      rw [bI_gaugeBot_of_ne hm g x hr]

omit [∀ a, NeZero (Ms a)] in
theorem cut_site :
    shift0Site (-1) (0 : Site4D T) =
      consSite4D (timeHi m (Fin.last m)) (Fin.tail (0 : Site4D T)) := by
  have hh : timeHi m (Fin.last m) = -1 := by
    have he := timeHi_last_add_one m
    rw [timeLo,Fin.val_zero,Nat.cast_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  funext b
  refine Fin.cases ?_ (fun a ↦ ?_) b
  · rw [shift0Site,Function.update_self,consSite4D_zero,hh]
    change (0 : ZMod (2 * (m+1))) + ((-1 : ℤ) : ZMod (2 * (m+1))) = -1
    simp
  rw [shift0Site,Function.update_of_ne (Fin.succ_ne_zero a),consSite4D_succ]
  rfl

omit [∀ a, NeZero (Ms a)] in
theorem cut_link (x y : X) :
    u (shift0Conf (-1) (blockEquiv G Ms m (x,y))) 0 0 =
      quat (bC y (Fin.tail (0 : Site4D T))) := by
  rw [u,shift0Conf,cut_site,← timeAt_blockEquiv_hi_cut G Ms m x y]
  rfl

omit [∀ a, NeZero (N a)] in
theorem one_time (U : Ω) :
    shift0Conf (-1) U = shiftConfig (unitStep 0) U := by
  funext e
  obtain ⟨x,i⟩ := e
  have he : shift0Site (-1) x + unitStep 0 = x := by
    funext b
    by_cases hb : b = 0
    · subst b; simp [shift0Site,unit_val]
    simp [shift0Site,unit_val,hb]
  have h := (shiftConfig_apply (unitStep 0) U (shift0Site (-1) x) i).symm
  rw [he] at h
  exact h

omit [∀ a, NeZero (Ms a)] in
theorem cut_step (x y : X) (j : Fin 4) (k : ℕ) :
    line (shift0Conf (-1) (blockEquiv G Ms m (x,y))) 0 j (k+1) 0 =
      rotate (quat (bC y (Fin.tail (0 : Site4D T)))) (line (blockEquiv G Ms m (x,y)) 0 j k 0) := by
  rw [line_next,advance_at,cut_link,one_time,line_shift]

def component (j : Fin 4) (k : ℕ) (a : Fin 3) (U : Ω) :=
  D (basis a) (line U 0 j k 0)

omit [∀ a, NeZero (N a)] in
theorem component_cont (j : Fin 4) (k : ℕ) (a : Fin 3) :
    Continuous (component (N := N) j k a) :=
  continuous_const.inner (line_cont 0 j k 0)

theorem read_component {j : Fin 4} (h : 0 ≠ j) {k : ℕ} (hk : k < m) (a : Fin 3) :
    ReadsHalf m (component (N := T) j k a) := by
  intro U U' hUV
  have hn : T 0 ≠ 1 := by rw [cons4_zero]; omega
  have h0 : ((0 : Site4D T) 0).val + k < m := by
    change (0 : ZMod (2 * (m+1))).val + k < m
    simpa using hk
  exact congrArg (fun q ↦ D (basis a) q) (reads_line h hn (m := m)
    (fun e he ↦ hUV e he) h0)

theorem left_read {j : Fin 4} (h : 0 ≠ j) {k : ℕ} (hk : k < m)
    (hm : 0 < m) (a : Fin 3) (x y : X) :
    halfFn (component j k a) (gaugeBot hm (bC y) x) =
      D (basis a) (line (shift0Conf (-1) (blockEquiv G Ms m (x,y))) 0 j (k+1) 0) := by
  rw [bottom_rotation hm (read_component h hk a) _ _ y,component,gauge_line,cut_step]
  have h0 : sliceGauge (0 : Fin (m + 1)) (bC y) (0 : Site4D T) =
      bC y (Fin.tail (0 : Site4D T)) := by
    unfold sliceGauge
    apply ite_eq_left
    exact ZMod.val_zero
  rw [h0]

theorem right_read {j : Fin 4} (h : 0 ≠ j) {k : ℕ} (hk : k < m)
    (hm : 0 < m) (a : Fin 3) (x y : X) :
    halfFn (component j k a) (revBlock (gaugeBot hm (bC x) y)) =
      component j k a (layerRefl (blockEquiv G Ms m (x,y))) := by
  rw [top_rotation hm (read_component h hk a),halfFn_layerRefl (read_component h hk a),
    halfFn,component,component,gauge_line]
  have h0 : sliceGauge (Fin.last m) (bC x) (0 : Site4D T) = 1 :=
    sliceGauge_of_ne (by
      change (0 : ZMod (2 * (m+1))).val ≠ m
      rw [ZMod.val_zero]
      exact hm.ne)
  rw [h0,quat_one,rotate_val,inv_one,one_mul,mul_one]

def crossed (j : Fin 4) (k : ℕ) (a : Fin 3) (U : Ω) :=
  component j k a (layerRefl U) * component j (k+1) a (shift0Conf (-1) U)

omit [∀ a, NeZero (N a)] in
theorem crossed_cont (j : Fin 4) (k : ℕ) (a : Fin 3) :
    Continuous (crossed (N := N) j k a) :=
  ((component_cont j k a).comp continuous_layerRefl).mul
    ((component_cont j (k+1) a).comp (SlabPolynomialCluster4D.continuous_shift0Conf G (-1)))

theorem crossed_nonneg {j : Fin 4} (h : 0 ≠ j) {k : ℕ} (hk : k < m)
    (a : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ E t T (crossed j k a) := by
  have hm : 0 < m := by omega
  let A : X → ℝ := halfFn (component j k a)
  have ha : Continuous A := continuous_halfFn (component_cont j k a)
  have he : crossed (N := T) j k a = alignedRead hm (fun p ↦ A p.1 * A p.2) := by
    funext U
    obtain ⟨⟨x,y⟩,rfl⟩ := (blockEquiv G Ms m).surjective U
    rw [alignedRead,MeasurableEquiv.symm_apply_apply]
    dsimp only [aligned,A]
    rw [left_read h hk,right_read h hk,crossed,mul_comm]
    rfl
  rw [he]
  exact positive_aligned hm ht ha

omit [∀ a, NeZero (N a)] in
theorem crossed_sum {j : Fin 4} (h : 0 ≠ j) (k : ℕ) (U : Ω) :
    ∑ a, crossed j k a U = -pair 0 j (k+(k+1)+1) (0 - (k+1) • unitStep 0)
      (shift0Conf (-1) U) := by
  have he := mirrored_pair (shift0Conf (-1) U) h k (k+1) 0
  rw [show reflSiteAxis 0 (0 : Λ) = 0 by simp [reflSiteAxis],reflLinkConfigAxis_zero,
    ← layerRefl_def,pauli_dot (line_pure (layerRefl U) _ _ _ _)] at he
  exact he

theorem even_cons {j : Fin 4} (h : 0 ≠ j) {k : ℕ} (hk : k < m)
    (x : Site4D T) {t : ℝ} (ht : 0 ≤ t) :
    E t T (pair 0 j (k+(k+1)+1) x) ≤ 0 := by
  have hh : 0 ≤ E t T (fun U ↦ ∑ a, crossed j k a U) := by
    rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ (crossed j k)
      (fun a _ ↦ crossed_cont j k a)]
    exact sum_nonneg fun a _ ↦ crossed_nonneg h hk a ht
  simp_rw [crossed_sum h] at hh
  rw [ymExpect4D_neg,ymExpect4D_shift0Conf,pair_mean _ _ _ _ x] at hh
  exact neg_nonneg.mp hh

end Layer

open Aperanton.MonopoleFreeOpenCylinder4D (ymExpect4D_perm_axes)

theorem even_zero {j : Fin 4} (h : 0 ≠ j) {m k : ℕ} (hm : N 0 = 2 * (m + 1))
    (hk : k < m) (x : Λ) {t : ℝ} (ht : 0 ≤ t) :
    E t N (pair 0 j (k+(k+1)+1) x) ≤ 0 := by
  let M : Fin 3 → ℕ := fun a ↦ N a.succ
  have hN : N = cons4 (2 * (m + 1)) M := by
    funext i
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact hm
  have haux (P : Fin 4 → ℕ) [∀ a, NeZero (P a)] (he : P = cons4 (2 * (m + 1)) M)
      (z : Site4D P) : E t P (pair 0 j (k+(k+1)+1) z) ≤ 0 := by
    subst P
    let _ : ∀ a, NeZero (M a) := fun a ↦ inferInstanceAs (NeZero (N a.succ))
    exact even_cons h hk z ht
  exact haux N hN x

omit [∀ a, NeZero (N a)] in
theorem perm_step (σ : Equiv.Perm (Fin 4)) (x : Λ) (i : Fin 4) :
    permSitePull σ (x+unitStep (σ i)) = permSitePull σ x + unitStep i := by
  simpa only [shiftSite4D_eq_add_single,unitStep] using permSitePull_shift σ x i

omit [∀ a, NeZero (N a)] in
theorem perm_magnetic (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → G)
    (i j : Fin 4) (x : Λ) :
    magnetic (permLinkConfig G (N := N) σ U) (σ i) (σ j) x =
      magnetic U i j (permSitePull σ x) := by
  simp only [magnetic,squareQ,loop,path,permLinkConfig_apply,perm_step]

omit [∀ a, NeZero (N a)] in
theorem perm_line (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → G)
    (i j : Fin 4) (k : ℕ) (x : Λ) :
    line (permLinkConfig G (N := N) σ U) (σ i) (σ j) k x =
      line U i j k (permSitePull σ x) := by
  induction k generalizing x with
  | zero => rw [line_start,line_start,perm_magnetic]
  | succ k ih =>
    rw [line_next,line_next,advance_at,advance_at,ih,perm_step,u,u,permLinkConfig_apply]

theorem perm_pair (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) (k : ℕ) (x : Λ) (t : ℝ) :
    letI : ∀ a, NeZero ((N ∘ σ) a) := fun a ↦ inferInstanceAs (NeZero (N (σ a)))
    E t N (pair (σ i) (σ j) k x) = E t (N ∘ σ) (pair i j k (permSitePull σ x)) := by
  let _ : ∀ a, NeZero ((N ∘ σ) a) := fun a ↦ inferInstanceAs (NeZero (N (σ a)))
  rw [← ymExpect4D_perm_axes G (charPlaq_inv G su2FundRep) t N σ]
  exact congrArg (E t (N ∘ σ)) (funext fun U ↦ by rw [pair,pair,perm_magnetic,perm_line])

theorem even_pair {i j : Fin 4} (h : i ≠ j) {m k : ℕ} (hm : N i = 2 * (m + 1))
    (hk : k < m) (x : Λ) {t : ℝ} (ht : 0 ≤ t) :
    E t N (pair i j (k+(k+1)+1) x) ≤ 0 := by
  let σ := Equiv.swap (0 : Fin 4) i
  have h0 : σ 0 = i := Equiv.swap_apply_left _ _
  have hj : 0 ≠ σ.symm j := by
    intro he
    exact h (h0.symm.trans ((congrArg σ he).trans (σ.apply_symm_apply j)))
  let _ : ∀ a, NeZero ((N ∘ σ) a) := fun a ↦ inferInstanceAs (NeZero (N (σ a)))
  have hn : (N ∘ σ) 0 = 2 * (m + 1) := by rw [Function.comp_apply,h0,hm]
  have he := perm_pair σ 0 (σ.symm j) (k+(k+1)+1) x t
  rw [h0,σ.apply_symm_apply] at he
  rw [he]
  exact even_zero hj hn hk _ ht

/-- Every nonzero separation before the line winds once. -/
theorem pair_nonpos {i j : Fin 4} (h : i ≠ j) (hn : Even (N i))
    {d : ℕ} (hd : 0 < d) (hu : d < N i) (x : Λ) {t : ℝ} (ht : 0 ≤ t) :
    E t N (pair i j d x) ≤ 0 := by
  obtain ⟨m,hm⟩ := hn
  by_cases ho : d % 2 = 1
  · have he : d = d/2+d/2+1 := by omega
    rw [he]
    exact odd_pair h (m := m) (by omega) (by omega) x t
  have he : d = (d/2-1)+(d/2-1+1)+1 := by omega
  rw [he]
  exact even_pair h (m := m-1) (by omega) (by omega) x ht

end
end Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D
