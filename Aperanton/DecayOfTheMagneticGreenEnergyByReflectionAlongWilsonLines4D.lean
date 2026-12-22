/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D
import Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D

/-!
# The Green energy of the actual Wilson magnetic field

Use the sign at every separation to control the second moment of
a transported sum with nonnegative weights. A triangular choice
of weights writes m times the field as a line sum minus a single
covariant difference.

Test this identity with the full four-dimensional adjoint Green
sum. The difference pays for itself in the Dirichlet form. This
gives a square-root bound for the Green pairing and inverse
square-root decay of the magnetic heat energy up to the period
squared, with all links integrated under the interacting law.
-/

namespace Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont Plane quat_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
    (identity primitive primitive_pair primitive_energy heat_nonneg heat_decreases even_overlap)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (residue terminalPart residue_cont)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)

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

variable [∀ a, NeZero (N a)]

theorem same_step (U : Ω) (i : Fin 4) (X Z : Y) :
    pairing (advance U i X) (advance U i Z) = pairing X Z := by
  have he := rise_dual U i X (advance U i Z)
  rw [rise_apply,fall_apply,retreat_advance,pairing_sub_right,pairing_symm,
    pairing_sub_right,pairing_symm _ (advance U i X),pairing_symm _ X] at he
  linarith only [he]

theorem uncarry (U : Ω) (i j : Fin 4) (a d : ℕ) :
    pairing (line U i j a) (line U i j (a+d)) =
      pairing (magnetic U i j) (line U i j d) := by
  induction a with
  | zero => rw [zero_add,line_start]
  | succ a ih =>
    rw [show a+1+d = a+d+1 by omega,line_next,line_next,same_step,ih]

theorem diagonal (U : Ω) (i j : Fin 4) (a : ℕ) :
    pairing (line U i j a) (line U i j a) = mass (magnetic U i j) := by
  simpa only [add_zero,line_start,identity] using uncarry U i j a 0

theorem off_diagonal {i j : Fin 4} (h : i ≠ j) (hn : Even (N i))
    {a b : ℕ} (ha : a < b) (hb : b < N i) {t : ℝ} (ht : 0 ≤ t) :
    E t N (fun U ↦ pairing (line U i j a) (line U i j b)) ≤ 0 := by
  let d := b-a
  have he : (fun U : Ω ↦ pairing (line U i j a) (line U i j b)) =
      fun U ↦ ∑ x, NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D.pair i j d x U := by
    funext U
    have hx := uncarry U i j a d
    rw [show a+d = b by unfold d; omega] at hx
    exact hx
  rw [he,Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ
    (NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D.pair i j d)
    (fun x _ ↦ pair_cont i j d x)]
  exact sum_nonpos fun x _ ↦ pair_nonpos h hn (by unfold d; omega) (by unfold d; omega) x ht

theorem off_ne {i j : Fin 4} (h : i ≠ j) (hn : Even (N i))
    {a b : ℕ} (ha : a < N i) (hb : b < N i) (hab : a ≠ b) {t : ℝ} (ht : 0 ≤ t) :
    E t N (fun U ↦ pairing (line U i j a) (line U i j b)) ≤ 0 := by
  rcases lt_or_gt_of_ne hab with hl|hl
  · exact off_diagonal h hn hl hb ht
  simp_rw [pairing_symm (line _ i j a)]
  exact off_diagonal h hn hl ha ht

def weighted (i j : Fin 4) (m : ℕ) (w : ℕ → ℝ) (U : Ω) :=
  ∑ a ∈ range m, w a • line U i j a

def kernelEntry (i j : Fin 4) (w : ℕ → ℝ) (a b : ℕ) (U : Ω) :=
  (w a * w b) * pairing (line U i j a) (line U i j b)

omit [∀ a, NeZero (N a)] in
theorem weighted_cont (i j : Fin 4) (m : ℕ) (w : ℕ → ℝ) (x : Λ) :
    Continuous (fun U : Ω ↦ weighted i j m w U x) := by
  simp only [weighted,Finset.sum_apply,Pi.smul_apply]
  exact continuous_finsetSum _ fun a _ ↦ (line_cont i j a x).const_smul (w a)

theorem entry_cont (i j : Fin 4) (w : ℕ → ℝ) (a b : ℕ) :
    Continuous (kernelEntry (N := N) i j w a b) :=
  continuous_const.mul (pairing_cont (X := fun U ↦ line U i j a)
    (Z := fun U ↦ line U i j b) (line_cont _ _ _) (line_cont _ _ _))

theorem mass_expand (i j : Fin 4) (m : ℕ) (w : ℕ → ℝ) (U : Ω) :
    mass (weighted i j m w U) =
      ∑ a ∈ range m, ∑ b ∈ range m, kernelEntry i j w a b U := by
  rw [← identity,weighted,pairing_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [pairing_symm,pairing_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [pairing_smul,pairing_symm,pairing_smul,pairing_symm,kernelEntry]
  ring

theorem weighted_variance {i j : Fin 4} (h : i ≠ j) (hn : Even (N i))
    {m : ℕ} (hm : m ≤ N i) {w : ℕ → ℝ} (hw : ∀ a < m, 0 ≤ w a)
    {t : ℝ} (ht : 0 ≤ t) :
    E t N (fun U ↦ mass (weighted i j m w U)) ≤
      (∑ a ∈ range m, w a ^ 2) * E t N (fun U ↦ mass (magnetic U i j)) := by
  have hc := continuous_charPlaq G su2FundRep
  let f := kernelEntry (N := N) i j w
  have hf (a b : ℕ) (_ : b ∈ range m) : Continuous (f a b) := entry_cont i j w _ _
  let g (a : ℕ) (U : Ω) := ∑ b ∈ range m, f a b U
  have hg (a : ℕ) (_ : a ∈ range m) : Continuous (g a) := continuous_finsetSum _ (hf a)
  simp_rw [mass_expand]
  change E t N (fun U ↦ ∑ a ∈ range m, g a U) ≤ _
  rw [Peristrophe.ymExpect4D_sum hc t (range m) g hg,sum_mul]
  refine sum_le_sum fun a ha ↦ ?_
  unfold g
  rw [Peristrophe.ymExpect4D_sum hc t (range m) (f a) (hf a),
    ← sum_erase_add _ _ ha]
  have he : E t N (f a a) = w a ^ 2 * E t N (fun U ↦ mass (magnetic U i j)) := by
    unfold f kernelEntry
    simp_rw [diagonal,ymExpect4D_const_mul,sq]
  rw [he]
  apply add_le_of_nonpos_left
  refine sum_nonpos fun b hb ↦ ?_
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  unfold f kernelEntry
  rw [ymExpect4D_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw a ha') (hw b hb'))
    (off_ne h hn (ha'.trans_le hm) (hb'.trans_le hm) hne.symm ht)

theorem field_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t * E t N (fun U ↦ mass (magnetic U i j)) ≤ 3 * V := by
  refine le_trans ?_ (faces_mean he ht i j)
  exact mul_le_mul_of_nonneg_left (ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (mass_cont (X := fun U ↦ magnetic U i j) (magnetic_cont _ _)) (face_mass_cont i j)
    (fun U ↦ sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (magnetic_bound U i j x) 2)) ht.le

def blockSum (i j : Fin 4) (m : ℕ) (U : Ω) := weighted i j m (fun _ ↦ 1) U

def triangle (i j : Fin 4) (m : ℕ) (U : Ω) :=
  weighted i j m (fun a ↦ (m : ℝ) - a - 1) U

omit [∀ a, NeZero (N a)] in
theorem block_val (i j : Fin 4) (m : ℕ) (U : Ω) :
    blockSum i j m U = ∑ a ∈ range m, line U i j a := by
  simp only [blockSum,weighted,one_smul]

omit [∀ a, NeZero (N a)] in
theorem block_next (i j : Fin 4) (m : ℕ) (U : Ω) :
    blockSum i j (m+1) U = blockSum i j m U + line U i j m := by
  rw [block_val,block_val,sum_range_succ]

omit [∀ a, NeZero (N a)] in
theorem triangle_next (i j : Fin 4) (m : ℕ) (U : Ω) :
    triangle i j (m+1) U = triangle i j m U + blockSum i j m U := by
  rw [triangle,triangle,block_val,weighted,weighted,sum_range_succ,Nat.cast_succ]
  rw [show (m : ℝ) + 1 - m - 1 = 0 by ring,zero_smul,add_zero,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [show (m : ℝ) + 1 - a - 1 = ((m : ℝ) - a - 1) + 1 by ring,add_smul,one_smul]

omit [∀ a, NeZero (N a)] in
theorem block_rise (i j : Fin 4) (m : ℕ) (U : Ω) :
    rise U i (blockSum i j m U) = line U i j m - magnetic U i j := by
  induction m with
  | zero => simp [block_val,line_start]
  | succ m ih =>
    rw [block_next,map_add,ih,rise_apply,← line_next]
    abel

omit [∀ a, NeZero (N a)] in
theorem decompose (i j : Fin 4) (m : ℕ) (U : Ω) :
    (m : ℝ) • magnetic U i j = blockSum i j m U - rise U i (triangle i j m U) := by
  induction m with
  | zero => simp [block_val,triangle,weighted]
  | succ m ih =>
    rw [Nat.cast_succ,add_smul,one_smul,ih,block_next,triangle_next,map_add,block_rise]
    abel

theorem weighted_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hm : m ≤ N i)
    {w : ℕ → ℝ} (hw : ∀ a < m, 0 ≤ w a) :
    t * E t N (fun U ↦ mass (weighted i j m w U)) ≤
      (∑ a ∈ range m, w a ^ 2) * (3 * V) := by
  obtain ⟨n,hn,_⟩ := he i
  have hp : Even (N i) := ⟨n,by rw [hn,two_mul]⟩
  refine (mul_le_mul_of_nonneg_left (weighted_variance h hp hm hw ht.le) ht.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (field_mean he ht i j) (by positivity)

theorem block_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hm : m ≤ N i) :
    t * E t N (fun U ↦ mass (blockSum i j m U)) ≤ m * (3 * V) := by
  have hb := weighted_mean he ht h hm (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  simpa only [blockSum,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using hb

theorem triangle_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hm : m ≤ N i) :
    t * E t N (fun U ↦ mass (triangle i j m U)) ≤ (m : ℝ)^3 * (3 * V) := by
  let w (a : ℕ) : ℝ := m - (a : ℝ) - 1
  have hw (a : ℕ) (ha : a < m) : 0 ≤ w a := by
    have he : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
    unfold w
    linarith
  refine (weighted_mean he ht h hm hw).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh (a : ℕ) (ha : a ∈ range m) : w a ^ 2 ≤ (m : ℝ)^2 :=
    pow_le_pow_left₀ (hw a (mem_range.mp ha)) (by unfold w; linarith [Nat.cast_nonneg (α := ℝ) a]) 2
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  ring

theorem decreasing (U : Ω) (X : Y) :
    Antitone fun k ↦ pairing X (evolve U 0 k X) :=
  antitone_nat_of_succ_le (heat_decreases U 0 X)

theorem green_pos (U : Ω) (X : Y) (n : ℕ) :
    0 ≤ pairing X (resolver U n X) := by
  rw [resolver_val,primitive_pair]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ heat_nonneg _ _ _ _)

theorem shift_green (U : Ω) (X : Y) (n k : ℕ) :
    pairing (resolver U n X) (evolve U 0 k X) ≤ pairing X (resolver U n X) := by
  rw [pairing_symm,resolver_val,primitive_pair,primitive_pair]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ?_) (by norm_num)
  rw [← evolve_symm,← evolve_add]
  exact decreasing U X (Nat.le_add_left _ _)

theorem mass_green (U : Ω) (X : Y) (n : ℕ) :
    mass (resolver U n X) ≤ (n / 16 : ℝ) * pairing X (resolver U n X) := by
  rw [← identity]
  conv_lhs =>
    rhs
    rw [resolver_val]
  rw [primitive_pair]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun k (_ : k ∈ range n) ↦ shift_green U X n k) (by norm_num :
      (0 : ℝ) ≤ 1 / 16)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem fall_cost (U : Ω) (i : Fin 4) (X : Y) :
    mass (fall U i X) ≤ energy U 0 X := by
  have he : energy U 0 X = ∑ k, mass (fall U k X) := by
    rw [← lap4_energy,← adjoint_sum,pairing_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pairing_symm,rise_dual,identity]
  rw [he]
  exact single_le_sum (f := fun k ↦ mass (fall U k X)) (fun _ _ ↦ mass_nn _) (mem_univ i)

theorem fall_green (U : Ω) (X : Y) (n : ℕ) (i : Fin 4) :
    mass (fall U i (resolver U n X)) ≤ pairing X (resolver U n X) := by
  rw [resolver_val]
  exact (fall_cost U i _).trans (primitive_energy _ _ _ _)

theorem after_green (U : Ω) (X : Y) {n k : ℕ} (hn : n ≤ k + k) :
    (n / 16 : ℝ) * mass (evolve U 0 k X) ≤ pairing X (resolver U n X) := by
  rw [resolver_val,primitive_pair,← even_overlap]
  have he (a : ℕ) (ha : a ∈ range n) :
      pairing X (evolve U 0 (k+k) X) ≤ pairing X (evolve U 0 a X) :=
    decreasing U X ((mem_range.mp ha).le.trans hn)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (sum_le_sum he) (by norm_num : (0 : ℝ) ≤ 1 / 16))
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

def timeAt (m : ℕ) := 16 * m ^ 2

theorem time_cast (m : ℕ) : (timeAt m / 16 : ℝ) = (m : ℝ)^2 := by
  unfold timeAt
  push_cast
  ring

theorem scalar_bound {m z a b s r : ℝ} (hz : 0 ≤ z) (he : m * z = a - b)
    (ha : a ^ 2 ≤ s * (m ^ 2 * z)) (hb : b ^ 2 ≤ r * z) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    m^2*z ≤ 2*m^2*s + 2*r := by
  rcases hz.eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ hz
  have hw : (m*z)^2 ≤ 2*a^2 + 2*b^2 := by
    rw [he]
    linarith only [sq_nonneg (a+b)]
  linarith only [ha,hb,hw]

def green (i j : Fin 4) (m : ℕ) (U : Ω) :=
  pairing (magnetic U i j) (potential i j (timeAt m) U)

theorem green_bound (i j : Fin 4) (m : ℕ) (U : Ω) :
    (m : ℝ)^2 * green i j m U ≤
      2 * (m : ℝ)^2 * mass (blockSum i j m U) + 2 * mass (triangle i j m U) := by
  let Z := potential i j (timeAt m) U
  have he : (m : ℝ)*green i j m U =
      pairing (blockSum i j m U) Z - pairing (triangle i j m U) (fall U i Z) := by
    rw [green,pairing_symm,← pairing_smul,decompose,pairing_sub_right,
      pairing_symm _ (blockSum _ _ _ _),
      pairing_symm _ (rise _ _ _),rise_dual]
  refine scalar_bound (green_pos _ _ _) he ?_ ?_ (mass_nn _) (mass_nn _)
  · have h := mass_green U (magnetic U i j) (timeAt m)
    rw [time_cast] at h
    exact (cauchy _ _).trans (mul_le_mul_of_nonneg_left h (mass_nn _))
  exact (cauchy _ _).trans (mul_le_mul_of_nonneg_left (fall_green U _ _ _) (mass_nn _))

theorem green_cont (i j : Fin 4) (m : ℕ) :
    Continuous (green (N := N) i j m) :=
  pairing_cont (X := fun U ↦ magnetic U i j) (Z := potential i j (timeAt m))
    (magnetic_cont _ _) (potential_cont _ _ _)

theorem mean_green (i j : Fin 4) (m : ℕ) (t : ℝ) :
    (m : ℝ)^2 * E t N (green i j m) ≤
      2 * (m : ℝ)^2 * E t N (fun U ↦ mass (blockSum i j m U)) +
        2 * E t N (fun U ↦ mass (triangle i j m U)) := by
  have hc := continuous_charPlaq G su2FundRep
  have hs : Continuous (fun U : Ω ↦ 2 * (m : ℝ)^2 * mass (blockSum i j m U)) :=
    continuous_const.mul (mass_cont (X := blockSum i j m) (weighted_cont _ _ _ _))
  have hr : Continuous (fun U : Ω ↦ 2 * mass (triangle i j m U)) :=
    continuous_const.mul (mass_cont (X := triangle i j m) (weighted_cont _ _ _ _))
  have hl : Continuous (fun U : Ω ↦ (m : ℝ)^2 * green i j m U) :=
    continuous_const.mul (green_cont _ _ _)
  have hg : Continuous (fun U : Ω ↦ 2 * (m : ℝ)^2 * mass (blockSum i j m U) +
      2 * mass (triangle i j m U)) := hs.add hr
  have hb := ymExpect4D_mono G hc t N hl hg (green_bound i j m)
  rw [ymExpect4D_add G hc t N hs hr] at hb
  simp only [ymExpect4D_const_mul] at hb
  exact hb

theorem square_root_green (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hp : 0 < m) (hm : m ≤ N i) :
    t * E t N (green i j m) ≤ 12 * m * V := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m : ℝ)^2)
  have hs := mul_le_mul_of_nonneg_left (block_mean he ht h hm) (sq_nonneg (m : ℝ))
  linarith only [mul_le_mul_of_nonneg_left (mean_green (N := N) i j m t) ht.le,
    hs,triangle_mean he ht h hm]

theorem green_mass (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hp : 0 < m) (hm : m ≤ N i) :
    t * E t N (fun U ↦ mass (potential i j (timeAt m) U)) ≤ 12 * (m : ℝ)^3 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have ha := mass_cont (X := potential (N := N) i j (timeAt m)) (potential_cont _ _ _)
  have hg : Continuous (fun U : Ω ↦ (m : ℝ)^2 * green i j m U) :=
    continuous_const.mul (green_cont _ _ _)
  have hh (U : Ω) : mass (potential i j (timeAt m) U) ≤ (m : ℝ)^2 * green i j m U := by
    rw [← time_cast m]
    exact mass_green U _ _
  have hb := ymExpect4D_mono G hc t N ha hg hh
  rw [ymExpect4D_const_mul] at hb
  linarith only [mul_le_mul_of_nonneg_left hb ht.le,
    mul_le_mul_of_nonneg_left (square_root_green he ht h hp hm) (sq_nonneg (m : ℝ))]

theorem terminal_cont (i j : Fin 4) (k : ℕ) :
    Continuous (terminalPart (N := N) i j k) :=
  mass_cont (X := fun U ↦ evolve U 0 k (magnetic U i j))
    (evolve_cont (X := fun U ↦ magnetic U i j) (magnetic_cont i j) 0 k)

theorem terminal_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hp : 0 < m) (hm : m ≤ N i)
    {k : ℕ} (hk : 8 * m ^ 2 ≤ k) :
    m * t * E t N (terminalPart i j k) ≤ 12 * V := by
  have ha : Continuous (fun U : Ω ↦ (m : ℝ)^2 * terminalPart i j k U) :=
    continuous_const.mul (terminal_cont i j k)
  have heq (U : Ω) : (m : ℝ)^2 * terminalPart i j k U ≤ green i j m U := by
    rw [← time_cast m]
    exact after_green _ _ (by unfold timeAt; omega)
  have hb := ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N ha
    (green_cont i j m) heq
  rw [ymExpect4D_const_mul] at hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m : ℝ))
  linarith only [mul_le_mul_of_nonneg_left hb ht.le,square_root_green he ht h hp hm]

/-- The estimate on the terminal term in the exact unnormalized action split. -/
theorem residue_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hp : 0 < m) (hm : ∀ i, m ≤ N i)
    {k : ℕ} (hk : 8 * m ^ 2 ≤ k) :
    m * t * E t N (residue k) ≤ 72 * V := by
  let f (p : Plane) := terminalPart (N := N) p.val.1 p.val.2 k
  have hc (p : Plane) (_ : p ∈ univ) : Continuous (f p) := terminal_cont _ _ _
  unfold residue
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc,mul_sum]
  refine (sum_le_sum (fun p _ ↦ terminal_mean he ht p.property.ne hp (hm _) hk)).trans_eq ?_
  rw [sum_planes]
  ring

end
end Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
