/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D

/-!
# Nonlinear terms in the interacting magnetic response

The six face costs of an oriented cube and the four costs of
its two commutators have bounded second moments at every site.
The bound is uniform in the periods. Apply the cube estimate
after transferring its difference to the Green potential.
This saves the square root of the heat time at every length
of the Green sum.
-/

namespace Aperanton.SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D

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
  (potential potential_cont directions)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (identity)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.Peristrophe (shiftConfig shiftConfig_apply ymExpect4D_shiftConfig)

open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D renaming moment → avgMass

open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
  (face continuous_face face_fourth fourth)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (fourthPart cubicPart bareHigher mean_split)
open Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D
open Aperanton.Peristrophe (ymExpect4D_sum)
open Aperanton.Klitys (plaqSum)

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

variable [∀ a, NeZero (N a)]

structure Control (t : ℝ) (f : Ω → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  cont : Continuous f
  bound : t^2 * E t N (fun U ↦ f U ^ 2) ≤ a^2

theorem Control.add {t a b : ℝ} {f g : Ω → ℝ} (hf : Control t f a) (hg : Control t g b) :
    Control t (fun U ↦ f U + g U) (a+b) := by
  have ha := hf.pos
  have hb := hg.pos
  have hs := continuous_charPlaq G su2FundRep
  refine ⟨by positivity, hf.cont.add hg.cont, ?_⟩
  have hu (U : Ω) : a*b * (f U + g U)^2 ≤
      (a+b) * (b * f U ^ 2 + a * g U ^ 2) := by
    linarith only [sq_nonneg (b*f U - a*g U)]
  have hc : Continuous (fun U ↦ b * f U ^ 2) := continuous_const.mul (hf.cont.pow 2)
  have hd : Continuous (fun U ↦ a * g U ^ 2) := continuous_const.mul (hg.cont.pow 2)
  have hh := ymExpect4D_mono G hs t N
    (continuous_const.mul ((hf.cont.add hg.cont).pow 2))
    (continuous_const.mul (hc.add hd)) hu
  change E t N (fun U ↦ a*b * (f U + g U)^2) ≤
    E t N (fun U ↦ (a+b) * (b * f U ^ 2 + a * g U ^ 2)) at hh
  rw [ymExpect4D_const_mul,ymExpect4D_const_mul,
    ymExpect4D_add G hs t N hc hd,ymExpect4D_const_mul,ymExpect4D_const_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  have h1 := mul_le_mul_of_nonneg_left hf.bound (show 0 ≤ (a+b)*b by positivity)
  have h2 := mul_le_mul_of_nonneg_left hg.bound (show 0 ≤ (a+b)*a by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t),h1,h2]

theorem Control.dom {t a : ℝ} {f g : Ω → ℝ} (hf : Control t f a) (hc : Continuous g)
    (hn : ∀ U, 0 ≤ g U) (hl : ∀ U, g U ≤ f U) : Control t g a := by
  refine ⟨hf.pos,hc,le_trans ?_ hf.bound⟩
  exact mul_le_mul_of_nonneg_left
    (ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N (hc.pow 2) (hf.cont.pow 2)
      (fun U ↦ pow_le_pow_left₀ (hn U) (hl U) 2)) (sq_nonneg _)

theorem face_control (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) (x : Λ) :
    Control t (fun U ↦ lossAt U i j x) 3 := by
  refine ⟨by norm_num, (continuous_face i j x).norm.pow 2, ?_⟩
  rw [← ymExpect4D_const_mul]
  have hh := face_fourth he ht i j x
  change E t N (fun U ↦ (t * lossAt U i j x)^2) ≤ 9 at hh
  simp only [mul_pow] at hh
  norm_num
  exact hh

theorem cube_control (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (d i j : Fin 4) (x : Λ) :
    Control t (fun U ↦ cubeBudget U d i j x) 18 := by
  have h := face_control he ht
  have hh := (((h d i x).add (h d j (x+unitStep i))).add (h i j x)).add
    (((h i j (x+unitStep d)).add (h d j x)).add (h d i (x+unitStep j)))
  norm_num at hh
  exact hh

omit [∀ a, NeZero (N a)] in
theorem cube_smooth (d i j : Fin 4) : Smooth (N := N) (fun U ↦ cubeTerm U d i j) := by
  intro x
  simp_rw [← cube_identity,Pi.add_apply,Pi.sub_apply]
  exact ((rise_cont (X := fun U ↦ magnetic U i j) (magnetic_cont i j) d x).sub
    (rise_cont (X := fun U ↦ magnetic U d j) (magnetic_cont d j) i x)).add
    (rise_cont (X := fun U ↦ magnetic U d i) (magnetic_cont d i) j x)

def majorant (d i j : Fin 4) (x : Λ) (U : Ω) :=
  (cubeBudget U d i j (x-unitStep d) + cubeBudget U d i j x) +
  (lossAt U i d (x-unitStep d) + lossAt U d j (x-unitStep d+unitStep i)) +
  (lossAt U j d (x-unitStep d) + lossAt U d i (x-unitStep d+unitStep j))

theorem majorant_control (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (d i j : Fin 4) (x : Λ) :
    Control t (majorant d i j x) 48 := by
  have h := face_control he ht
  have g := cube_control he ht d i j
  have hh := (((g (x-unitStep d)).add (g x)).add
    ((h i d (x-unitStep d)).add (h d j (x-unitStep d+unitStep i)))).add
      ((h j d (x-unitStep d)).add (h d i (x-unitStep d+unitStep j)))
  norm_num at hh
  exact hh

theorem source_control (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) (x : Λ) :
    Control t (fun U ↦ ‖quadraticSource U i j x‖) 192 := by
  have h := fun d ↦ majorant_control he ht d i j x
  have hh := (h 0).add ((h 1).add ((h 2).add (h 3)))
  norm_num at hh
  refine hh.dom (quadratic_cont i j x).norm (fun _ ↦ norm_nonneg _) (fun U ↦ ?_)
  rw [quadraticSource,Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum (f := fun d ↦ ‖oneSource U d i j x‖)
    (g := fun d ↦ majorant d i j x U) (fun d _ ↦ source_bound U d i j x)).trans_eq ?_)
  rw [Fin.sum_univ_four]
  ring

theorem control_mass {t a : ℝ} {X : F} (h : ∀ x, Control t (fun U ↦ ‖X U x‖) a) :
    t ^ 2 * avgMass t X ≤ a^2 * V := by
  let f (x : Λ) (U : Ω) := ‖X U x‖ ^ 2
  have hc (x : Λ) (_ : x ∈ univ) : Continuous (f x) := (h x).cont.pow 2
  unfold avgMass mass
  rw [ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc,mul_sum]
  refine (sum_le_sum fun x _ ↦ (h x).bound).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem cube_mass (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (d i j : Fin 4) :
    t ^ 2 * avgMass (N := N) t (fun U ↦ cubeTerm U d i j) ≤ 18^2 * V :=
  control_mass (fun x ↦ (cube_control he ht d i j x).dom
    (cube_smooth d i j x).norm (fun _ ↦ norm_nonneg _) (fun U ↦ cube_cost U d i j x))

theorem quadratic_mass (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t ^ 2 * avgMass (N := N) t (fun U ↦ quadraticSource U i j) ≤ 192^2 * V :=
  control_mass (source_control he ht i j)

theorem fourth_bound (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t ^ 2 * E t N (fourthPart i j) ≤ 9 / 4 * V := by
  let f (x : Λ) (U : Ω) := lossAt U i j x ^ 2 / 4
  have hc (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    ((face_control he ht i j x).cont.pow 2).div_const 4
  have hb (x : Λ) : t^2 * E t N (f x) ≤ 9/4 := by
    have h := (face_control he ht i j x).bound
    unfold f
    simp_rw [div_eq_inv_mul]
    rw [ymExpect4D_const_mul]
    linarith only [h]
  unfold fourthPart
  rw [ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc,mul_sum]
  refine (sum_le_sum fun x _ ↦ hb x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem bracket_square {X Z : F} (hx : Smooth X) (hz : Smooth Z) (t : ℝ) :
    bracket t X Z ^ 2 ≤ avgMass t X * avgMass t Z := by
  have h := moment_nn hx t
  have g := moment_nn hz t
  by_cases ha : avgMass t X = 0
  · by_contra! hf
    rw [ha,zero_mul] at hf
    have he : 0 < |bracket t X Z| := abs_pos.mpr (by
      intro hb
      rw [hb] at hf
      norm_num at hf)
    have hh := young hx hz t (c := (avgMass t Z + 1) / |bracket t X Z|) (by positivity)
    rw [ha,mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ he.ne'] at hh
    linarith only [hh,g]
  have hp := h.lt_of_ne (Ne.symm ha)
  have hh := young hx hz t (c := |bracket t X Z| / avgMass t X) (by positivity)
  field_simp at hh
  nlinarith only [hh,sq_abs (bracket t X Z)]

theorem bracket_scale {X Z : F} (hx : Smooth X) (hz : Smooth Z)
    {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : t ^ 2 * avgMass t X ≤ a ^ 2 * V) (hr : t * avgMass t Z ≤ b ^ 2 * (3 * V)) :
    t * Real.sqrt t * |bracket t X Z| ≤ a * b * Real.sqrt 3 * V := by
  have hh := bracket_square hx hz t
  have hk := mul_le_mul hl hr (mul_nonneg ht.le (moment_nn hz t)) (by positivity)
  have hf : (t * Real.sqrt t * |bracket t X Z|)^2 ≤ (a * b * Real.sqrt 3 * V)^2 := by
    simp only [mul_pow,sq_abs,Real.sq_sqrt ht.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by
      convert hk using 1 <;> ring)
  exact le_of_sq_le_sq hf (by positivity)

theorem rise_mass (U : Ω) (d : Fin 4) (Z : Y) :
    mass (rise U d Z) = mass (fall U d Z) := by
  have he := same_step U d (fall U d Z) (fall U d Z)
  rw [identity,identity,fall_apply,map_sub,advance_retreat] at he
  rw [fall_apply,← he,rise_apply]
  unfold mass
  exact sum_congr rfl fun x _ ↦ by
    simp only [Pi.sub_apply,norm_sub_rev (Z x)]

theorem response_rise (t : ℝ) (d i j : Fin 4) (p : ℕ) :
    avgMass (N := N) t (fun U ↦ rise U d (potential i j p U)) ≤
      responseEnergy (N := N) t i j p := by
  unfold avgMass
  simp_rw [rise_mass]
  exact (response_budget (N := N) t i j p).fall_le d

def cubePair (d i j : Fin 4) (p : ℕ) (U : Ω) :=
  pairing (fall U d (cubeTerm U d i j)) (potential i j p U)

theorem transfer (t : ℝ) (d i j : Fin 4) (p : ℕ) :
    E t N (cubePair d i j p) = bracket (N := N) t (fun U ↦ cubeTerm U d i j)
      (fun U ↦ rise U d (potential i j p U)) := by
  refine congrArg (E t N) (funext fun U ↦ ?_)
  rw [cubePair,pairing_symm,← rise_dual,pairing_symm]

theorem cube_pair_bound (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (d : Fin 4) {i j : Fin 4} (h : i ≠ j)
    {k : ℕ} (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    t * Real.sqrt t * |E t N (cubePair d i j p)| ≤
      18 * (2*k+2) * Real.sqrt 3 * V := by
  rw [transfer]
  exact bracket_scale (cube_smooth d i j)
    (rise_cont (X := potential i j p) (potential_cont i j p) d) ht
    (by norm_num) (by positivity) (cube_mass he ht d i j)
      ((mul_le_mul_of_nonneg_left (response_rise t d i j p) ht.le).trans
        (log_square_wilson he ht h hl hr hp))

theorem cubic_bound (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j)
    {k : ℕ} (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    t * Real.sqrt t * |E t N (cubicPart i j p)| ≤
      192 * (2^k * (2*k+2)) * Real.sqrt 3 * V := by
  apply bracket_scale (X := fun U ↦ quadraticSource U i j) (Z := potential i j p)
    (quadratic_cont _ _) (potential_cont _ _ _) ht (by norm_num) (by positivity)
    (quadratic_mass he ht i j)
  refine (mul_le_mul_of_nonneg_left (response_mass t i j hp) ht.le).trans ?_
  have hd : ((2:ℝ)^k)^2 = 4^k := by
    rw [← pow_mul,mul_comm k,pow_mul (2:ℝ) 2 k]
    norm_num
  rw [mul_left_comm,mul_pow,hd,mul_assoc (4^k)]
  exact mul_le_mul_of_nonneg_left (log_square_wilson he ht h hl hr hp) (by positivity)

theorem fourth_cont (i j : Fin 4) : Continuous (fourthPart (N := N) i j) :=
  continuous_finsetSum _ fun x _ ↦
    ((((continuous_face _ _ x).norm.pow 2).pow 2).div_const 4)

theorem cubic_cont (i j : Fin 4) (p : ℕ) :
    Continuous (cubicPart (N := N) i j p) :=
  pairing_cont (X := fun U ↦ quadraticSource U i j) (Z := potential i j p)
    (quadratic_cont i j) (potential_cont i j p)

theorem fourth_pos (i j : Fin 4) (t : ℝ) : 0 ≤ E t N (fourthPart i j) := by
  have hc := continuous_charPlaq G su2FundRep
  exact (ymExpect4D_const G hc t N 0).symm.le.trans
    (ymExpect4D_mono G hc t N continuous_const (fourth_cont i j)
      (fun U ↦ sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by norm_num)))

theorem powers {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t) :
    4 ^ k ≤ t ∧ 4 ^ k * 2 ^ k ≤ Real.sqrt t := by
  have ht := lt_of_lt_of_le (by positivity) hk
  constructor
  · exact (pow_le_pow_left₀ (by norm_num) (by norm_num) k).trans hk
  rw [← mul_pow,Real.le_sqrt (by positivity) ht.le,← pow_mul,mul_comm k,pow_mul]
  norm_num
  exact hk

theorem plane_budget (he : EvenPeriods N) {t : ℝ} {k : ℕ} (hk : 64 ^ k ≤ t)
    {i j : Fin 4} (h : i ≠ j)
    (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    4^k * t * |E t N (fun U ↦ fourthPart i j U + cubicPart i j p U)| ≤
      340 * (2*k+2) * V := by
  have ht := lt_of_lt_of_le (by positivity) hk
  obtain ⟨ha,hb⟩ := powers hk
  have h1 : 4^k * t * |E t N (fourthPart i j)| ≤ 9/4 * V := by
    rw [abs_of_nonneg (fourth_pos i j t)]
    refine le_trans ?_ (fourth_bound he ht i j)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha ht.le)
      (fourth_pos _ _ _)
  have h2 : 4^k * t * |E t N (cubicPart i j p)| ≤ 336 * (2*k+2) * V := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt t by positivity)
    have hs : Real.sqrt 3 ≤ 7/4 := by rw [Real.sqrt_le_iff]; norm_num
    calc
      _ = 4^k * (t * Real.sqrt t * |E t N (cubicPart i j p)|) := by ring
      _ ≤ 4^k * (192 * (2^k * (2*k+2)) * (7/4) * V) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (cubic_bound he ht h hl hr hp).trans (by gcongr)
      _ = 4^k * 2^k * (336 * (2*k+2) * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  rw [ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N (fourth_cont _ _)
    (cubic_cont _ _ _)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add h1 h2).trans ?_
  have hv : 0 ≤ V := by positivity
  have hv' : 0 ≤ (k:ℝ)*V := by positivity
  linarith only [hv,hv']

theorem six_nonlinear (he : EvenPeriods N) {t : ℝ} {k : ℕ} (hk : 64 ^ k ≤ t)
    (hl : ∀ i, 2 * 2 ^ k ≤ N i) {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    4^k * t * |E t N (bareHigher p)| ≤ 2040 * (2*k+2) * V := by
  let f (s : Plane) (U : Ω) :=
    fourthPart s.val.1 s.val.2 U + cubicPart s.val.1 s.val.2 p U
  have hc (s : Plane) (_ : s ∈ univ) : Continuous (f s) :=
    (fourth_cont _ _).add (cubic_cont _ _ _)
  have ht := lt_of_lt_of_le (by positivity) hk
  have hh (s : Plane) : 4^k * t * |E t N (f s)| ≤ 340 * (2*k+2) * V :=
    plane_budget he hk s.property.ne (hl _) (hl _) hp
  unfold bareHigher
  rw [ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun s _ ↦ hh s).trans_eq ?_
  rw [sum_planes]
  ring

theorem residue_pos (t : ℝ) (n : ℕ) : 0 ≤ E t N (residue n) := by
  have hc := continuous_charPlaq G su2FundRep
  exact (ymExpect4D_const G hc t N 0).symm.le.trans
    (ymExpect4D_mono G hc t N continuous_const
      (TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D.residue_cont _)
      (fun U ↦ sum_nonneg fun _ _ ↦ mass_nn _))

/-- The mean action on the original torus at the crossover of the two errors. -/
theorem action_estimate (he : EvenPeriods N) {t : ℝ} {k : ℕ} (hk : 64 ^ k ≤ t)
    (hl : ∀ i, 2 * 2 ^ k ≤ N i) :
    4^k * t * |12 * V - E t N (plaqSum χ) - E t N (directions (16 * 4 ^ k))| ≤
      (2040 * (2*k+2) + 18 * (2*k+2)^2) * V := by
  have ht := lt_of_lt_of_le (by positivity) hk
  have h := mean_split (N := N) (8*4^k) t
  rw [show 8*4^k + 8*4^k = 16*4^k by omega] at h
  rw [h,add_assoc,add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,abs_of_nonneg (residue_pos t _)]
  refine (add_le_add (six_nonlinear he hk hl le_rfl) (six_planes he ht hl le_rfl)).trans_eq ?_
  ring

end
end Aperanton.SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D
