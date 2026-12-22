/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D

/-!
# The interacting magnetic Green pairing through a dyadic hierarchy

A translated reading paired against a test changes by a sum of
single differences on the test. The displacement at a scale is
exactly cancelled by the square root of the area bound at that
scale. Apply this in both axes to the sequence of dyadic squares.

Test against the adjoint potential. Its difference costs the Green
pairing itself. Its mass costs at most the number of heat steps
divided by sixteen times that pairing. At heat times bounded by
sixteen times 4^k the resulting estimate is quadratic in k.
-/

namespace Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D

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

def Smooth (Z : F) := ∀ x, Continuous (fun U ↦ Z U x)

theorem young_pair (X Z : Y) (c : ℝ) :
    2 * c * |pairing X Z| ≤ c^2 * mass X + mass Z := by
  have hn := mass_nn Z
  have hm := mass_nn X
  have he := cauchy X Z
  by_cases hz : mass Z = 0
  · rw [hz,mul_zero] at he
    rw [show pairing X Z = 0 by nlinarith only [he],abs_zero,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (hn.lt_of_ne (Ne.symm hz))
  have hh := sq_nonneg (c * |pairing X Z| - mass Z)
  have hf : (c * |pairing X Z|)^2 ≤ c^2 * (mass X * mass Z) := by
    rw [mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  linarith only [hh,hf]

theorem moment_nn {X : F} (hx : Smooth X) (t : ℝ) : 0 ≤ avgMass t X := by
  have hc := continuous_charPlaq G su2FundRep
  exact (ymExpect4D_const G hc t N 0).symm.le.trans
    (ymExpect4D_mono G hc t N continuous_const (mass_cont hx) (fun _ ↦ mass_nn _))

theorem young {X Z : F} (hx : Smooth X) (hz : Smooth Z) (t : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    2 * c * |bracket t X Z| ≤ c^2 * avgMass t X + avgMass t Z := by
  have ha := continuous_charPlaq G su2FundRep
  have hb : Continuous (fun U ↦ c^2 * mass (X U)) :=
    continuous_const.mul (mass_cont hx)
  have hd : Continuous (fun U ↦ c^2 * mass (X U) + mass (Z U)) :=
    hb.add (mass_cont hz)
  have hf : Continuous (fun U ↦ 2 * c * pairing (X U) (Z U)) :=
    continuous_const.mul (pairing_cont hx hz)
  have hg (U : Ω) : |2 * c * pairing (X U) (Z U)| ≤ c^2 * mass (X U) + mass (Z U) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * c)]
    exact young_pair _ _ _
  have hh := CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D.dominate
    t hf hd hg
  rw [ymExpect4D_const_mul,ymExpect4D_add G ha t N hb (mass_cont hz),ymExpect4D_const_mul,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * c)] at hh
  exact hh

omit [∀ a, NeZero (N a)] in
theorem smooth_fall {Z : F} (hz : Smooth Z) (i : Fin 4) :
    Smooth (fun U ↦ fall U i (Z U)) :=
  fall_cont (X := Z) hz i

theorem move_front {X Z : F} (hx : Regular X) (hz : Smooth Z) (i : Fin 4) (t : ℝ) :
    bracket t (front i X) Z - bracket t X Z = bracket t X (fun U ↦ fall U i (Z U)) := by
  unfold bracket
  rw [← ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N
    (pairing_cont (front_field hx i).cont hz) (pairing_cont hx.cont hz)]
  refine congrArg (E t N) (funext fun U ↦ ?_)
  rw [← rise_dual,rise_apply,pairing_symm (_ - _),pairing_sub_right,
    pairing_symm (Z U),pairing_symm (Z U)]
  rfl

theorem bracket_mid {X Y' Z : F} (hx : Regular X) (hy : Regular Y') (hz : Smooth Z)
    (t : ℝ) :
    bracket t (mid X Y') Z = (1/2 : ℝ) * (bracket t X Z + bracket t Y' Z) := by
  have he (U : Ω) : pairing (mid X Y' U) (Z U) =
      (1/2 : ℝ) * (pairing (X U) (Z U) + pairing (Y' U) (Z U)) := by
    rw [mid,pairing_symm,pairing_smul,pairing_add_right,
      pairing_symm (Z U) (X U),pairing_symm (Z U) (Y' U)]
  unfold bracket
  simp_rw [he]
  rw [ymExpect4D_const_mul,ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N
    (pairing_cont hx.cont hz) (pairing_cont hy.cont hz)]

theorem moment_rear (X : F) (i : Fin 4) (t : ℝ) :
    avgMass t (rear i X) = avgMass t X := by simp only [avgMass,rear_mass]

structure Budget (t : ℝ) (Z : F) (g : ℝ) : Prop where
  cont : Smooth Z
  fall_le : ∀ i, avgMass t (fun U ↦ fall U i (Z U)) ≤ g

theorem front_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * |bracket t (front i X) Z - bracket t X Z| ≤ c^2 * avgMass t X + g := by
  rw [move_front hx hz.cont]
  exact (young hx.cont (smooth_fall hz.cont i) t hc).trans (add_le_add le_rfl (hz.fall_le i))

theorem rear_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * |bracket t (rear i X) Z - bracket t X Z| ≤ c^2 * avgMass t X + g := by
  have h := front_cost (rear_field hx i) hz i hc
  rw [front_rear,moment_rear,abs_sub_comm] at h
  exact h

theorem forward_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * |bracket t (forwardN i r X) Z - bracket t X Z| ≤
      r * (c^2 * avgMass t X + g) := by
  induction r with
  | zero => simp [forwardN]
  | succ r ih =>
    have h := front_cost (forward_field hx i r) hz i hc
    rw [show avgMass t (forwardN i r X) = avgMass t X by simp only [avgMass,forward_mass]] at h
    rw [forwardN,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (c^2 * avgMass t X + g))]
    refine le_trans ?_ (add_le_add h ih)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

theorem backward_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * |bracket t (backwardN i r X) Z - bracket t X Z| ≤
      r * (c^2 * avgMass t X + g) := by
  induction r with
  | zero => simp [backwardN]
  | succ r ih =>
    have h := rear_cost (backward_field hx i r) hz i hc
    rw [show avgMass t (backwardN i r X) = avgMass t X by simp only [avgMass,backward_mass]] at h
    rw [backwardN,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (c^2 * avgMass t X + g))]
    refine le_trans ?_ (add_le_add h ih)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

theorem extension_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * (bracket t X Z - bracket t (extend i r X) Z) ≤
      c^2 * ((r : ℝ)^2 * avgMass t X) + g := by
  have hr' : 0 < (r : ℝ) := by positivity
  have h : 0 ≤ (r : ℝ) * c := by positivity
  have h1 := forward_cost hx hz i r h
  have h2 := backward_cost hx hz i r h
  rw [abs_sub_comm] at h1 h2
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
    0 ≤ 2 * ((r : ℝ) * c))).trans h1
  have hb := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
    0 ≤ 2 * ((r : ℝ) * c))).trans h2
  rw [extend,bracket_mid (forward_field hx _ _) (backward_field hx _ _) hz.cont]
  apply le_of_mul_le_mul_left _ hr'
  linarith only [ha,hb]

theorem centre_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) {c : ℝ} (hc : 0 ≤ c) :
    4 * c * (bracket t X Z - bracket t (centre i X) Z) ≤ c^2 * avgMass t X + g := by
  have h := rear_cost hx hz i hc
  rw [abs_sub_comm] at h
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by positivity : 0 ≤ 2 * c)).trans h
  rw [centre,bracket_mid hx (rear_field hx _) hz.cont]
  linarith only [ha]

theorem one_square {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i j : Fin 4) {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c)
    (hm : avgMass t (extend i r X) ≤ avgMass t X) :
    2 * c * (bracket t X Z - bracket t (extend j r (extend i r X)) Z) ≤
      2 * (c^2 * ((r : ℝ)^2 * avgMass t X) + g) := by
  have h1 := extension_cost hx hz i hr hc
  have h2 := extension_cost (extend_field hx i r) hz j hr hc
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (sq_nonneg (r : ℝ))) (sq_nonneg c)
  linarith only [h1,h2,h3]

theorem dyadic_step {Z : F} {t g : ℝ} (hz : Budget t Z g)
    {i j : Fin 4} (h : i ≠ j) {m n : ℕ} (hi : N i = 2 * m) (hj : N j = 2 * n)
    {k : ℕ} (hl : 2 * 2 ^ k ≤ m) (hr : 2 * 2 ^ k ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * (bracket t (tile i j k) Z - bracket t (tile i j (k+1)) Z) ≤
      2 * (c^2 * avgMass (N := N) t (raw i j) + g) := by
  have hx := tile_field (N := N) i j k
  have he := extend_half hx (tile_odd h k).1 hi hl (tile_first h hi k) t
  have hm : avgMass (N := N) t (extend i (2^k) (tile i j k)) ≤ avgMass (N := N) t (tile i j k) := by
    linarith only [he,moment_nn (extend_field hx i (2^k)).cont t]
  have ha := area h hi hj (k := k) (by omega) (by omega) t
  have hp : ((↑(2^k : ℕ) : ℝ))^2 = 4 ^ k := by
    push_cast
    rw [← pow_mul,mul_comm, pow_mul]
    norm_num
  rw [tile]
  refine (one_square hx hz i j (by positivity : 0 < 2^k) hc hm).trans ?_
  rw [hp]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (sq_nonneg c)) le_rfl) (by norm_num)

theorem compare_tile {Z : F} {t g : ℝ} (hz : Budget t Z g)
    {i j : Fin 4} (h : i ≠ j) {m n : ℕ} (hi : N i = 2 * m) (hj : N j = 2 * n)
    {k : ℕ} (hl : 2 ^ k ≤ m) (hr : 2 ^ k ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * (bracket t (raw i j) Z - bracket t (tile i j k) Z) ≤
      (2*k+1) * (c^2 * avgMass (N := N) t (raw i j) + g) := by
  induction k with
  | zero =>
    have hx := raw_field (N := N) i j
    have h1 := centre_cost hx hz i hc
    have h2 := centre_cost (centre_field hx i) hz j hc
    have h3 := mul_le_mul_of_nonneg_left (centre_le hx i t) (sq_nonneg c)
    rw [tile,seed,Nat.cast_zero]
    linarith only [h1,h2,h3]
  | succ k ih =>
    rw [pow_succ'] at hl hr
    have he := dyadic_step hz h hi hj hl hr hc
    rw [Nat.cast_succ]
    linarith only [he,ih (by omega) (by omega)]

theorem last_tile {Z : F} {t g : ℝ} (hz : Budget t Z g)
    {i j : Fin 4} (h : i ≠ j) {m n : ℕ} (hi : N i = 2 * m) (hj : N j = 2 * n)
    {k : ℕ} (hl : 2 ^ k ≤ m) (hr : 2 ^ k ≤ n)
    (hm : avgMass t Z ≤ 4 ^ k * g) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * bracket t (tile i j k) Z ≤ c^2 * avgMass (N := N) t (raw i j) + g := by
  have hp : 0 < (4 : ℝ)^k := by positivity
  have hx := tile_field (N := N) i j k
  have ha := area h hi hj hl hr t
  have hh := young hx.cont hz.cont t (mul_nonneg hp.le hc)
  have hb := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
    0 ≤ 2 * (4 ^ k * c))).trans hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb,hm,mul_le_mul_of_nonneg_left ha (mul_nonneg hp.le (sq_nonneg c))]

theorem cover_estimate {Z : F} {t g : ℝ} (hz : Budget t Z g)
    {i j : Fin 4} (h : i ≠ j) {m n : ℕ} (hi : N i = 2 * m) (hj : N j = 2 * n)
    {k : ℕ} (hl : 2 ^ k ≤ m) (hr : 2 ^ k ≤ n)
    (hm : avgMass t Z ≤ 4 ^ k * g) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * bracket t (raw i j) Z ≤
      (2*k+2) * (c^2 * avgMass (N := N) t (raw i j) + g) := by
  linarith only [compare_tile hz h hi hj hl hr hc,last_tile hz h hi hj hl hr hm hc]

def responseEnergy (t : ℝ) (i j : Fin 4) (p : ℕ) :=
  bracket (N := N) t (raw i j) (potential i j p)

theorem response_nn (t : ℝ) (i j : Fin 4) (p : ℕ) :
    0 ≤ responseEnergy (N := N) t i j p := by
  have ha := continuous_charPlaq G su2FundRep
  exact (ymExpect4D_const G ha t N 0).symm.le.trans
    (ymExpect4D_mono G ha t N continuous_const
      (pairing_cont (X := raw i j) (Z := potential i j p)
        (raw_field i j).cont (potential_cont i j p))
      (fun U ↦ green_pos U (magnetic U i j) p))

theorem response_budget (t : ℝ) (i j : Fin 4) (p : ℕ) :
    Budget (N := N) t (potential i j p) (responseEnergy (N := N) t i j p) where
  cont := potential_cont _ _ _
  fall_le a := ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (mass_cont (smooth_fall (Z := potential i j p) (potential_cont _ _ _) a))
    (pairing_cont (X := raw i j) (Z := potential i j p)
        (raw_field i j).cont (potential_cont i j p))
    (fun U ↦ fall_green U (magnetic U i j) p a)

theorem response_mass (t : ℝ) (i j : Fin 4) {k p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    avgMass (N := N) t (potential i j p) ≤ 4 ^ k * responseEnergy (N := N) t i j p := by
  have ha : (p / 16 : ℝ) ≤ 4 ^ k := by
    rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hp
  have hb : Continuous (fun U : Ω ↦ 4 ^ k * pairing (raw i j U) (potential i j p U)) :=
    continuous_const.mul (pairing_cont (X := raw i j) (Z := potential i j p)
        (raw_field i j).cont (potential_cont i j p))
  have hh := ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (mass_cont (X := potential i j p) (potential_cont _ _ _)) hb
    (fun U ↦ (mass_green U (magnetic U i j) p).trans
      (mul_le_mul_of_nonneg_right ha (green_pos _ _ _)))
  rw [ymExpect4D_const_mul] at hh
  exact hh

theorem log_square {i j : Fin 4} (h : i ≠ j) {m n : ℕ}
    (hi : N i = 2 * m) (hj : N j = 2 * n) {k : ℕ} (hl : 2 ^ k ≤ m) (hr : 2 ^ k ≤ n)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) (t : ℝ) :
    responseEnergy (N := N) t i j p ≤
      (2*k+2 : ℝ)^2 * avgMass (N := N) t (raw i j) := by
  have hc : 0 < (2*k+2 : ℝ) := by positivity
  have he := cover_estimate (response_budget t i j p) h hi hj hl hr
    (response_mass t i j hp) hc.le
  apply le_of_mul_le_mul_left _ hc
  unfold responseEnergy at he ⊢
  linarith only [he]

theorem log_square_wilson (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    t * responseEnergy (N := N) t i j p ≤ (2*k+2 : ℝ)^2 * (3 * V) := by
  obtain ⟨m,hi,_⟩ := he i
  obtain ⟨n,hj,_⟩ := he j
  have hh := log_square h hi hj (k := k) (by omega) (by omega) hp t
  refine (mul_le_mul_of_nonneg_left hh ht.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (field_mean he ht i j) (sq_nonneg _)

theorem heat_mass (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j)
    {n : ℕ} (hn : 8 * 4 ^ k ≤ n) :
    4 ^ k * t * E t N (terminalPart i j n) ≤ (2*k+2 : ℝ)^2 * (3 * V) := by
  let p := 16 * 4 ^ k
  have hc : Continuous (fun U : Ω ↦ 4 ^ k * terminalPart i j n U) :=
    continuous_const.mul (terminal_cont i j n)
  have hh (U : Ω) : 4 ^ k * terminalPart i j n U ≤ pairing (raw i j U) (potential i j p U) := by
    have hx : (p / 16 : ℝ) = 4 ^ k := by unfold p; push_cast; ring
    rw [← hx]
    exact after_green U (magnetic U i j) (by unfold p; omega)
  have hb := ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N hc
    (pairing_cont (X := raw i j) (Z := potential i j p)
      (raw_field _ _).cont (potential_cont _ _ _)) hh
  rw [ymExpect4D_const_mul] at hb
  rw [mul_comm _ t,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb ht.le).trans
    (log_square_wilson he ht h hl hr (p := p) le_rfl)

theorem six_planes (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hl : ∀ i, 2 * 2 ^ k ≤ N i) {n : ℕ} (hn : 8 * 4 ^ k ≤ n) :
    4 ^ k * t * E t N (residue n) ≤ (2*k+2 : ℝ)^2 * (18 * V) := by
  let f (p : Plane) := terminalPart (N := N) p.val.1 p.val.2 n
  have hc (p : Plane) (_ : p ∈ univ) : Continuous (f p) := terminal_cont _ _ _
  unfold residue
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc,mul_sum]
  refine (sum_le_sum (fun p _ ↦ heat_mass he ht p.property.ne (hl _) (hl _) hn)).trans_eq ?_
  rw [sum_planes]
  ring

end
end Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D
