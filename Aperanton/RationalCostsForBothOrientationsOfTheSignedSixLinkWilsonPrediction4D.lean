/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheThreeLinkPredictionFromTheConditionalSpinTwoMomentOfTheFourExteriorLinks4D

/-!
# Outward rounding after the mixed term

The index of a strip is held fixed before minimizing over the two face
orders. The integer unit is one hundred-millionth of the covariance
square, before multiplication by the common degree-twelve weight.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.HingeTariff
open Aperanton.LatticeGaugeModel4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.TwoReturns (Pack observable)
open Aperanton.WilsonHaarContraction4D.HingePrediction (Protected bill)
open Aperanton.WilsonHaarContraction4D.OuterThree
open private sixAt six_valid from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "J" => descChoice 11
local notation "R" => ((0.23527:ℝ)^12 / 100000000)

def two : Bool → ℕ → ℕ → ℕ
  | false, 1, 1 => 5930804
  | false, 1, 2 => 5114739
  | false, 1, 3 => 4749434
  | false, 2, 1 => 2113375
  | false, 2, 2 => 1638400
  | false, 2, 3 => 1434583
  | false, 3, 1 => 978160
  | false, 3, 2 => 664672
  | false, 3, 3 => 537311
  | true, 1, 1 => 7599688
  | true, 1, 2 => 5907433
  | true, 1, 3 => 5180483
  | true, 2, 1 => 3151243
  | true, 2, 2 => 2099433
  | true, 2, 3 => 1675700
  | true, 3, 1 => 1717276
  | true, 3, 2 => 968682
  | true, 3, 3 => 688507
  | _, _, _ => 1600000000

def planar : ℕ → ℕ
  | 1 => 2467062
  | 2 => 681532
  | 3 => 223508
  | _ => 1600000000

private lemma scaled_root {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ c - a - 0.04 * b) (hu : 0.16 * a * b ≤ (c - a - 0.04 * b) ^ 2) :
    (Real.sqrt a + 0.2 * Real.sqrt b)^2 ≤ c := by
  have h : 0.4 * Real.sqrt a * Real.sqrt b ≤ c - a - 0.04 * b := by
    apply le_of_sq_le_sq _ hd
    rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
    linarith only [hu]
  linarith only [h,Real.sq_sqrt ha,Real.sq_sqrt hb]

set_option maxHeartbeats 3000000 in
-- Check the two square roots for all free-link counts and both hinge cases.
theorem two_upper (hit : Bool) (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3)
    (hj : 1 ≤ j) (hj' : j ≤ 3) :
    cost i j hit ^ 2 ≤ (two hit i j : ℝ) / 100000000 := by
  unfold cost
  cases hit <;> interval_cases i <;> interval_cases j <;>
    apply scaled_root <;> norm_num [two,faceCap,cap,HingeEnergy.cap]

theorem planar_upper (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
    Real.sqrt (cap i * 0.02433) ^ 2 ≤ (planar i : ℝ) / 100000000 := by
  rw [Real.sq_sqrt]
  · interval_cases i <;> norm_num [planar,cap,HingeEnergy.cap]
  · interval_cases i <;> norm_num [cap,HingeEnergy.cap]

def Costs (d : Desc) (a : Pack) (u : ℕ) : Prop :=
  actualCell (J d) (TwoReturns.index a) ≤ R * (u:ℝ)

theorem two_cost {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hd : d ∈ sixAt 3) (hc : Choice d a hit A B) :
    Costs d a (two hit A.card B.card) := by
  have h := two_upper hit _ _ hc.first.lo hc.first.hi hc.second.lo hc.second.hi
  exact (either_direction hd hc).1.trans
    ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 0.23527^12)).trans_eq (by ring))

theorem planar_cost {d : Desc} {a : Pack} {A : Finset E}
    (hd : d ∈ sixAt 3) (hc : Protected d a A) :
    Costs d a (planar A.card) := by
  have h := planar_upper _ hc.first.lo hc.first.hi
  exact (bill hd (full_price (six_valid 3 d hd).1 hc)).1.trans
    ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 0.23527^12)).trans_eq (by ring))

theorem cheaper {d : Desc} {a b : Pack} {u v : ℕ}
    (he : TwoReturns.index b = TwoReturns.index a)
    (hu : Costs d a u) (hv : Costs d b v) : Costs d a (min u v) := by
  unfold Costs at *
  rw [he] at hv
  rcases le_total u v with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem same {d : Desc} {a : Pack} {u v : ℕ}
    (hu : Costs d a u) (hv : Costs d a v) : Costs d a (min u v) :=
  cheaper rfl hu hv

theorem strict_threshold :
    R * (186317928960:ℝ) < 0.000053586240 ∧
    0.77745 * (R * 186317928960) + 0.00027833356 ≤ 0.00031999419 := by
  constructor <;> norm_num

end
end Aperanton.WilsonHaarContraction4D.HingeTariff
