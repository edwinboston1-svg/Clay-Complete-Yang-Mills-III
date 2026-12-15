/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonInduction

/-!
# A mesh that gives a prescribed accuracy, and a test of coldness at one mesh

Namespace `Aperanton.WilsonStepControl`.

## What it proves
With `ceilingCost d a β N = 2 |a| d #links + 2 |β| d #plaquettes`, `explicitCost` built from
it as `cost` is built from `radius`, and `mesh C δ = ⌈√(C / (2 δ))⌉ + 1`:
* `radius_ceiling`: `radius … ≤ ceilingCost d (aSeq r) βc (scaleBox4D r N)`.
* `explicit_error`: `signed_error` of the module `WilsonInduction` with `explicitCost` in the
  place of `cost`.
* `mesh_le`: `C / (2 (mesh C δ)²) ≤ δ` for `δ > 0`.
* `prescribed_accuracy`: at the mesh `k = mesh (explicitCost …) δ`,
  `|D βf (2^(r+1) L) - D βc (2^r L) - signedSum … r βf βc k| ≤ δ`.
* `cold_of_finite_test`: if `D βc L + signedSum … 0 βf βc k + δ ≤ 1/80` at that mesh, then
  `D βf (2 L) ≤ 1/80`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Choose interpolation accuracy without knowing the extremal value of the effective
interaction. This a priori bound depends on volume and does not control the sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.Measure
namespace Aperanton.WilsonStepControl
noncomputable section

open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (R : ContUnitaryRep G d) (aSeq : ℕ → ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (r : ℕ)

def ceilingCost (d : ℕ) (a β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :=
  (Fintype.card (Link4D N) : ℝ) * (2 * (|a| * d)) +
    2 * (|β| * ((Fintype.card (Plaquette4D N) : ℝ) * d))

theorem radius_ceiling (βf βc : ℝ) :
    radius R aSeq βf βc N r ≤ ceilingCost d (aSeq r) βc (scaleBox4D r N) := by
  let s := charPlaq G R
  let X := Link4D (scaleBox4D r N) → G
  let W := topRungWeight s aSeq βf N r
  let B : ℝ := Fintype.card (Link4D (scaleBox4D r N)) * (2 * (|aSeq r| * d))
  let C := |βc| * ((Fintype.card (Plaquette4D (scaleBox4D r N)) : ℝ) * d)
  have hs := continuous_charPlaq G R
  have hl (U V : X) : Real.log (W U) - Real.log (W V) ≤ B := by
    have hW : 0 < W U := topRungWeight_pos hs aSeq βf N r U
    have h : Real.exp (-B) * W U ≤ W V := by
      unfold B
      rw [← mul_neg, Real.exp_nat_mul]
      exact stepStapledWeight_ge_exp_mul G hs (abs_charPlaq_le_dim G R) (aSeq r)
        (continuous_wilsonBoltzmann4D G (N := scaleBox4D (r+1) N) hs βf)
        (fun _ ↦ Real.exp_pos _) V U
    have hb := Real.log_le_log (mul_pos (Real.exp_pos _) hW) h
    rw [Real.log_mul (Real.exp_pos _).ne' hW.ne', Real.log_exp] at hb
    linarith
  have ha (U : X) : |wilsonAction4D s βc U| ≤ C := by
    unfold wilsonAction4D
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun p _ ↦
      abs_charPlaq_le_dim G R (plaquetteHolonomy4D U p))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hb
  let V := (peak_exists R aSeq βf βc N r).choose
  have hh : |Real.log (W V) - Real.log (W 1)| ≤ B :=
    abs_le.mpr ⟨by linarith [hl 1 V], hl V 1⟩
  have hd : |wilsonAction4D s βc V - wilsonAction4D s βc (1 : X)| ≤ 2*C :=
    (abs_sub _ _).trans ((add_le_add (ha V) (ha 1)).trans (le_of_eq (two_mul C).symm))
  change |(Real.log (W V) - Real.log (Real.exp (wilsonAction4D s βc V))) -
    (Real.log (W 1) - Real.log (Real.exp (wilsonAction4D s βc (1 : X))))| ≤ B + 2*C
  rw [Real.log_exp, Real.log_exp, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hh hd)

variable (L : ℕ) [NeZero L]

def explicitCost (d : ℕ) (aSeq : ℕ → ℝ) (L : ℕ) [NeZero L] (r : ℕ) (βc : ℝ) :=
  2 * (ceilingCost d (aSeq r) (max βc 0) (scaleBox4D r (boxHalf4D L)))^3 +
      (ceilingCost d (aSeq r) (max βc 0) (scaleBox4D r (boxFull4D L)))^3

theorem explicit_error (βf βc : ℝ) (k : ℕ) (hk : 0 < k) :
    let D := swapDefect4D G (charPlaq G R)
    |D βf (2^(r+1)*L) - D βc (2^r*L) - signedSum R aSeq L r βf βc k| ≤
      explicitCost d aSeq L r βc / (2*(k:ℝ)^2) := by
  refine (signed_error R aSeq L r βf βc k hk).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cost explicitCost
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (radius_ceiling R aSeq (boxHalf4D L) r _ _) 3) (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) (radius_ceiling R aSeq (boxFull4D L) r _ _) 3)

def mesh (C δ : ℝ) : ℕ := ⌈Real.sqrt (C / (2*δ))⌉₊ + 1

theorem mesh_le (C δ : ℝ) (hd : 0 < δ) : C / (2*(mesh C δ : ℝ)^2) ≤ δ := by
  have hk : 0 < mesh C δ := Nat.succ_pos _
  have hb : Real.sqrt (C / (2*δ)) ≤ (mesh C δ : ℝ) :=
    (Nat.le_ceil _).trans (by unfold mesh; push_cast; linarith)
  have he := (Real.sqrt_le_iff.mp hb).2
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*δ)] at he
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(mesh C δ : ℝ)^2)]
  exact he.trans (le_of_eq (by ring))

/-- The mesh only depends on the representation dimension, the stiffness, the box,
the incoming coarse coupling and the desired tolerance. -/
theorem prescribed_accuracy (βf βc δ : ℝ) (hd : 0 < δ) :
    let D := swapDefect4D G (charPlaq G R)
    let k := mesh (explicitCost d aSeq L r βc) δ
    |D βf (2^(r+1)*L) - D βc (2^r*L) - signedSum R aSeq L r βf βc k| ≤ δ :=
  (explicit_error R aSeq r L βf βc (mesh (explicitCost d aSeq L r βc) δ) (Nat.succ_pos _)).trans (mesh_le _ δ hd)

/-- A single finite test suffices when the signed sum leaves room for its error. -/
theorem cold_of_finite_test (βf βc δ : ℝ) (hd : 0 < δ)
    (ht : swapDefect4D G (charPlaq G R) βc L +
      signedSum R aSeq L 0 βf βc (mesh (explicitCost d aSeq L 0 βc) δ) + δ ≤ 1/80) :
    swapDefect4D G (charPlaq G R) βf (2*L) ≤ 1/80 := by
  have h := prescribed_accuracy R aSeq 0 L βf βc δ hd
  simp only [Nat.zero_add, pow_one, pow_zero, one_mul] at h
  linarith [(abs_le.mp h).2]

end
end Aperanton.WilsonStepControl
