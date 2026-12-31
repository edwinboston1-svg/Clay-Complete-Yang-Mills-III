/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TiltingTheTemporalWeightsOfBothShortWilsonContactRows4D

/-!
# The cross term in the aggregate centered Wilson column

Keep the common mean and its signed cross term through the entire physical
kernel sum. Positivity is only invoked on the reconstructed kernel. Both
copies of the density remain in the Haar square. The same argument works
for a different finite set of neighbours in each row, in either order.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.Rooted
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.ThreeSheets (energy weighted spatial_square)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn charge_mono charge_nonneg)
open private den_ct from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open private energy_ct from
  Aperanton.BothOrdersOfTheWilsonSpinTailFromTheIntegratedDensitySquare4D
open private cInt cont_pair_on density_nn physical_ct fluctuation_cost
  physical_col projected_source_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

private def spread (m : Pattern) (X Y : Ω) :=
  physicalBlock m X X + physicalBlock m Y Y - 2 * physicalBlock m X Y

private lemma spread_ct (m : Pattern) (X : Ω) : Continuous (spread m X) := by
  have h : Continuous (fun Y ↦ physicalBlock m Y Y) :=
    cont_pair_on (physicalBlock m) (physical_ct m)
      (fun Y : Ω ↦ Y) (fun Y ↦ Y) continuous_id continuous_id
  exact (continuous_const.add h).sub (continuous_const.mul (physical_col m X))

private lemma replica (m : Pattern) (X Y : Ω) :
    (∫ Z, (physicalBlock m Z X - physicalBlock m Z Y)^2 ∂μ₃) = spread m X Y := by
  have ct (U : Ω) : Continuous (fun Z ↦ physicalBlock m Z U) :=
    cont_pair_on (physicalBlock m) (physical_ct m)
      (fun Z : Ω ↦ Z) (fun _ ↦ U) continuous_id continuous_const
  have h (Z : Ω) : (physicalBlock m Z X - physicalBlock m Z Y)^2 =
      physicalBlock m Z X * physicalBlock m Z X + physicalBlock m Z Y * physicalBlock m Z Y -
        2 * (physicalBlock m Z X * physicalBlock m Z Y) := by ring
  simp_rw [h]
  have hi (U V : Ω) : Integrable (fun Z ↦ physicalBlock m Z U * physicalBlock m Z V) μ₃ :=
    cInt μ₃ ((ct U).mul (ct V))
  rw [integral_sub
    (show Integrable (fun Z ↦ physicalBlock m Z X * physicalBlock m Z X +
      physicalBlock m Z Y * physicalBlock m Z Y) μ₃ from (hi X X).add (hi Y Y))
    ((hi X Y).const_mul _),
    integral_add (hi X X) (hi Y Y),integral_const_mul,physical_reproduces,
    physical_reproduces,physical_reproduces]
  rfl

private lemma centered {f : Ω → ℝ} (hf : Continuous f) (X : Ω) :
    source f X ^ 2 ≤ density X ^ 2 * ∫ Y, density Y * (f X - f Y)^2 ∂μ₃ := by
  have h : 0 ≤ sliceVariance f := by
    rw [← fluctuation_cost hf]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  have id (Y : Ω) : density Y * (f X - f Y)^2 =
      (f X)^2 * density Y + density Y * (f Y)^2 - (2 * f X) * (density Y * f Y) := by ring
  have hi := (cInt μ₃ den_ct).const_mul (f X ^ 2)
  have hj : Integrable (fun Y ↦ density Y * (f Y)^2) μ₃ := cInt μ₃ (den_ct.mul (hf.pow 2))
  have hk : Integrable (fun Y ↦ (2 * f X) * (density Y * f Y)) μ₃ :=
    (cInt μ₃ (den_ct.mul hf)).const_mul (2 * f X)
  simp_rw [id]
  rw [integral_sub (show Integrable (fun Y ↦ (f X)^2 * density Y +
      density Y * (f Y)^2) μ₃ from hi.add hj) hk,integral_add hi hj,
    integral_const_mul,integral_const_mul,
    common_probability.2,source,mul_pow]
  unfold sliceVariance at h
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
-- Both occurrences of the column use the same Haar feature, also on repeated labels.
private lemma source_bound (m : Pattern) (X : Ω) :
    energy m X ≤ density X ^ 2 * ∫ Y, density Y * spread m X Y ∂μ₃ := by
  have hc : Continuous (fun Z ↦ source (physicalBlock m Z) X) :=
    cont_pair_on (fun Z Y ↦ source (physicalBlock m Z) Y) (projected_source_ct m)
      (fun Z : Ω ↦ Z) (fun _ ↦ X) continuous_id continuous_const
  let g := fun Z Y ↦ density Y * (physicalBlock m Z X - physicalBlock m Z Y)^2
  have hg : Continuous (Function.uncurry g) :=
    (den_ct.comp continuous_snd).mul (((cont_pair_on (physicalBlock m) (physical_ct m)
      (fun p : Ω × Ω ↦ p.1) (fun _ ↦ X) continuous_fst continuous_const).sub
      (physical_ct m)).pow 2)
  have ht : Continuous (fun Z ↦ ∫ Y, g Z Y ∂μ₃) :=
    continuous_integral_compact μ₃ g hg
  refine le_trans (b := ∫ Z, density X ^ 2 * (∫ Y, g Z Y ∂μ₃) ∂μ₃)
    (integral_mono (cInt μ₃ (hc.pow 2)) ((cInt μ₃ ht).const_mul _)
       fun Z ↦ centered (physical_col m Z) X) ?_
  rw [integral_const_mul,integral_integral_swap (f := g) (cInt ((μ₃).prod μ₃) hg)]
  simp_rw [g,integral_const_mul,replica]
  exact le_rfl

/-- We only use nonnegativity for the sum over all projections. This keeps
the coefficient of the diagonal at two, with no absolute-value bound on a
higher character or on a centered mixed term. -/
theorem centered_total {w : Pattern → ℝ} {d : ℝ} (hw : ∀ m, 0 ≤ w m)
    (hp : ∀ X Y, 0 ≤ series w X Y) (hd : ∀ X, series w X X ≤ d) (X : Ω) :
    ∑ m, w m * energy m X ≤ density X ^ 2 * (2 * d) := by
  have hi (m : Pattern) :
      Integrable (fun Y ↦ w m * (density Y * spread m X Y)) μ₃ :=
    (cInt μ₃ (den_ct.mul (spread_ct m X))).const_mul _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ ↦
    (mul_le_mul_of_nonneg_left (source_bound m X) (hw m)).trans_eq
      (mul_left_comm (w m) (density X ^ 2) _))).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun m _ ↦ hi m)]
  refine le_trans (b := ∫ Y, density Y * (2 * d) ∂μ₃) ?_
    (le_of_eq (by rw [integral_mul_const,common_probability.2,one_mul]))
  refine integral_mono (integrable_finsetSum _ (fun m _ ↦ hi m))
    ((cInt μ₃ den_ct).mul_const _) fun Y ↦ ?_
  change ∑ m, w m * (density Y * spread m X Y) ≤ _
  simp_rw [show ∀ m : Pattern, w m * (density Y * spread m X Y) =
    density Y * (w m * spread m X Y) from fun m ↦ mul_left_comm _ _ _,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (density_nn _)
  simp only [spread,mul_sub,mul_add,show ∀ m : Pattern, w m * (2 * physicalBlock m X Y) =
    2 * (w m * physicalBlock m X Y) from fun m ↦ mul_left_comm _ _ _,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  change series w X X + series w Y Y - 2 * series w X Y ≤ _
  linarith only [hp X Y,hd X,hd Y]

def spatialCost : ℝ := (2.66/1.365)^6 * (1.365^192/1.124^192)^2

open scoped Classical in
private def rowSet (S : Finset (Pattern × Pattern)) (m : Pattern) :=
  Finset.univ.filter fun n ↦ (m, n) ∈ S

private lemma rows (S : Finset (Pattern × Pattern)) :
    chargeOn S = ∑ m, ∑ n ∈ rowSet S m, actualCell m n := by
  classical
  have h : S = ((Finset.univ : Finset Pattern) ×ˢ Finset.univ).filter
      (fun p ↦ p ∈ S) := by ext; simp
  unfold chargeOn
  conv_lhs => rw [h]
  simp_rw [rowSet,Finset.sum_filter]
  rw [Finset.sum_product]

set_option maxHeartbeats 2400000 in
-- The cutoff may depend on the first assignment. No global independence under the tilt.
theorem varying_rows (S : Finset (Pattern × Pattern))
    {w : Pattern → ℝ} {d r : ℝ} (hw : ∀ m, 0 ≤ w m)
    (hp : ∀ X Y, 0 ≤ series w X Y) (hd : ∀ X, series w X X ≤ d)
    (hd₀ : 0 ≤ d) (hr : 0 ≤ r) (a : Pattern → ℝ) (ha : ∀ m, 0 ≤ a m)
    (hc : ∀ m, a m * assignmentWeight m ≤ r * w m)
    (hs : ∀ m n, (m, n) ∈ S → assignmentWeight n ≤ a m) :
    chargeOn S ≤ r * (spatialCost * (2 * d)) := by
  classical
  have hi (m : Pattern) := cInt μ₃ (energy_ct m)
  have he (m : Pattern) :
      ∑ n ∈ rowSet S m, actualCell m n ≤
        r * ∫ X, w m * energy m X ∂μ₃ := by
    refine (weighted m (rowSet S m) (ha m) ?_).trans ?_
    · intro n hn
      unfold rowSet at hn
      exact hs m n (Finset.mem_filter.mp hn).2
    rw [integral_const_mul,integral_const_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc m)
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  rw [rows]
  refine (Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ he m).trans ?_
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun m _ ↦ (hi m).const_mul (w m))]
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine (integral_mono (integrable_finsetSum _ (fun m _ ↦ (hi m).const_mul (w m)))
    ((cInt μ₃ (den_ct.pow 2)).mul_const (2*d)) (centered_total hw hp hd)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right spatial_square (by positivity)

end
end Aperanton.WilsonHaarContraction4D.Rooted
