/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

/-!
# Local exponential control from the cell comparison

The coarse plaquette reads one fine cell and four wire mismatches. A common upper bound on
their exponentials gives a common upper bound on the deficits by taking its logarithm.
With coefficients 64 and 24 the cost in sharpness is exactly 352.
-/
namespace Aperanton.AFreeExponentialBudgetForEveryWilsonCellAndItsFourLinks4D

open MeasureTheory
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]
  {d : ℕ} {Nf Nc : Fin 4 → ℕ}

def faceCharge (F : FaithfulGaugeCarrier G d) (β : ℝ) (p : Plaquette4D Nf)
    (U : Link4D Nf → G) :=
  Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))

variable [∀ μ, NeZero (Nc μ)]

def cellCharge (F : FaithfulGaugeCarrier G d) (β : ℝ) (y : Site4D Nc) (U : Link4D Nf → G) :=
  1 + ∑ p ∈ cellPlaqFinset (Nf := Nf) y, faceCharge F β p U

def wireCharge (F : FaithfulGaugeCarrier G d) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (V : Link4D Nc → G) :=
  Real.exp (a / 4 * pairDeficit F.rep (longTwoStep U (dblSite4D ℓ.1) ℓ.2) (V ℓ))

theorem cell_one (F : FaithfulGaugeCarrier G d) (β : ℝ) (y : Site4D Nc)
    (U : Link4D Nf → G) : 1 ≤ cellCharge F β y U :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

theorem face_le_cell (F : FaithfulGaugeCarrier G d) (β : ℝ) (y : Site4D Nc)
    (U : Link4D Nf → G) {p : Plaquette4D Nf} (hp : p ∈ cellPlaqFinset y) :
    faceCharge F β p U ≤ cellCharge F β y U := by
  unfold cellCharge
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f := fun q ↦ faceCharge F β q U)
    (fun _ _ ↦ (Real.exp_pos _).le) hp

theorem read_charge {b a t x : ℝ} (ha : 0 < a) (hb : a ≤ b) (ht : 1 ≤ t)
    (hx : Real.exp (b * x) ≤ t) : x ≤ Real.log t / a := by
  rw [le_div_iff₀ ha, mul_comm]
  by_cases h : 0 ≤ x
  · exact (mul_le_mul_of_nonneg_right hb h).trans
      ((Real.le_log_iff_exp_le (by linarith : 0 < t)).mpr hx)
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_ge h)).trans
      (Real.log_nonneg ht)

theorem local_face_exp (F : FaithfulGaugeCarrier G d) (he : ∀ μ, Nf μ = 2 * Nc μ)
    {a β : ℝ} (ha : 0 < a) (hb : a / 4 ≤ β) (U : Link4D Nf → G) (V : Link4D Nc → G)
    (p : Plaquette4D Nc) :
    let x := p.1
    let μ := p.2.1.1
    let ν := p.2.1.2
    let W := fun ℓ ↦ wireCharge F a U ℓ V
    faceCharge F (a / 352) p V ≤ cellCharge F β x U +
      W (x, μ) + W (shiftSite4D x μ, ν) + W (shiftSite4D x ν, μ) + W (x, ν) := by
  intro x μ ν W
  let t := cellCharge F β x U +
    W (x, μ) + W (shiftSite4D x μ, ν) + W (shiftSite4D x ν, μ) + W (x, ν)
  have hp (ℓ) : 0 ≤ W ℓ := (Real.exp_pos _).le
  have h0 := cell_one F β x U
  have hc : cellCharge F β x U ≤ t := by
    unfold t
    linarith [hp (x, μ), hp (shiftSite4D x μ, ν), hp (shiftSite4D x ν, μ), hp (x, ν)]
  have ht := h0.trans hc
  have hw (ℓ : Link4D Nc) (h : W ℓ ≤ t) :
      pairDeficit F.rep (longTwoStep U (dblSite4D ℓ.1) ℓ.2) (V ℓ) ≤ Real.log t / (a / 4) :=
    read_charge (by positivity) le_rfl ht h
  have hc' := coarsePlaquette_deficit_le_of_cell F.rep he (U := U) (V := V)
    (δ_f := Real.log t / (a / 4)) (δ_w := Real.log t / (a / 4)) p
    (fun q hq ↦ read_charge (by positivity) hb ht ((face_le_cell F β x U hq).trans hc))
  have h1 := hp (x, μ)
  have h2 := hp (shiftSite4D x μ, ν)
  have h3 := hp (shiftSite4D x ν, μ)
  have h4 := hp (x, ν)
  have hd := hc' (hw (x, μ) (by unfold t; linarith))
    (hw (shiftSite4D x μ, ν) (by unfold t; linarith))
    (hw (shiftSite4D x ν, μ) (by unfold t; linarith)) (hw (x, ν) (by unfold t; linarith))
  change Real.exp (a / 352 * ((d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D V p))) ≤ t
  refine (Real.le_log_iff_exp_le (by linarith : 0 < t)).mp ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ a / 352)).trans_eq ?_
  field_simp
  ring

end
end Aperanton.AFreeExponentialBudgetForEveryWilsonCellAndItsFourLinks4D
