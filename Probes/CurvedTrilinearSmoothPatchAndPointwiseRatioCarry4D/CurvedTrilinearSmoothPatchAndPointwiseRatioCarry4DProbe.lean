/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

set_option autoImplicit false

namespace Aperanton.CurvedTrilinearSmoothPatchProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

noncomputable section

private instance instNeZeroCube4Two (μ : Fin 4) : NeZero (cube4 2 μ) :=
  ⟨Nat.succ_ne_zero 1⟩

private instance instNeZeroCube4Four (μ : Fin 4) : NeZero (cube4 4 μ) :=
  ⟨Nat.succ_ne_zero 3⟩

private lemma hNf_two_four : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ :=
  fun _ ↦ rfl

/-- Positive KAT 1: `curvedTrilinearSmoothField4D` on `SU2Group` (`Nc = 2^4, Nf = 4^4`) equals `1`
    at zero tilt and trivial coarse gauge, and has zero plaquette and stapled deficits for
    arbitrary coarse gauge `g_c`. -/
theorem su2_curvedTrilinearSmoothField4D_zero_kat :
    let L := su2IsCompactConnectedSimpleLieGroup
    (∀ e : Link4D (cube4 4),
      curvedTrilinearSmoothField4D L hNf_two_four (fun _ : Site4D (cube4 2) ↦ (1 : SU2Group))
        0 e = 1) ∧
    (∀ (g_c : Site4D (cube4 2) → SU2Group) (p : Plaquette4D (cube4 4)),
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf_two_four g_c 0) p) = 0) := by
  intro L
  obtain ⟨h1, h2, _⟩ := curvedTrilinearSmoothField4D_zero_one L hNf_two_four
  exact ⟨h1, h2⟩

/-- Positive KAT 2: `pointwiseCarry_of_twoSidedRatio_on_class` on the trivial identity tower over
    `Unit` gives `g () ≤ 2 * g () + B_g * 0 = 2 * g ()`. -/
theorem unit_pointwiseCarry_kat :
    let T0 : CondExpectTower Unit := {
      E := fun _ f x ↦ f x
      globalE := fun f ↦ f ()
      E_const := fun _ _ _ ↦ rfl
      globalE_const := fun _ ↦ rfl
      E_add := fun _ _ _ _ ↦ rfl
      globalE_add := fun _ _ ↦ rfl
      E_smul := fun _ _ _ _ ↦ rfl
      globalE_smul := fun _ _ ↦ rfl
      E_mono := fun _ {_ _} h x ↦ h x
      globalE_mono := fun h ↦ h ()
      E_tower := fun _ _ _ ↦ rfl
      globalE_tower := fun _ _ ↦ rfl
    }
    let T := ofCondExpectTower T0
    T.E 1 (fun _ ↦ (1 : ℝ)) () ≤
      2 * Real.exp (2 * 0) * T.globalE (fun _ ↦ (1 : ℝ)) +
        1 * T.E 1 (fun _ ↦ 1 - (1 : ℝ)) () :=
  pointwiseCarry_of_twoSidedRatio_on_class _ (m := 0) (M := 1) (Nat.zero_le 1)
    (μ_g := 1) (δ := 0) (B_g := 1) trivial trivial zero_le_one zero_le_one le_rfl
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (by change (1 / 2 : ℝ) ≤ 1; norm_num)
    (fun _ ↦ by change Real.exp (-0) * 1 * 1 ≤ 1 * 1; simp)
    (fun _ ↦ by change 1 * 1 ≤ Real.exp 0 * 1 * 1; simp) ()

/-- Positive KAT 3: `iterTrajExpect_exp_telescope_of_nestedLinkSets_le` at `J = 0` on `SU2Group`
    holds with exact factor `Real.exp 0 = 1`. -/
theorem su2_iterTrajExpect_exp_telescope_zero_kat
    (V : Link4D (cube4 2) → SU2Group) :
    let L := su2IsCompactConnectedSimpleLieGroup
    UVCurvedFibreAndCoarseCumulant4D.iterTrajExpect SU2Group L.carrier.wilsonPlaq
        (fun _ ↦ 1) 1 (cube4 2) 1 V
        (fun _ ↦ (1 : ℝ) * Real.exp (1 * ∑ j ∈ Finset.range 0, (0 : ℝ))) ≤
      Real.exp (∑ j ∈ Finset.range 0, (0 : ℝ)) *
        UVCurvedFibreAndCoarseCumulant4D.iterTrajExpect SU2Group L.carrier.wilsonPlaq
          (fun _ ↦ 1) 1 (cube4 2) 1 V (fun _ ↦ (1 : ℝ)) := by
  intro L
  exact iterTrajExpect_exp_telescope_of_nestedLinkSets_le SU2Group
    L.carrier.continuous_wilsonPlaq (fun _ ↦ 1) 1 (cube4 2) 1 (fun _ _ ↦ True)
    (fun _ _ h ↦ h) V 0 1 (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ _ ↦ rfl)

#print axioms su2_curvedTrilinearSmoothField4D_zero_kat
#print axioms unit_pointwiseCarry_kat
#print axioms su2_iterTrajExpect_exp_telescope_zero_kat

end

end Aperanton.CurvedTrilinearSmoothPatchProbe
