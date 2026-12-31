/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-!
# Probe of `Aperanton.ThickTubeSpreadJensenAndSectorContraction4D` (`TTSJ1`–`TTSJ3`)
-/

set_option autoImplicit false

namespace Aperanton.ThickTubeSpreadJensenAndSectorContraction4DProbe

open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.UnboundedCold
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-- P1 (`TTSJ1`): Disjoint `2 × 2` thick-tube partition of `boxHalf4D 4` (`8 * 4^4 = 2048`) and
`SU(3)` full-plane `[64/3 * β, 8/3 * π^2 * β]` Cartan spread bracket. -/
theorem p1_su3_disjoint_tubes_and_spread_bracket {β : ℝ} (hβ : 0 ≤ β) :
    (((Finset.univ : Finset (Fin 2 × Fin 4)).biUnion
        (fun idx ↦ tubePlaqSet4D (boxHalf4D 4) 2 idx)).card = 2048) ∧
    (64 / 3 : ℝ) * β ≤ sunTubeSpreadDeficit 3 β (4 * 4 ^ 2) 8 2 ∧
    sunTubeSpreadDeficit 3 β (4 * 4 ^ 2) 8 2 ≤ (8 / 3 : ℝ) * Real.pi ^ 2 * β := by
  have hdisj := (tubePlaqSet4D_pairwiseDisjoint_and_card (boxHalf4D 4)
    (w := 2) (K₀ := 2) (K₁ := 4) (by decide) (by decide)).2.2
  simp only [boxHalf4D, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at hdisj
  have hbr := sunTubeSpreadDeficit_two_sided_bracket.2.2
    (n := 3) (L := 4) (K_tubes := 8) (w := 2) (by decide) hβ (by decide) (by decide)
  norm_num at hdisj hbr
  exact ⟨hdisj, by linarith [hbr.1], by linarith [hbr.2]⟩

/-- P2 (`TTSJ2`): Concrete QCD `SU(3)` `SUNFiniteWindowNeutralTwistHyp → UnboundedCold`. -/
theorem p2_su3_unboundedCold_of_finiteWindow (hfin : SUNFiniteWindowNeutralTwistHyp 3) :
    UnboundedCold (swapDefect4D SU3Group su3GaugeCarrier.wilsonPlaq) :=
  (sun_unboundedCold_of_finiteWindowNeutralTwist (n := 3) (by decide) hfin).1

/-- P3 (`TTSJ3`): Unconditional `SUNGroup n` (`n ≥ 2`) `Im χ_n = 0`, center-twist Jensen floor, and
`(0, 2)` 2-site Schur evaluation on `boxFull4D 1 = (2, 2, 2, 2)`. -/
theorem p3_sun_ymExpect4D_jensen_and_schur {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    (θ : ℝ) :
    ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxFull4D 1)
      (fun U ↦ ((sunFundRep n).char
        (plaquetteHolonomy4D U (0, ⟨(0, 2), by decide⟩))).im) = 0 ∧
    (letI : NeZero n := ⟨by omega⟩
     Real.exp (-β * (n : ℝ) * ∑ b : Fin 3,
         (1 - Real.cos (2 * Real.pi * (((1 : Fin 3 → ZMod n) b).val : ℝ) / (n : ℝ))) *
           ((∏ μ : Fin 4, (boxFull4D 1 μ : ℝ)) /
             ((boxFull4D 1 0 : ℝ) * (boxFull4D 1 (Fin.succ b) : ℝ)))) ≤
       Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxFull4D 1) (sunTwist n 1) /
         wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxFull4D 1)) ∧
    ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxFull4D 1)
      (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n)
        (plaquetteHolonomy4D
          ((fun e : Link4D (boxFull4D 1) ↦ if e.2 = 0 then sunCartanDiag n θ else 1) * U)
          (0, ⟨(0, 2), by decide⟩))) =
      (1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ)) *
        ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxFull4D 1)
          (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U (0, ⟨(0, 2), by decide⟩))) := by
  have hj := sun_ymExpect4D_im_char_eq_zero_and_Zt_jensen_floor hn
  have hN2 : ∀ μ : Fin 4, 2 ≤ boxFull4D 1 μ := fun μ ↦ by fin_cases μ <;> decide
  exact ⟨hj.1 β (boxFull4D 1) (0, ⟨(0, 2), by decide⟩),
    hj.2 hβ (boxFull4D 1) 1,
    sun_ymExpect4D_temporalCartan_plaq02_schur hn β hN2 (fun _ _ ↦ θ) 0⟩

end Aperanton.ThickTubeSpreadJensenAndSectorContraction4DProbe
