/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D

/-!
# Consumer Probe and Axiom Audit for Wave-5 Module

Exercises concrete instantiations on 4D SU(2) of the canonical cell-sum decomposition and global
L-uniform polynomial-times-exponential envelope, plus the t = 0 Wilson slope and factor-4
canonical-fine-field deficit identities:
* `kat1_su2_cell_decomp_seam_card_and_geom_envelope`
* `kat2_su2_tiltSlope_zero_and_canonical_deficit`
-/

set_option autoImplicit false

namespace Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlopeProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D

/-- Concrete instantiation on 4D SU(2) of the canonical cell decomposition of `remHalf`, the odd
    seam block cardinality bound `<= 12 * L^2`, and the `L`-uniform `(1 - rho)^4 * L^4 * rho^L <=
    256` envelope at `rho = 7 / 20`. -/
theorem kat1_su2_cell_decomp_seam_card_and_geom_envelope
    (a β b : ℝ) (L : ℕ) [NeZero L] (V : Link4D (boxHalf4D L) → SU2Group) :
    remHalf SU2Group su2GaugeCarrier.wilsonPlaq a β b L V =
      remHalf SU2Group su2GaugeCarrier.wilsonPlaq a β b L 1 +
        ∑ x : Site4D (boxHalf4D L),
          canonicalCellObs (boxHalf4D L)
            (remHalf SU2Group su2GaugeCarrier.wilsonPlaq a β b L) x V ∧
    (oddSeamBlocks4D (boxFull4D L)).card ≤ 12 * L ^ (2 : ℕ) ∧
    (1 - (7 / 20 : ℝ)) ^ (4 : ℕ) * (L : ℝ) ^ (4 : ℕ) * (7 / 20 : ℝ) ^ L ≤ 256 := by
  have hRh := (Aperanton.CovariantStapledBlockGauge4D.exp_polymerRem_stapled SU2Group
    (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) su2GaugeCarrier.continuous_wilsonPlaq a β b).1
  have h1 := (canonicalCellObs_sum_eq_and_continuous (boxHalf4D L) hRh).1 V
  have h2 := card_oddSeamBlocks4D_le (boxFull4D L)
  have h12 : boxFull4D L 2 * boxFull4D L 3 + boxFull4D L 1 * boxFull4D L 3 +
      boxFull4D L 1 * boxFull4D L 2 = 12 * L ^ (2 : ℕ) := by
    dsimp [boxFull4D]
    ring
  rw [h12] at h2
  have h3 := one_sub_pow_mul_nat_pow_mul_geom_le (p := 4) (by norm_num)
    (ρ := 7 / 20) (by norm_num) (by norm_num) L
  have h256 : ((4 : ℕ) : ℝ) ^ (4 : ℕ) = 256 := by norm_num
  rw [h256] at h3
  exact ⟨h1, h2, h3⟩

/-- Concrete instantiation on 4D SU(2) (`s 1 = 2`) of the `t = 0` `tiltSlope` decomposition and the
    `-4 * defectSlope` canonical-fine-field deficit identity. -/
theorem kat2_su2_tiltSlope_zero_and_canonical_deficit
    (a b δ : ℝ) (L : ℕ) [NeZero L] :
    (tiltSlope SU2Group su2GaugeCarrier.wilsonPlaq a (b + δ) b L 0 -
        tiltSlope SU2Group su2GaugeCarrier.wilsonPlaq a b b L 0 -
        δ * defectSlope su2GaugeCarrier.wilsonPlaq b L =
      2 * ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq b (boxHalf4D L)
            (fun V ↦ ∫ β' in b..(b + δ),
              (Aperanton.CovariantStapledBlockGauge4D.condFluctExpect SU2Group
                (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                su2GaugeCarrier.wilsonPlaq a β' (plaqSum su2GaugeCarrier.wilsonPlaq) V -
                plaqSum su2GaugeCarrier.wilsonPlaq V)) -
        ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq b (boxFull4D L)
          (fun W ↦ ∫ β' in b..(b + δ),
            (Aperanton.CovariantStapledBlockGauge4D.condFluctExpect SU2Group
              (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              su2GaugeCarrier.wilsonPlaq a β' (plaqSum su2GaugeCarrier.wilsonPlaq) W -
              plaqSum su2GaugeCarrier.wilsonPlaq W))) ∧
    defectSlope su2GaugeCarrier.wilsonPlaq b L =
      -(2 * ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq b (boxHalf4D L)
            (twPlaqDeficit4D 2 su2GaugeCarrier.wilsonPlaq 1) -
          ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq b (boxFull4D L)
            (twPlaqDeficit4D 2 su2GaugeCarrier.wilsonPlaq 1)) := by
  have hs1 : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
    simpa using Aperanton.Peristrophe.wilsonPlaq_one su2GaugeCarrier
  have h1 := tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress
    su2GaugeCarrier.continuous_wilsonPlaq a b δ L
  have h2 := (defectSlope_eq_neg_twPlaqDeficit_and_canonicalFineField_four_mul
    su2GaugeCarrier.continuous_wilsonPlaq hs1 b L).1
  exact ⟨by linarith, h2⟩

end Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlopeProbe

section AxiomAudit
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlopeProbe

#print axioms kat1_su2_cell_decomp_seam_card_and_geom_envelope
#print axioms kat2_su2_tiltSlope_zero_and_canonical_deficit
end AxiomAudit
