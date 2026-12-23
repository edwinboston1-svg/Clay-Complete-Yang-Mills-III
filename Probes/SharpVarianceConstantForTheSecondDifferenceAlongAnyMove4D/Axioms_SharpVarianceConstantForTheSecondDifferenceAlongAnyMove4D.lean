import Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D
open Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D

/- KNOWN ANSWERS. -/

/-- The sharp cumulant inequality at the zero function and `δ = 0`. -/
theorem probe_sharp_cumulant_at_zero {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G] {W : (S → G) → ℝ}
    {m M : ℝ} (hW : Measure.Weight W m M) :
    -Real.log (Measure.gibbs μ W (fun _ ↦ Real.exp (-(0 : ℝ)))) ≤
      Measure.gibbs μ W (fun _ ↦ (0 : ℝ)) -
        (1 / 2 - 0) * gibbsVar μ W (fun _ ↦ (0 : ℝ)) :=
  neg_log_gibbs_exp_neg_le_gibbs_sub_sharp μ hW (D := fun _ ↦ (0 : ℝ)) measurable_const
    le_rfl (by norm_num) (fun _ ↦ by norm_num)

/-- The ladder at `SU(2)`, the whole ladder co-moving, with the sharp constant at `δ = 1 / 4`. -/
theorem probe_su2_ladder_sharp_quarter {s : SU2Group → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4))
    (W₀ V : Link4D Nc → SU2Group)
    (hp : ∀ ω, |trajFirstDiff SU2Group s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω| ≤ 1 / 4)
    (hm : ∀ ω,
      |trajFirstDiff SU2Group s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω| ≤ 1 / 4) :
    -Real.log (iterStapledBoltzmann4D SU2Group s aSeq β Nc r (V * W₀)) +
          -Real.log (iterStapledBoltzmann4D SU2Group s aSeq β Nc r (V * W₀⁻¹)) -
        2 * -Real.log (iterStapledBoltzmann4D SU2Group s aSeq β Nc r V) ≤
      iterTrajExpect SU2Group s aSeq β Nc r V
            (trajFirstDiff SU2Group s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          iterTrajExpect SU2Group s aSeq β Nc r V
            (trajFirstDiff SU2Group s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) -
        (1 / 2 - 1 / 4) * (trajVar SU2Group s aSeq β Nc r V
              (trajFirstDiff SU2Group s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          trajVar SU2Group s aSeq β Nc r V
              (trajFirstDiff SU2Group s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹))) :=
  neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_var_of_ladderMove SU2Group
    hs aSeq β Nc r σ₀ W₀ V (by norm_num) (by norm_num) hp hm

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms neg_log_gibbs_exp_neg_le_gibbs_sub_sharp
#print axioms neg_log_integral_sub_le_gibbs_sub_sharp_of_measurePreserving
#print axioms neg_log_integral_secondDifference_le_gibbs_sub_sharp_of_measurePreserving
#print axioms neg_log_iterTrajPartition_secondDifference_le_mean_sub_sharp_var
#print axioms
  neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_var_of_ladderMove
#print axioms stapled_integratedSlice_secondDifference_le_mean_sub_sharp_var_of_transMove
#print axioms probe_sharp_cumulant_at_zero
#print axioms probe_su2_ladder_sharp_quarter
