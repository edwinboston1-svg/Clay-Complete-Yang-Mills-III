import Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D

/- PROBE (the known answer of the lifted set). In a ladder of two block steps a link of the
   coarser level is not a member of the set lifted from the finest level, and a link of the
   finest level is a member exactly when it is in the set. -/
example {Nc : Fin 4 → ℕ} (S : Link4D (scaleBox4D (1 + 1) Nc) → Prop)
    (e : Link4D (scaleBox4D (0 + 1) Nc)) :
    ¬ ladderFinestSet 1 S (⟨(0 : Fin 2), e⟩ : TrajLink4D Nc 2) :=
  fun h ↦ absurd (ladderFinestSet_level 1 S _ h) Nat.zero_ne_one

example {Nc : Fin 4 → ℕ} (S : Link4D (scaleBox4D (1 + 1) Nc) → Prop)
    (e : Link4D (scaleBox4D (1 + 1) Nc)) :
    ladderFinestSet 1 S ⟨Fin.last 1, e⟩ ↔ S e :=
  finestLinkSet_ladderFinestSet 1 S e

#print axioms ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_trajCondExpect
#print axioms ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_regTreeGauge
