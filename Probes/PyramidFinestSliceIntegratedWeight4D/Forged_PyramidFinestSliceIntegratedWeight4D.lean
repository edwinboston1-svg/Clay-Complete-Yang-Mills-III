import Aperanton.PyramidFinestSliceIntegratedWeight4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D

/- FORGED CONTROL. A false claim that must be rejected: the weight of an integrated set of the
   finest level is claimed to be the one-rung partition integral alone, WITHOUT the product of
   the kernels of the coarser block steps. (The claim is false whenever that product is not
   `1`.) -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondPartition G s aSeq β₀ Nc (r + 1) P V ω =
      stepSetPartition G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) β₀ (finestLinkSet P)
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) :=
  trajCondPartition_finestLevel_eq G s aSeq β₀ Nc r P hP V ω
