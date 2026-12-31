import Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of `GCB1` (no bad
   cell in the 3-collar of the ball) the ball group's cutoff is 0 (the module proves it is 1,
   and the probe meets the hypotheses at the unit coarse field and the unit fine
   configuration). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hgood : ∀ w ∈ regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)),
      (Vc, U) ∉ cellBadStepEvent L hNf δ_f δ_w w) :
    cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U = 0 :=
  cleanBallGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n hδf hδw hdel hrsf hrplaq hralign Vc U
    hgood
