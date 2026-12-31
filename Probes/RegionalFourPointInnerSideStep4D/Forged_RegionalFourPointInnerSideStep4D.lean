import Aperanton.RegionalFourPointInnerSideStep4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalFourPointInnerSideStep4D

/- FORGED CONTROL. A false claim that must be rejected: the inner-side step is claimed to HALVE
   the constant (from the mixed four-point inequality of the group with the constant `C`, the
   four-point inequality over the group and its inner side with the constant `C / 2`). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F χ : (Link4D Nf → G) → ℝ} (hF : Continuous F) (hχ : Continuous χ)
    (hF0 : ∀ U : Link4D Nf → G, 0 ≤ F U)
    (hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Λ_m W_m' (regGlueOut hNf Λ_m Λ_i W_i W_o'))))
    (Vc : Link4D Nc → G) (C : ℝ)
    (hmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o') ≤
        C * (regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o)))
    (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W_o *
        regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W_o' ≤
      C / 2 * (regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W_o' *
        regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W_o) :=
  regTreeGaugeIntegral_fourPoint_innerSide G hNf Λ_m Λ_i hdisj hs a β hF hχ hF0 hF_loc Vc C
    hmix W_o W_o'
