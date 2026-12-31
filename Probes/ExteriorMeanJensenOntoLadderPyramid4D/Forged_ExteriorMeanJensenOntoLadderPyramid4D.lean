import Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

/- FORGED CONTROL. A false claim that must be rejected: the step is claimed with the factor
   `1 / 2` on the ladder's side. (The claim is false: at `a = 0`, `χ = 1` and `P_top` every
   finest link both expectations are `1`.) -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    (P_top : Link4D (scaleBox4D (r + 1) (cube4 M)) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M z (coarseProjSite (r + 1) e.1) ≤ R' → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ χ U * Real.exp (a * (b U - c))) ≤
      1 / 2 * iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) :=
  ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect G hs aSeq β₀ z
    P_top hgeo hψ hb hχ hχ0 hb_ext hχ_ext hlaw a c
