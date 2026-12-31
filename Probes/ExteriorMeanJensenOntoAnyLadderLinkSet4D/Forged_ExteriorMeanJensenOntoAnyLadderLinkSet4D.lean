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

/- FORGED CONTROL. A false claim that must be rejected: the step with the SIGN OF `a` REVERSED
   on the ladder's side (the moment of `a (b - c)` under Wilson's measure bounded by the
   ladder's moment of `-a (D - c)`). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (P_top : Link4D (scaleBox4D (r + 1) Nc) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) Nc), finestLinkSet P e → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c))) ≤
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (-a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) :=
  ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect G hs aSeq β₀ Nc r
    P P_top hgeo hψ hb hχ hχ0 hb_ext hχ_ext hlaw a c
