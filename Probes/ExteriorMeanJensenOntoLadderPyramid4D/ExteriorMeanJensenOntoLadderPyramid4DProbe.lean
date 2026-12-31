import Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

/- PROBE 1 (the known answer). The ladder's expectation of the constant `1` is `1`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun _ ↦ (1 : ℝ)) = 1 := by
  have h := iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ Nc r
    (F := fun _ ↦ (1 : ℝ)) continuous_const
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β₀ (scaleBox4D r Nc) 1] at h
  exact h

/- PROBE 2 (the step at the full set of finest links is Jensen's inequality for the pyramid's
   mean). With `P_top` every finest link, the functions that read its outside are the constants;
   the constant `b = E[ψ]` satisfies the law, and the step reads
   `exp (a (E[ψ] - c)) ≤ E_ladder[exp (a (pyrCondExpect ψ - c))]`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    {ψ : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (hψ : Continuous ψ) (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun _ ↦ (1 : ℝ) * Real.exp (a *
          (ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) ψ - c))) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (1 : ℝ) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) := by
  refine ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect G hs aSeq
    β₀ z (fun _ ↦ True) (fun _ _ ↦ trivial) (ψ := ψ)
    (b := fun _ ↦ ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) ψ)
    (χ := fun _ ↦ (1 : ℝ)) hψ continuous_const continuous_const (fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ?_ a c
  intro G_ext _ hconst
  have hc : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      G_ext U = G_ext (fun _ ↦ 1) := fun U ↦
    hconst U (fun _ ↦ 1) (fun e he ↦ absurd trivial he)
  have e1 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦ G_ext U * ψ U) =
      fun U ↦ G_ext (fun _ ↦ 1) * ψ U := by
    funext U
    rw [hc U]
  have e2 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        G_ext U * ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) ψ) =
      fun _ ↦ G_ext (fun _ ↦ 1) * ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) ψ := by
    funext U
    rw [hc U]
  rw [e1, e2,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β₀ (scaleBox4D (r + 1) (cube4 M))
      (G_ext (fun _ ↦ 1)) ψ,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β₀ (scaleBox4D (r + 1) (cube4 M))]

#print axioms ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect
#print axioms ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_pyrCondExpect
