import Aperanton.RegionalFourPointBufferStep4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D

/- PROBE (the known answer at the constant cutoff). With the cutoff 1 the buffer step is the
   enlargement of a four-point inequality from a region to a larger one, for bounded
   measurable functions: the positivity conditions of its hypothesis are discharged. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B Λ_buf : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_B Λ_buf)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {f g : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    {Bf Bg : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf b W) *
          regTreeGaugeIntegral G hNf Λ_B s a β g Vc (regGlueOut hNf Λ_B Λ_buf b' W') ≤
        C * (regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf b' W') *
          regTreeGaugeIntegral G hNf Λ_B s a β g Vc (regGlueOut hNf Λ_B Λ_buf b W)))
    (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) :
    regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * (1 : ℝ)) Vc W *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * (1 : ℝ)) Vc W' ≤
      C * (regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * (1 : ℝ)) Vc W' *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * (1 : ℝ)) Vc W) :=
  regTreeGaugeIntegral_fourPoint_buffer G hNf Λ_B Λ_buf hdisj hs a β
    (κh := fun _ ↦ (1 : ℝ)) hf_m hg_m measurable_const hf_b hg_b (Bκ := 1)
    (fun _ ↦ le_of_eq abs_one) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) Vc C
    (fun b b' _ _ V V' ↦ hfour b b' V V') W W'

#print axioms regTreeGaugeIntegral_union_eq_of_measurable
#print axioms regTreeGaugeIntegral_fourPoint_buffer
