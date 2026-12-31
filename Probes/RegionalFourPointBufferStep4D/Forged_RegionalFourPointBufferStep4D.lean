import Aperanton.RegionalFourPointBufferStep4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D

/- FORGED CONTROL. A false claim that must be rejected: the buffer step is claimed to HALVE the
   constant (the four-point inequality over the region and its buffer with `C / 2`). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B Λ_buf : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_B Λ_buf)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {f g κh : (Link4D Nf → G) → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hκ_m : Measurable κh)
    {Bf Bg Bκ : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (hκ_b : ∀ U, |κh U| ≤ Bκ)
    (κ : (NonTreeIn4D Nc Nf hNf Λ_buf → G) → ℝ)
    (hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ κ b)
    (hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ_B → G) (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (W : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      κh (extendTreeOne (patchNonTree hNf Λ_B W_B (regGlueOut hNf Λ_B Λ_buf b W))) = κ b)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G), 0 < κ b → 0 < κ b' →
      ∀ (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf b W) *
          regTreeGaugeIntegral G hNf Λ_B s a β g Vc (regGlueOut hNf Λ_B Λ_buf b' W') ≤
        C * (regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf b' W') *
          regTreeGaugeIntegral G hNf Λ_B s a β g Vc (regGlueOut hNf Λ_B Λ_buf b W)))
    (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) :
    regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * κh U) Vc W *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * κh U) Vc W' ≤
      C / 2 * (regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * κh U) Vc W' *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * κh U) Vc W) :=
  regTreeGaugeIntegral_fourPoint_buffer G hNf Λ_B Λ_buf hdisj hs a β hf_m hg_m hκ_m hf_b hg_b
    hκ_b κ hκ0 hκ_eq Vc C hfour W W'
