import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

/-! Control 5 of `GradedDobrushinExitAndProfileStepUnboundedCold4D`:
the row `GDX2` offered a potential bounded by `B + 1`. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (hrN : ∀ μ : Fin 4, r₀ < N μ)
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {B ρ γ₀ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (halpha : gradedKPDobrushinAlpha b β c_rect (B / ρ ^ r₀) ρ ≤ 1 - γ₀)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_cont : Continuous Φ) (hbad : ∀ P, |Φ P| ≤ B + 1)
    {τ u : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {h : (Link4D N → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ₀ * gibbsVar (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) h ≤
      heatBathDirichlet (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) h :=
  dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin hr₀ hN3 hrN L hs hb β c_rect hB
    hρ0 hρ1 hγ₀_0 hγ₀_1 halpha hΦ_cont hbad hτ hu hh
