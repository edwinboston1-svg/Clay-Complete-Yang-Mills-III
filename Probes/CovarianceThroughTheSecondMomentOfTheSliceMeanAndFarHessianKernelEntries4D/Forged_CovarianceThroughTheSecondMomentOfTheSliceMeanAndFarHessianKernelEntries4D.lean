import Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D

/- FORGED CONTROL. A false claim that must be rejected: the square of the covariance of a
   pinned pickup at most `0` (the claim with the right side `0` in the place of
   `ε² · second moment`). The statement that holds is taken from the module's law first; the
   false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ c ε : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hΨ_off : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      Ψ (patchLinks S_a u U') = Ψ U')
    (hpin : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c| ≤ ε)
    (d : ℝ) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U) ^ 2 ≤ 0 := by
  have htrue : (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U) ^ 2 ≤
      ε ^ 2 *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (Ψ U' - d) ^ 2) Vc U :=
    stepSetCondExpect_cov_sq_le_of_pinned G hs a β S_a S hsub hΦ_m hΨ_m hΦ_b hΨ_b Vc hΨ_off
      hpin d U
  exact htrue
