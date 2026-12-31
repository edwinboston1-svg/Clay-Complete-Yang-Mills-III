import Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

/- PROBE 1 (the known answer at the full weight). For `χ = 1` the soft complement `1 - χ` is
   the zero function, so every configuration lies in the event of the good exteriors at every
   threshold `t ≥ 0`: the event is the whole space. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} (R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) {t : ℝ} (ht : 0 ≤ t) :
    softGoodExteriorEvent G s β M R z (fun _ ↦ (1 : ℝ)) t = Set.univ := by
  refine Set.eq_univ_of_forall fun U ↦ ?_
  change ∀ j : Fin R,
    ballCondExpect G s β M (R + j.1) z (fun _ ↦ (1 : ℝ) - 1) U ≤ t
  intro j
  have hc : Continuous (fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)) := continuous_const
  have h := ballCondExpect_sub G hs β (r := R + j.1) z hc hc U
  rw [h, sub_self]
  exact ht

/- PROBE 2 (the step at one configuration, at `a = 0`). At `a = 0` the left side is `1` and the
   bound reads `1 ≤ 1 * ballCondExpect ρ (χ + 1)`; the theorem gives it for every `χ` with
   values in `[0, 1]`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r ρ : ℕ} [NeZero M] (hrρ : r ≤ ρ)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c B t : ℝ)
    (hB : ∀ U, |ballCondExpect G s β M r z Φ U - c| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1) (W : Link4D (cube4 M) → G)
    (hW : ballCondExpect G s β M ρ z (fun U ↦ 1 - χ U) W ≤ t) :
    Real.exp ((0 : ℝ) * |ballCondExpect G s β M ρ z Φ W - c|) ≤
      Real.exp ((0 : ℝ) * B * t) * ballCondExpect G s β M ρ z
        (fun U ↦ χ U * Real.exp ((0 : ℝ) * |ballCondExpect G s β M r z Φ U - c|) + 1) W :=
  exp_abs_ballCondExpect_sub_le_of_softCompl G hs β hrρ z hΦ c le_rfl hB hχ hχ0 hχ1 W hW

/- PROBE 3 (the assembled statement is used as a term). The three clauses of `AWM7`, taken
   apart. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a B M₀ : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hsingle : ymExpect4D G s β (cube4 M)
      (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)) ≤ M₀) :
    ymExpect4D G s β (cube4 M)
        ((softGoodExteriorEvent G s β M R z χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β (cube4 M) (fun U ↦ 1 - χ U) :=
  (ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall G hs β hR z hψ ha hB
    hχ hχ0 hχ1 hsingle).2.2

#print axioms softGoodExteriorEvent
#print axioms ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall
#print axioms ymExpect4D_weight_mul_exp_abs_annulusCondCentred_le
