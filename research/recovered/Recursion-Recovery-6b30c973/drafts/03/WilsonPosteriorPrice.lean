import Aperanton.AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D

/- Review candidate for (23). It does not assume that a posterior normalizer
   equals one. It leaves the signed weighted numerator estimate explicit.
   No change to the Aperanton root list. -/

set_option autoImplicit false
namespace Aperanton.WilsonPosteriorPrice
open Set MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.CoherentFieldWithOneRoughPlace4D
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpect_zero_weight_pos)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)

noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
  {s : G → ℝ} {a : ℝ} {W H : (Link4D Nf → G) → ℝ}

/-- Retain the evidence denominator under a change of fine weight. -/
theorem held_reweight (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (B : Link4D Nf → Prop) [DecidablePred B] (F : (Link4D Nf → G) → ℝ)
    (V : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G s a (fun x ↦ W x * H x) B F V U =
      stepSetCondExpectW G s a W B (fun x ↦ H x * F x) V U /
        stepSetCondExpectW G s a W B H V U := by
  have hZ := stepSetCondExpect_zero_weight_pos G hs a hW hW0 B V U
  unfold stepSetCondExpectW
  rw [div_div_div_cancel_right₀ hZ.ne']
  simp only [mul_assoc]

/-- The equivalent signed numerator budget requires no division by an event probability. -/
theorem chanceOn_mul_iff (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hH : Continuous H) (hH0 : ∀ U, 0 < H U)
    (B : Link4D Nf → Prop) [DecidablePred B] (R : Set (Link4D Nf → G))
    (V : Link4D Nc → G) (U : Link4D Nf → G) (q : ℝ) :
    chanceOn s a (fun x ↦ W x * H x) B R V U ≤ q ↔
      stepSetCondExpectW G s a W B (fun x ↦ H x * R.indicator (fun _ ↦ 1) x) V U ≤
        q * stepSetCondExpectW G s a W B H V U := by
  have hpos : 0 < stepSetCondExpectW G s a W B H V U := by
    unfold stepSetCondExpectW
    exact div_pos (stepSetCondExpect_zero_weight_pos G hs a (hW.mul hH)
      (fun x ↦ mul_pos (hW0 x) (hH0 x)) B V U)
      (stepSetCondExpect_zero_weight_pos G hs a hW hW0 B V U)
  unfold chanceOn
  rw [held_reweight hs hW hW0, div_le_iff₀ hpos]

/-- Supply the local estimate of 2912 with the reference law and its exact
    weighted numerator. The clean parts are estimated in the changed law. -/
theorem resample_with_price {ι : Type*} (hs : Continuous s)
    (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hH : Continuous H) (hH0 : ∀ U, 0 < H U) (P : Finset ι)
    {S : Link4D Nf → Prop} [DecidablePred S]
    {R E : ι → Set (Link4D Nf → G)} {F : Set (Link4D Nf → G)}
    {B : ι → Link4D Nf → Prop} [∀ p, DecidablePred (B p)]
    {V : Link4D Nc → G} {U : Link4D Nf → G} {q φ : ℝ} (hq0 : 0 ≤ q)
    (hBS : ∀ p ∈ P, ∀ e, B p e → S e) (hR : ∀ p ∈ P, MeasurableSet (R p))
    (hE : ∀ p ∈ P, MeasurableSet (E p)) (hF : MeasurableSet F)
    (hprice : ∀ p ∈ P, ∀ Y : Link4D Nf → G,
      stepSetCondExpectW G s a W (B p) (fun x ↦ H x * (R p).indicator (fun _ ↦ 1) x) V Y ≤
        q * stepSetCondExpectW G s a W (B p) H V Y)
    (hread : ∀ p ∈ P, ∀ (u : Subtype (B p) → G) (Y : Link4D Nf → G),
      patchLinks (B p) u Y ∈ E p ↔ Y ∈ E p)
    (hcover : ∀ p ∈ P, F ∩ R p ⊆ E p)
    (hφF : chanceOn s a (fun x ↦ W x * H x) S (F ∩ cleanOn P R) V U ≤ φ)
    (hφE : ∀ p ∈ P, chanceOn s a (fun x ↦ W x * H x) S (E p ∩ cleanOn P R) V U ≤ φ) :
    chanceOn s a (fun x ↦ W x * H x) S F V U ≤ φ + P.card * q * (φ + P.card * q) := by
  refine chanceOn_le_of_resampled (B := B) (R := R) (E := E)
    hs (hW.mul hH) (fun x ↦ mul_pos (hW0 x) (hH0 x))
    P hq0 hBS hR hE hF ?_ hread hcover hφF hφE
  intro p hp Y
  exact (chanceOn_mul_iff (a := a) hs hW hW0 hH hH0 (B p) (R p) V Y q).mpr (hprice p hp Y)

end
end Aperanton.WilsonPosteriorPrice

#print axioms Aperanton.WilsonPosteriorPrice.held_reweight
#print axioms Aperanton.WilsonPosteriorPrice.chanceOn_mul_iff
#print axioms Aperanton.WilsonPosteriorPrice.resample_with_price
