import Aperanton.ConditionalMeanLocalSlopeOnBox4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D

/- FORGED CONTROL. A false claim that must be rejected: the response of a mean is claimed with
   HALF the factor `exp (L_b^2 / κ') - 1`. -/
example {D : ℕ} {a b κ' L_b : ℝ} (hlt : a < b) (hκ' : 0 < κ') (hLb : 0 ≤ L_b)
    {W W' g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hW' : Continuous W') (hg : Continuous g)
    (hW'_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W' (fun i ↦ (x i + y i) / 2) ≤
        (W' x + W' y) / 2 - (κ' / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hb_lip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(W' x - W x) - (W' y - W y)| ≤ L_b * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    (boxProbExpect D a b W' g - boxProbExpect D a b W g) ^ 2 ≤
      (boxProbExpect D a b W (fun x ↦ g x ^ 2) - (boxProbExpect D a b W g) ^ 2) *
        ((Real.exp (L_b ^ 2 / κ') - 1) / 2) :=
  boxProbExpect_mean_response_sq_le_variance hlt hκ' hLb hW hW' hg hW'_sc hb_lip
