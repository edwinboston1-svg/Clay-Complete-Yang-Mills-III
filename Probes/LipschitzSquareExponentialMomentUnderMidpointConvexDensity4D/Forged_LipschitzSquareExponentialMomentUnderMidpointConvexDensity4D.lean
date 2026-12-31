import Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D

/- FORGED CONTROL. A false claim that must be rejected: the exponential moment of `t g^2` is
   claimed to be at most the exponential of `t` times the second moment (the factor `1` in the
   place of the proved factor `2`). The claim is false: by Jensen's inequality the exponential
   moment of `t g^2` is at least `exp (t E[g^2])`, with equality only when `g^2` is constant
   under the density. -/
example {D : ℕ} {a b κ L t : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (ht : 0 ≤ t) (htκ : 8 * L ^ 2 * t ≤ κ) :
    boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) ≤
      Real.exp (t * boxProbExpect D a b W (fun x ↦ g x ^ 2)) :=
  boxProbExpect_exp_sq_le_exp_two_mul_secondMoment hlt hκ hL hW hg hW_sc hg_lip ht htκ
