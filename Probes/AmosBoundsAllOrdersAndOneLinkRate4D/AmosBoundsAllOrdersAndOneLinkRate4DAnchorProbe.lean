import Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
import Aperanton.SU2HaarBesselEnclosure4D

/-! The anchor of `AmosBoundsAllOrdersAndOneLinkRate4D` on a definition it does not own: its first
quotient `hbK 2 / hbJ 2` is the library's normalised spin-1/2 character ratio `su2CharRatio1`
(`SU2HaarBesselEnclosure4D`), integral for integral.  So the first level of one link,
`linkEnergy 1 β`, is `- log (su2CharRatio1 β)`. -/

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
open Aperanton.SU2HaarBesselEnclosure4D

noncomputable section

/-- The first quotient is the library's spin-1/2 character ratio. -/
theorem ratio_two_eq_su2CharRatio1 (β : ℝ) : hbK 2 β / hbJ 2 β = su2CharRatio1 β := by
  unfold su2CharRatio1 su2WeylI1 su2WeylI0 hbK hbJ
  congr 1
  · apply intervalIntegral.integral_congr
    intro θ _
    beta_reduce
    ring
  · apply intervalIntegral.integral_congr
    intro θ _
    beta_reduce
    ring

/-- The first level of one link in the library's letters. -/
example {β : ℝ} (hβ : 0 < β) : linkEnergy 1 β = -Real.log (su2CharRatio1 β) := by
  have hJ := J_pos 2 β
  have hK := hbK_pos 2 hβ
  rw [← ratio_two_eq_su2CharRatio1, Real.log_div hK.ne' hJ.ne']
  simp [linkEnergy, lnRatio]

end
