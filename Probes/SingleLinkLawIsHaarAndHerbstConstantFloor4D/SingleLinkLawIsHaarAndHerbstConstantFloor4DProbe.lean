import Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D

/-! Known answers of `SingleLinkLawIsHaarAndHerbstConstantFloor4D` (the desk note
`unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`, section 12). -/

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D

/-- K1: the expectation of the trace of one link is `0` at every coupling. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {e : Link4D N} (hN : 2 ≤ N e.2) (β : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ charPlaq SU2Group su2FundRep (U e)) = 0 :=
  (ymExpect4D_link_eq_haar SU2Group (shiftSite4D_ne_self e.1 hN)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) β
    (continuous_charPlaq SU2Group su2FundRep)).trans su2_haar_char

/-- K2: the expectation of the square of the trace of one link is `1` at every coupling. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {e : Link4D N} (hN : 2 ≤ N e.2) (β : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ charPlaq SU2Group su2FundRep (U e) ^ 2) = 1 :=
  (ymExpect4D_link_eq_haar SU2Group (shiftSite4D_ne_self e.1 hN)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) β
    ((continuous_charPlaq SU2Group su2FundRep).pow 2)).trans su2_haar_char_moment_two

/-- K3: a constant function of the link (degenerate instance (iii) of the stake). -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {e : Link4D N} (hN : 2 ≤ N e.2) (β c : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦ (fun _ ↦ c) (U e)) =
      ∫ _g : SU2Group, c ∂(probHaar SU2Group) :=
  ymExpect4D_link_eq_haar SU2Group (shiftSite4D_ne_self e.1 hN)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) β
    continuous_const

/-- K4: the pointwise inequality is an equality at `0`. -/
example : (2 : ℝ) + 0 ^ 2 ≤ Real.exp 0 + Real.exp (-0) := two_add_sq_le_exp_add_exp_neg 0

/-- K5: on a direction of side `1` the hypothesis fails: in `ZMod 1`, `1 = 0`, and the two
    endpoints of a link coincide. -/
example : (1 : ZMod 1) = 0 := by decide

/-- K6: on a direction of side `2`, `1 ≠ 0`. -/
example : (1 : ZMod 2) ≠ 0 := zmod_one_ne_zero (le_refl 2)
