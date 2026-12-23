import Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D

/- KNOWN ANSWERS. -/

/-- The chain `f k = k` with steps `1`: the two ends of three levels are at distance at most
    the sum of three ones. -/
theorem probe_chain_three_steps :
    |((3 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| ≤ ∑ _j ∈ Finset.range 3, (1 : ℝ) :=
  abs_sub_le_sum_range_of_abs_step_le (α := Unit) (fun k _ ↦ (k : ℝ)) (fun _ ↦ 1) 3
    (fun j _ _ ↦ by simp) ()

/-- At `SU(2)`: the conditional mean of the zero function over any link set, from its two
    exponential moments at `a = 1` and `ε = 0`, is `0` in absolute value. -/
theorem probe_su2_mean_zero_of_signed_moments {s : SU2Group → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → SU2Group)
    (ω : TrajLink4D Nc r → SU2Group) :
    |trajCondExpect SU2Group s aSeq β Nc r P (fun _ ↦ (0 : ℝ)) V ω| ≤ 0 :=
  abs_trajCondExpect_le_of_signed_exp_le SU2Group hs aSeq β Nc r P V
    (Ψ := fun _ ↦ (0 : ℝ)) continuous_const (a := 1) (ε := 0) one_pos ω
    (trajCondExpect_const SU2Group hs aSeq β Nc r P V ω (Real.exp (1 * (0 : ℝ)))).le
    ((trajCondExpect_const SU2Group hs aSeq β Nc r P V ω (Real.exp (-1 * (0 : ℝ)))).trans_le
      (le_of_eq (by norm_num)))

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms abs_sub_le_sum_range_of_abs_step_le
#print axioms pyrCondExpect_congr_off_pyrLinkPred
#print axioms exists_pyrCondExpect_levels_iff_uniform_bound
#print axioms walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_bound
#print axioms walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_inv16_pow
#print axioms trajCondExpect_const_mul
#print axioms trajCondExpect_add
#print axioms abs_trajCondExpect_le_of_abs_le
#print axioms trajCondExpect_le_of_exp_le
#print axioms abs_trajCondExpect_le_of_signed_exp_le
#print axioms abs_trajCondExpect_sum_le_of_nested_signed_exp_le
#print axioms walshRungTermsUVWindow_condMean_bound_at_every_exterior
#print axioms probe_chain_three_steps
#print axioms probe_su2_mean_zero_of_signed_moments
