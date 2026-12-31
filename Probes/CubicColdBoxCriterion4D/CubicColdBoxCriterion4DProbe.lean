/- Probe of CubicColdBoxCriterion4D (slope page 146.4): four known answers that can fail, and
   the axioms. -/
import Aperanton.CubicColdBoxCriterion4D

set_option linter.style.header false
set_option autoImplicit false

open SwapDefectSpine (Box bump boxDefect box4)
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.CubicColdBoxCriterion4D

/-- `K1`, the box function `g s = s 0 + 2 s 1 + 3 s 2 + 4 s 3`. -/
noncomputable def gLin (s : Box 4) : ℝ :=
  (s 0 : ℝ) + 2 * (s 1 : ℝ) + 3 * (s 2 : ℝ) + 4 * (s 3 : ℝ)

/-- `K1`: the cubic side of the identity is `-10` on `gLin`, by evaluation alone. -/
theorem k1_cubic : 16 * gLin (box4 0 0 0 0) - gLin (box4 1 1 1 1) = -10 := by
  norm_num [gLin, box4]

/-- `K1`: the four box defects of the staircase on `gLin` are `-1, -1, 0, 2`, by evaluation
    alone. -/
theorem k1_defects :
    boxDefect gLin 0 (box4 0 0 0 0) = -1 ∧ boxDefect gLin 1 (box4 1 0 0 0) = -1 ∧
      boxDefect gLin 2 (box4 1 1 0 0) = 0 ∧ boxDefect gLin 3 (box4 1 1 1 0) = 2 := by
  unfold boxDefect
  rw [bump_box4_step0, bump_box4_step1, bump_box4_step2, bump_box4_step3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [gLin, box4]

/-- `K1`: the weighted sum of the four evaluated defects is `-10` as well. -/
theorem k1_sum :
    8 * boxDefect gLin 0 (box4 0 0 0 0) + 4 * boxDefect gLin 1 (box4 1 0 0 0) +
      2 * boxDefect gLin 2 (box4 1 1 0 0) + boxDefect gLin 3 (box4 1 1 1 0) = -10 := by
  obtain ⟨h0, h1, h2, h3⟩ := k1_defects
  rw [h0, h1, h2, h3]
  norm_num

/-- `K1`: the module's identity on `gLin`; with `k1_cubic` and `k1_sum` both of its sides are
    `-10`. -/
theorem k1_identity :
    16 * gLin (box4 0 0 0 0) - gLin (box4 1 1 1 1) =
      8 * boxDefect gLin 0 (box4 0 0 0 0) + 4 * boxDefect gLin 1 (box4 1 0 0 0) +
        2 * boxDefect gLin 2 (box4 1 1 0 0) + boxDefect gLin 3 (box4 1 1 1 0) :=
  cubic_eq_sum_boxDefect gLin

/-- `K2`: on the constant function `1` every box defect is `1`. -/
theorem k2_defect (i : Fin 4) (s : Box 4) : boxDefect (fun _ : Box 4 ↦ (1 : ℝ)) i s = 1 := by
  unfold boxDefect
  norm_num

/-- `K2`: the module's bound on the constant function `1` reads `1 ≤ 16 * 1 - 1`. -/
theorem k2_bound :
    boxDefect (fun _ : Box 4 ↦ (1 : ℝ)) 3 (box4 1 1 1 0) ≤ 16 * (1 : ℝ) - 1 :=
  boxDefect_le_cubic (fun _ ↦ (1 : ℝ)) (fun i s ↦ by rw [k2_defect i s]; norm_num)

/-- `K2`: the two sides of that bound are `1` and `15`: the bound is not an identity. -/
theorem k2_values :
    boxDefect (fun _ : Box 4 ↦ (1 : ℝ)) 3 (box4 1 1 1 0) = 1 ∧ (16 : ℝ) * 1 - 1 = 15 ∧
      (15 : ℝ) ≠ 1 :=
  ⟨k2_defect 3 _, by norm_num, by norm_num⟩

/-- `K3`: THE BOUND on `SU(2)` with its fundamental representation. -/
theorem k3_bound {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      cubicDefect SU2Group su2FundRep β N :=
  swapDefect4D_le_cubicDefect SU2Group su2FundRep hβ hN

/-- `K3`: the kernel's defect of `SU(2)` is the last box defect of the staircase. -/
theorem k3_identification {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N =
      boxDefect (logZBox SU2Group su2FundRep β N) 3 (box4 1 1 1 0) :=
  swapDefect4D_eq_boxDefect_logZBox SU2Group su2FundRep hβ N

/-- `K4`: the criterion in cubes on `SU(2)`; its hypothesis stays a hypothesis. -/
theorem k4_criterion (h : UnboundedCold (cubicDefect SU2Group su2FundRep)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  unboundedCold_of_cubicDefect SU2Group su2FundRep h

#print axioms k1_cubic
#print axioms k1_defects
#print axioms k1_sum
#print axioms k1_identity
#print axioms k2_defect
#print axioms k2_bound
#print axioms k2_values
#print axioms k3_bound
#print axioms k3_identification
#print axioms k4_criterion
