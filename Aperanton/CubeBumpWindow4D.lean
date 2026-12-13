/-
  Aperanton/CubeBumpWindow4D.lean -- THE WINDOW OF THE CUBE BUMP ON THE LATTICE, AND TWO NUMBERS
  THAT DO NOT DEPEND ON THE BOX: THE CELL INTEGRALS OF THE BUMP VANISH OUTSIDE A WINDOW OF CELLS
  AROUND THE CELL OF THE CENTRE; THE TOTAL WEIGHT OF A LAYER OF THE PROFILE IS THE PRODUCT OF
  THREE INTEGRALS ON EVERY BOX; THE FACTOR AT THE CENTRE IS AT LEAST THE INTEGRAL OVER ONE CELL
  OF THE LINE.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 88.2 (staked before this module, commit 1f43e5872a).  The walk of 88.1 found that the
  chain of section 77 for the record's 5.1 (ii) used these and stated none.  Seat iii-6f,
  2026-11-19.

   BW1  `exists_of_bumpCell_ne_zero`: a non-zero cell integral has a point of the bump's support
        in its residue class.
   BW2  `abs_floor_sub_floor_le`: for `0 < a` and `|t - c| < r`, the floors of `t / a` and
        `c / a` differ by at most `⌈r / a⌉₊`.  `circNear_of_bumpCell_ne_zero`.
   BW3  `spaceNear_of_bumpProfile_ne_zero`: the profile vanishes outside the cells within
        `⌈r / a⌉₊` of the cell of the centre, along the axes of space.
   BW4  `bumpCell_window`, `bumpCell_window_nat`: the window of the cell integrals of one axis.
   BW5  `sum_layerWeight_bumpProfile`: the total weight of a layer of the profile.
   BW6  `bumpCell_zero_le`, `bumpCell_center_pos_uniform`: the factor at the centre, from below,
        by a number that does not depend on the box.

  WHAT IS NOT PROVED.  Anything about the measure: every statement here is about the test
  function.  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is
  not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LayerReading4D
import Aperanton.SpaceFarSum4D
import Aperanton.PlaquetteSliceCumulant4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.CubeBumpWindow4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.CubeBumpLayerForm4D Aperanton.LayerReading4D
open Aperanton.PlaquetteSliceCumulant4D Aperanton.SpaceFarSum4D

noncomputable section

/-! ## Part 1. The window of one axis -/

/-- **BW1.**  A non-zero cell integral has a point of the support of the bump in its residue
class. -/
theorem exists_of_bumpCell_ne_zero (n : ℕ) (a r : ℝ) (hr : 0 < r) (c : ℝ) (j : ZMod n)
    (hne : bumpCell n a r hr c j ≠ 0) :
    ∃ t : ℝ, |t - c| < r ∧ ((⌊t / a⌋ : ℤ) : ZMod n) = j := by
  by_contra hcon
  apply hne
  have hzero : ∀ t : ℝ, (bump1DRad r hr (t - c) : ℝ) *
      (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0) = 0 := by
    intro t
    by_cases ht : |t - c| < r
    · have hj : ¬ ((⌊t / a⌋ : ℤ) : ZMod n) = j := fun h ↦ hcon ⟨t, ht, h⟩
      simp [hj]
    · have hd : (bump1DRad r hr).rOut ≤ dist (t - c) 0 := by
        rw [Real.dist_eq, sub_zero]
        exact not_lt.mp ht
      rw [(bump1DRad r hr).zero_of_le_dist hd, zero_mul]
  have hfun : (fun t : ℝ ↦ (bump1DRad r hr (t - c) : ℝ) *
      (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0)) = fun _ ↦ (0 : ℝ) :=
    funext hzero
  show ∫ t : ℝ, (bump1DRad r hr (t - c) : ℝ) *
      (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0) = 0
  rw [hfun]
  exact integral_zero ℝ ℝ

/-- **BW2.**  Two points closer than `r` fall in cells at most `⌈r / a⌉₊` apart. -/
theorem abs_floor_sub_floor_le {a r c t : ℝ} (ha : 0 < a) (ht : |t - c| < r) :
    |⌊t / a⌋ - ⌊c / a⌋| ≤ ((⌈r / a⌉₊ : ℕ) : ℤ) := by
  have h1 := abs_lt.mp ht
  have hX1 : (⌊t / a⌋ : ℝ) ≤ t / a := Int.floor_le _
  have hX2 : t / a < (⌊t / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hY1 : (⌊c / a⌋ : ℝ) ≤ c / a := Int.floor_le _
  have hY2 : c / a < (⌊c / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hd1 : t / a - c / a < r / a := by
    rw [← sub_div]
    exact div_lt_div_of_pos_right h1.2 ha
  have hd2 : -(r / a) < t / a - c / a := by
    rw [← sub_div, ← neg_div]
    exact div_lt_div_of_pos_right h1.1 ha
  have hceil : r / a ≤ ((⌈r / a⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  rw [abs_le]
  constructor
  · have hR : -((⌈r / a⌉₊ : ℕ) : ℝ) - 1 < (⌊t / a⌋ : ℝ) - (⌊c / a⌋ : ℝ) := by linarith
    have hZ : -((⌈r / a⌉₊ : ℕ) : ℤ) - 1 < ⌊t / a⌋ - ⌊c / a⌋ := by exact_mod_cast hR
    omega
  · have hR : (⌊t / a⌋ : ℝ) - (⌊c / a⌋ : ℝ) < ((⌈r / a⌉₊ : ℕ) : ℝ) + 1 := by linarith
    have hZ : ⌊t / a⌋ - ⌊c / a⌋ < ((⌈r / a⌉₊ : ℕ) : ℤ) + 1 := by exact_mod_cast hR
    omega

/-- BW1 and BW2: a non-zero cell integral sits within `⌈r / a⌉₊` of the cell of the centre. -/
theorem circNear_of_bumpCell_ne_zero (n : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) (hr : 0 < r)
    (c : ℝ) (j : ZMod n) (hne : bumpCell n a r hr c j ≠ 0) :
    circNear ⌈r / a⌉₊ (((⌊c / a⌋ : ℤ) : ZMod n)) j := by
  obtain ⟨t, ht, htj⟩ := exists_of_bumpCell_ne_zero n a r hr c j hne
  refine ⟨⌊t / a⌋ - ⌊c / a⌋, abs_floor_sub_floor_le ha ht, ?_⟩
  rw [← htj, Int.cast_sub]
  ring

/-- **BW4. THE WINDOW OF ONE AXIS.** -/
theorem bumpCell_window (n : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) (hr : 0 < r) (c : ℝ)
    (j : ZMod n) (hne : bumpCell n a r hr c j ≠ 0) :
    ∃ k : ℤ, ⌊(c - r) / a⌋ ≤ k ∧ k ≤ ⌊(c + r) / a⌋ ∧ j = ((k : ℤ) : ZMod n) := by
  obtain ⟨t, ht, htj⟩ := exists_of_bumpCell_ne_zero n a r hr c j hne
  have h1 := abs_lt.mp ht
  refine ⟨⌊t / a⌋, Int.floor_mono ?_, Int.floor_mono ?_, htj.symm⟩
  · exact div_le_div_of_nonneg_right (by linarith) ha.le
  · exact div_le_div_of_nonneg_right (by linarith) ha.le

/-- **BW4, for a window inside `[0, m)`.** -/
theorem bumpCell_window_nat (n : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) (hr : 0 < r) (c : ℝ)
    {m : ℕ} (hlo : 0 ≤ ⌊(c - r) / a⌋) (hhi : ⌊(c + r) / a⌋ < (m : ℤ)) (j : ZMod n)
    (hne : bumpCell n a r hr c j ≠ 0) :
    ∃ k : ℕ, k < m ∧ j = ((k : ℕ) : ZMod n) := by
  obtain ⟨k, hk1, hk2, hj⟩ := bumpCell_window n ha r hr c j hne
  have hk0 : (0 : ℤ) ≤ k := le_trans hlo hk1
  refine ⟨k.toNat, by omega, ?_⟩
  rw [hj, ZMod.natCast_toNat n hk0]

/-- **BW3. THE PROFILE VANISHES OUTSIDE THE CELLS NEAR THE CELL OF THE CENTRE.** -/
theorem spaceNear_of_bumpProfile_ne_zero (N : Fin 4 → ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (hr : 0 < r) (c : Spacetime4) (σ : Site4D N) (hne : bumpProfile N a r hr c σ ≠ 0) :
    spaceNear ⌈r / a⌉₊ (cellSite N a c) σ := by
  intro i
  have hi : bumpCell (N i.succ) a r hr (c i.succ) (σ i.succ) ≠ 0 := by
    intro h0
    apply hne
    unfold bumpProfile
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  exact circNear_of_bumpCell_ne_zero (N i.succ) ha r hr (c i.succ) (σ i.succ) hi

/-! ## Part 2. Two numbers that do not depend on the box -/

/-- **BW5. THE TOTAL WEIGHT OF A LAYER OF THE PROFILE** is the product of the three integrals of
the one-dimensional bump, on every box and at every time. -/
theorem sum_layerWeight_bumpProfile (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a r : ℝ)
    (hr : 0 < r) (c : Spacetime4) (t : ZMod (N 0)) :
    ∑ σ : Site4D N, layerWeight (bumpProfile N a r hr c) t σ =
      ∏ i : Fin 3, ∫ u : ℝ, bump1DRad r hr (u - c i.succ) := by
  calc ∑ σ : Site4D N, layerWeight (bumpProfile N a r hr c) t σ
      = ∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ σ 0 = t), bumpProfile N a r hr c σ := by
        rw [Finset.sum_filter]
        rfl
    _ = ∑ x : {σ : Site4D N // σ 0 = t}, bumpProfile N a r hr c x.1 :=
        Finset.sum_subtype _ (fun σ ↦ by simp) _
    _ = ∑ y : ((i : Fin 3) → ZMod (N i.succ)),
          bumpProfile N a r hr c ((sliceSiteEquiv t).symm y).1 :=
        (Equiv.sum_comp (sliceSiteEquiv t).symm
          (fun x : {σ : Site4D N // σ 0 = t} ↦ bumpProfile N a r hr c x.1)).symm
    _ = ∑ y : ((i : Fin 3) → ZMod (N i.succ)),
          ∏ i : Fin 3, bumpCell (N i.succ) a r hr (c i.succ) (y i) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        unfold bumpProfile
        rfl
    _ = ∏ i : Fin 3, ∑ j : ZMod (N i.succ), bumpCell (N i.succ) a r hr (c i.succ) j :=
        (Fintype.prod_sum (fun (i : Fin 3) (j : ZMod (N i.succ)) ↦
          bumpCell (N i.succ) a r hr (c i.succ) j)).symm
    _ = ∏ i : Fin 3, ∫ u : ℝ, bump1DRad r hr (u - c i.succ) :=
        Finset.prod_congr rfl fun i _ ↦ sum_bumpCell (N i.succ) a r hr (c i.succ)

/-- **BW6 (the comparison).**  The integral of the bump over ONE cell of the line is at most its
integral over the residue class of that cell on a circle. -/
theorem bumpCell_zero_le (n : ℕ) (a r : ℝ) (hr : 0 < r) (c : ℝ) (j : ℤ) :
    bumpCell 0 a r hr c ((j : ℤ) : ZMod 0) ≤ bumpCell n a r hr c ((j : ℤ) : ZMod n) := by
  unfold bumpCell
  refine integral_mono (integrable_bumpCell 0 a r hr c _) (integrable_bumpCell n a r hr c _)
    fun t ↦ ?_
  show (bump1DRad r hr (t - c) : ℝ) *
        (if ((⌊t / a⌋ : ℤ) : ZMod 0) = ((j : ℤ) : ZMod 0) then (1 : ℝ) else 0) ≤
      (bump1DRad r hr (t - c) : ℝ) *
        (if ((⌊t / a⌋ : ℤ) : ZMod n) = ((j : ℤ) : ZMod n) then (1 : ℝ) else 0)
  refine mul_le_mul_of_nonneg_left ?_ (bump1DRad r hr).nonneg
  by_cases h0 : ((⌊t / a⌋ : ℤ) : ZMod 0) = ((j : ℤ) : ZMod 0)
  · have hj : ⌊t / a⌋ = j := by
      have h1 := (ZMod.intCast_eq_intCast_iff ⌊t / a⌋ j 0).mp h0
      simpa [Int.modEq_zero_iff] using h1
    rw [hj]
    simp
  · have hz : (if ((⌊t / a⌋ : ℤ) : ZMod 0) = ((j : ℤ) : ZMod 0) then (1 : ℝ) else 0) = 0 := by
      simp [h0]
    rw [hz]
    split_ifs
    · exact zero_le_one
    · exact le_refl 0

/-- **BW6. THE FACTOR AT THE CENTRE, FROM BELOW, FREE OF THE BOX.**  The integral of the bump
over the cell of the line that holds the centre is positive (LR7 on the box of sides `0`, where no
two cells are identified), and it is at most the cell integral at the centre on every circle. -/
theorem bumpCell_center_pos_uniform (n : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) (hr : 0 < r)
    (c : Spacetime4) :
    0 < bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ∧
      bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ≤
        bumpCell n a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod n) :=
  ⟨(bumpCell_center_pos (fun _ : Fin 4 ↦ 0) ha r hr c).1,
    bumpCell_zero_le n a r hr (c 0) ⌊c 0 / a⌋⟩

end

end Aperanton.CubeBumpWindow4D

#print axioms Aperanton.CubeBumpWindow4D.exists_of_bumpCell_ne_zero
#print axioms Aperanton.CubeBumpWindow4D.abs_floor_sub_floor_le
#print axioms Aperanton.CubeBumpWindow4D.bumpCell_window_nat
#print axioms Aperanton.CubeBumpWindow4D.spaceNear_of_bumpProfile_ne_zero
#print axioms Aperanton.CubeBumpWindow4D.sum_layerWeight_bumpProfile
#print axioms Aperanton.CubeBumpWindow4D.bumpCell_zero_le
#print axioms Aperanton.CubeBumpWindow4D.bumpCell_center_pos_uniform
