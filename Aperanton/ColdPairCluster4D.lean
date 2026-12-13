/-
  Aperanton/ColdPairCluster4D.lean -- UNDER ONE COLD BOX, ON THE CUBIC TORUS OF SIDE `2^(k+1) N₀`:
  THE REFLECTED PAIR OF ONE WINDOW FUNCTION, ITS REFLECTED VARIANCE AT A HEIGHT, AND THE
  CAUCHY–SCHWARZ BOUND FOR TWO WINDOW FUNCTIONS AT TWO HEIGHTS; THE CUBE FIELD AND THE TWO KINDS OF
  PLAQUETTE AS MEMBERS.

  The page: DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md,
  section 15.2 (staked before this module, commit 63161e95ed), rows CP1 to CP6; the desk proof it
  types is that page's section 13.3, Steps 1 to 3.

  A window function is an `F` with `IsWinPoly G R β 1 1 C F` that is continuous: a polynomial of
  the plaquette variables of the slices `1`, `2` and of the layer between them.

  Part 1.  CP1 `winPoly_refl_pair_abs_le`: `|⟨(F∘θ) (F∘shift_j)⟩ - ⟨F⟩²| ≤ C² (r^(j/N₀) + 12 r^(2^k))`
             for `j + 4 ≤ M`, `r = 17/20`.
           CP2 `winPoly_refl_var_at_le`: the reflected variance of `F` read `a` steps up is at most
             `C² (r^(2a/N₀) + 12 r^(2^k))` for `2a + 4 ≤ M`; `winPoly_refl_var_at_le_const`: at
             most `C²` for every `a`.
  Part 2.  CP3 `cold_pair_cov_sq_le`, CP4 `cold_pair_cov_sq_le_one`: two window functions read
             `a` and `b` steps up that do not read the negative half.
  Part 3.  CP5: the supports of the plaquette of space and of the plaquette with a time side
             (`plaqSpace_posHalf`, `plaqTime_posHalf`); the three members of the window with their
             supports after a shift (`cube_shift_posHalf`, `slicePlaq_shift_posHalf`,
             `layerPlaq_shift_posHalf`).
  Part 4.  CP6: the bounds for a cube against a plaquette of either kind.

  It composes `SlabPolynomialAlgebra4D.coldCube_winPoly_variance_cluster` and `ymExpect4D_pair_at`
  with `SiteReflectionSchwarz4D`.  The cluster inequality asks that one of the two gaps round the
  time circle hold a whole cold box, so it stops one step short of the antipodal layer for two
  objects of two slices each; CP4 is the form that covers it.

  THE HYPOTHESIS.  Every statement of Parts 1, 2 and 4 takes ONE COLD BOX,
  `swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80`, the hypothesis of the cluster inequality it
  composes.  No statement proves a cold box at any coupling.  No gap and no limit is a hypothesis.

  What is NOT in this module.  The other axes; the count of the plaquettes at a distance and the
  sum (Steps 4 and 5 of the page's 13.3).  The floor of the lattice variance.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SiteReflectionSchwarz4D
import Aperanton.CubeFieldWindow4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.ColdPairCluster4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.PlaquetteSliceCumulant4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.CubeFieldWindow4D Aperanton.SiteReflectionSchwarz4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. One window function -/

/-- **CP1. THE REFLECTED PAIR OF A WINDOW FUNCTION AT THE SHIFT `j`.** -/
theorem winPoly_refl_pair_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {C : ℝ}
    {F : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : IsWinPoly G R β 1 1 C F) (hFc : Continuous F) (j : ℕ) (hj : j + 4 ≤ M) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (reflLinkConfig0 U) * F (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2| ≤
      C ^ 2 * ((17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k)) := by
  have hL : 2 * (1 + 1) + (2 * 0 + 1) + j + (2 * M - 5 - j) = 2 * M := by omega
  have hg' : M ≤ (2 * M - 5 - j) + 1 := by omega
  have hcl := coldCube_winPoly_variance_cluster G R hβ hN₀ hcold k M hM (k₀' := 0) (w := 1)
    hF j (2 * M - 5 - j) hL hg'
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hwL : 1 + 1 ≤ 2 * M := by omega
  have hFθ : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      F (reflLinkConfig0 U)) := hFc.comp (continuous_reflLinkConfig0 G)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hF.abs_le hβ hwL (fun _ ↦ 1))
  have hprod : ∀ U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      |F (reflLinkConfig0 U) * F U| ≤ C ^ 2 := by
    intro U
    rw [abs_mul, sq]
    exact mul_le_mul (hF.abs_le hβ hwL _) (hF.abs_le hβ hwL _) (abs_nonneg _) hC0
  have hpair0 : ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
      (fun U ↦ F (reflLinkConfig0 U) * F U) ≤ C ^ 2 :=
    (le_abs_self _).trans (abs_ymExpect4D_le G hs β _ (hFθ.mul hFc) hprod)
  have hsq : 0 ≤ ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2 :=
    sq_nonneg _
  have hmax : max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
        (fun U ↦ F (reflLinkConfig0 U) * F U) -
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2) 0 ≤ C ^ 2 :=
    max_le (by linarith) (sq_nonneg C)
  have hr : (0 : ℝ) ≤ (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h1 := mul_le_mul_of_nonneg_left hmax hr
  refine hcl.trans ?_
  linarith

/-- **CP2. THE REFLECTED VARIANCE OF A WINDOW FUNCTION READ `a` STEPS UP**, in the range of the
cluster inequality. -/
theorem winPoly_refl_var_at_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {C : ℝ}
    {F : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : IsWinPoly G R β 1 1 C F) (hFc : Continuous F) (a : ℕ) (ha : 2 * a + 4 ≤ M) :
    ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * F (shift0Conf (a : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (shift0Conf (a : ℤ) U)) ^ 2 ≤
      C ^ 2 * ((17 / 20 : ℝ) ^ (((2 * a : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k)) := by
  have hpair := ymExpect4D_pair_at G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F a 0
  rw [Nat.add_zero] at hpair
  have hfun : (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
        F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) *
          F (shift0Conf (a : ℤ) (shift0Conf ((0 : ℕ) : ℤ) U))) =
      fun U ↦ F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * F (shift0Conf (a : ℤ) U) := by
    funext U
    rw [Nat.cast_zero, shift0Conf_zero]
  rw [hfun] at hpair
  have hmean := ymExpect4D_shift0Conf G (charPlaq G R) β
    (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (a : ℤ) F
  rw [hpair, hmean]
  exact (abs_le.mp (winPoly_refl_pair_abs_le R hβ hN₀ hcold k M hM hF hFc (2 * a) (by omega))).2

/-- The reflected variance of a window function read `a` steps up is at most `C²`, with no
condition on `a` and no cold box. -/
theorem winPoly_refl_var_at_le_const {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) [NeZero M] {C : ℝ}
    {F : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : IsWinPoly G R β 1 1 C F) (hFc : Continuous F) (a : ℕ) :
    ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * F (shift0Conf (a : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (shift0Conf (a : ℤ) U)) ^ 2 ≤ C ^ 2 := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hwL : 1 + 1 ≤ 2 * M := by omega
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hF.abs_le hβ hwL (fun _ ↦ 1))
  have hc1 : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      F (shift0Conf (a : ℤ) (reflLinkConfig0 U))) :=
    hFc.comp ((continuous_shift0Conf G _).comp (continuous_reflLinkConfig0 G))
  have hc2 : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      F (shift0Conf (a : ℤ) U)) := hFc.comp (continuous_shift0Conf G _)
  have hprod : ∀ U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      |F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * F (shift0Conf (a : ℤ) U)| ≤ C ^ 2 := by
    intro U
    rw [abs_mul, sq]
    exact mul_le_mul (hF.abs_le hβ hwL _) (hF.abs_le hβ hwL _) (abs_nonneg _) hC0
  have h1 : ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
      (fun U ↦ F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * F (shift0Conf (a : ℤ) U)) ≤ C ^ 2 :=
    (le_abs_self _).trans (abs_ymExpect4D_le G hs β _ (hc1.mul hc2) hprod)
  have h2 : 0 ≤ ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
      (fun U ↦ F (shift0Conf (a : ℤ) U)) ^ 2 := sq_nonneg _
  linarith

/-! ## Part 2. Two window functions at two heights -/

/-- **CP3. THE CAUCHY–SCHWARZ BOUND FOR TWO WINDOW FUNCTIONS AT THE HEIGHTS `a` AND `b`**, both in
the range of the cluster inequality: the mirror of the first against the second. -/
theorem cold_pair_cov_sq_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {CF CH : ℝ}
    {F H : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : IsWinPoly G R β 1 1 CF F) (hFc : Continuous F)
    (hH : IsWinPoly G R β 1 1 CH H) (hHc : Continuous H)
    (a b : ℕ) (ha : 2 * a + 4 ≤ M) (hb : 2 * b + 4 ≤ M)
    (hF_supp : ∀ U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)), ¬ isNegHalfLink M e → U e = V e) →
        F (shift0Conf (a : ℤ) U) = F (shift0Conf (a : ℤ) V))
    (hH_supp : ∀ U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)), ¬ isNegHalfLink M e → U e = V e) →
        H (shift0Conf (b : ℤ) U) = H (shift0Conf (b : ℤ) V)) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * H (shift0Conf (b : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦ F (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦ H (shift0Conf (b : ℤ) U))) ^ 2 ≤
      (CF ^ 2 * ((17 / 20 : ℝ) ^ (((2 * a : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) *
        (CH ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hcF : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      F (shift0Conf (a : ℤ) U)) := hFc.comp (continuous_shift0Conf G _)
  have hcH : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      H (shift0Conf (b : ℤ) U)) := hHc.comp (continuous_shift0Conf G _)
  have hrs := site_refl_cov_sq_le (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M)
    (F := fun U ↦ F (shift0Conf (a : ℤ) U)) (H := fun U ↦ H (shift0Conf (b : ℤ) U))
    rfl hMpos (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β
    hcF hcH hF_supp hH_supp
  have hA := winPoly_refl_var_at_le R hβ hN₀ hcold k M hM hF hFc a ha
  have hB := winPoly_refl_var_at_le R hβ hN₀ hcold k M hM hH hHc b hb
  have hA0 := site_refl_var_nonneg (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M)
    (F := fun U ↦ F (shift0Conf (a : ℤ) U))
    rfl hMpos (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β hcF hF_supp
  have hB0 := site_refl_var_nonneg (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M)
    (F := fun U ↦ H (shift0Conf (b : ℤ) U))
    rfl hMpos (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β hcH hH_supp
  exact hrs.trans (mul_le_mul hA hB hB0 (hA0.trans hA))

/-- **CP4. THE ONE-SIDED FORM**: the range of the cluster inequality is asked of the second height
only, and the first function enters by its supremum.  It covers the antipodal layer. -/
theorem cold_pair_cov_sq_le_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {CF CH : ℝ}
    {F H : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : IsWinPoly G R β 1 1 CF F) (hFc : Continuous F)
    (hH : IsWinPoly G R β 1 1 CH H) (hHc : Continuous H)
    (a b : ℕ) (hb : 2 * b + 4 ≤ M)
    (hF_supp : ∀ U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)), ¬ isNegHalfLink M e → U e = V e) →
        F (shift0Conf (a : ℤ) U) = F (shift0Conf (a : ℤ) V))
    (hH_supp : ∀ U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)), ¬ isNegHalfLink M e → U e = V e) →
        H (shift0Conf (b : ℤ) U) = H (shift0Conf (b : ℤ) V)) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F (shift0Conf (a : ℤ) (reflLinkConfig0 U)) * H (shift0Conf (b : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦ F (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦ H (shift0Conf (b : ℤ) U))) ^ 2 ≤
      CF ^ 2 *
        (CH ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hcF : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      F (shift0Conf (a : ℤ) U)) := hFc.comp (continuous_shift0Conf G _)
  have hcH : Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
      H (shift0Conf (b : ℤ) U)) := hHc.comp (continuous_shift0Conf G _)
  have hrs := site_refl_cov_sq_le (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M)
    (F := fun U ↦ F (shift0Conf (a : ℤ) U)) (H := fun U ↦ H (shift0Conf (b : ℤ) U))
    rfl hMpos (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β
    hcF hcH hF_supp hH_supp
  have hA := winPoly_refl_var_at_le_const R hβ M hF hFc a
  have hB := winPoly_refl_var_at_le R hβ hN₀ hcold k M hM hH hHc b hb
  have hB0 := site_refl_var_nonneg (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M)
    (F := fun U ↦ H (shift0Conf (b : ℤ) U))
    rfl hMpos (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β hcH hH_supp
  exact hrs.trans (mul_le_mul hA hB hB0 (sq_nonneg CF))

/-! ## Part 3. The supports of the members of the window -/

section Supports

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **CP5a.** The character of a plaquette of space based at a site of time `m`, `0 ≤ m ≤ n`, does
not read the negative half. -/
theorem plaqSpace_posHalf (s : G → ℝ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {y : Site4D N}
    {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j) {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ n)
    (hy : y 0 = ((m : ℤ) : ZMod (N 0))) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    s (plaquetteHolonomy4D U ((y, ⟨(i, j), hij⟩) : Plaquette4D N)) =
      s (plaquetteHolonomy4D V ((y, ⟨(i, j), hij⟩) : Plaquette4D N)) := by
  refine Aperanton.OneStep4D.dependsOn_hol (R := fun e : Link4D N ↦ ¬ isNegHalfLink n e)
    (fun ℓ hℓ ↦ ?_) s U V hUV
  obtain ⟨h1, h2⟩ := Aperanton.OneStep4D.cap_link hi hij hℓ
  exact not_isNegHalfLink_of_time hN0 hn hm0 hmn (h1.trans hy) (fun h ↦ absurd h h2)

/-- **CP5b.** The character of a plaquette with a time side based at a site of time `m`,
`0 ≤ m < n`, does not read the negative half. -/
theorem plaqTime_posHalf (s : G → ℝ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {y : Site4D N}
    {j : Fin 4} (h0j : (0 : Fin 4) < j) {m : ℤ} (hm0 : 0 ≤ m) (hmn : m < n)
    (hy : y 0 = ((m : ℤ) : ZMod (N 0))) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    s (plaquetteHolonomy4D U ((y, ⟨(0, j), h0j⟩) : Plaquette4D N)) =
      s (plaquetteHolonomy4D V ((y, ⟨(0, j), h0j⟩) : Plaquette4D N)) := by
  have hj0 : j ≠ 0 := h0j.ne'
  have hmn' : m + 1 ≤ (n : ℤ) := by omega
  refine Aperanton.OneStep4D.dependsOn_hol (R := fun e : Link4D N ↦ ¬ isNegHalfLink n e)
    (fun ℓ hℓ ↦ ?_) s U V hUV
  rcases hℓ with h | h | h | h
  · subst h
    exact not_isNegHalfLink_of_time hN0 hn hm0 hmn.le hy (fun _ ↦ hmn)
  · subst h
    have ht : shiftSite4D y 0 0 = ((m + 1 : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_self, hy, Int.cast_add, Int.cast_one]
    exact not_isNegHalfLink_of_time hN0 hn (m := m + 1) (by linarith) hmn' ht
      (fun h ↦ absurd h hj0)
  · subst h
    have ht : shiftSite4D y j 0 = ((m : ℤ) : ZMod (N 0)) := by
      rw [Aperanton.OneStep4D.shift_apply_ne y (Ne.symm hj0), hy]
    exact not_isNegHalfLink_of_time hN0 hn hm0 hmn.le ht (fun _ ↦ hmn)
  · subst h
    exact not_isNegHalfLink_of_time hN0 hn hm0 hmn.le hy (fun h ↦ absurd h hj0)

end Supports

/-- The time of a site of the slice `t` moved `a` steps up. -/
private lemma time_shift_cons (M : ℕ) (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (t a : ℕ) :
    shift0Site (a : ℤ) (consSite4D ((t : ℕ) : ZMod (2 * M)) x) 0 =
      (((t + a : ℕ) : ℤ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) := by
  show ((t : ℕ) : ZMod (2 * M)) + (((a : ℕ) : ℤ) : ZMod (2 * M)) =
    (((t + a : ℕ) : ℤ) : ZMod (2 * M))
  rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_add]

/-- **CP5c.** The cube field at the cell `(1, x)` read `a` steps up does not read the negative
half when `1 + a < M`. -/
theorem cube_shift_posHalf {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (a : ℕ) (ha : 1 + a < M)
    (U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
    (hUV : ∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
      ¬ isNegHalfLink M e → U e = V e) :
    plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
        (shift0Conf (a : ℤ) U) =
      plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
        (shift0Conf (a : ℤ) V) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [← plaqCubeCellField_shift0, ← plaqCubeCellField_shift0]
  exact plaqCubeCellField_posHalf (charPlaq G R)
    (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M) rfl hMpos
    (k := ((1 + 0 + a : ℕ) : ℤ)) (Int.natCast_nonneg _)
    (by exact_mod_cast (show 1 + 0 + a < M by omega))
    (time_shift_cons M x (1 + 0) a) U V hUV

/-- **CP5d.** The character of a plaquette of the slice `1` read `a` steps up does not read the
negative half when `1 + a ≤ M`. -/
theorem slicePlaq_shift_posHalf {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (q : Plaquette3D (fun _ : Fin 3 ↦ 2 * M)) (a : ℕ) (ha : 1 + a ≤ M)
    (U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
    (hUV : ∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
      ¬ isNegHalfLink M e → U e = V e) :
    charPlaq G R (plaquetteHolonomy4D (shift0Conf (a : ℤ) U)
        (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
          (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))) =
      charPlaq G R (plaquetteHolonomy4D (shift0Conf (a : ℤ) V)
        (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
          (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases q with ⟨x', ⟨⟨i', j'⟩, hij'⟩⟩
  rw [plaquetteHolonomy4D_shift0Conf, plaquetteHolonomy4D_shift0Conf]
  exact plaqSpace_posHalf (charPlaq G R)
    (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M) rfl hMpos
    (y := shift0Site (a : ℤ) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x'))
    (i := Fin.succ i') (j := Fin.succ j') (Fin.succ_pos i') (Fin.succ_lt_succ_iff.mpr hij')
    (m := ((1 + 0 + a : ℕ) : ℤ)) (Int.natCast_nonneg _)
    (by exact_mod_cast (show 1 + 0 + a ≤ M by omega))
    (time_shift_cons M x' (1 + 0) a) U V hUV

/-- **CP5e.** The character of a plaquette with a time side in the layer `[1, 2]` read `a` steps
up does not read the negative half when `1 + a < M`. -/
theorem layerPlaq_shift_posHalf {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (e : Link3D (fun _ : Fin 3 ↦ 2 * M)) (a : ℕ) (ha : 1 + a < M)
    (U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
    (hUV : ∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
      ¬ isNegHalfLink M e → U e = V e) :
    charPlaq G R (plaquetteHolonomy4D (shift0Conf (a : ℤ) U)
        (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
          (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))) =
      charPlaq G R (plaquetteHolonomy4D (shift0Conf (a : ℤ) V)
        (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
          (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases e with ⟨x', c'⟩
  rw [plaquetteHolonomy4D_shift0Conf, plaquetteHolonomy4D_shift0Conf]
  exact plaqTime_posHalf (charPlaq G R)
    (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (n := M) rfl hMpos
    (y := shift0Site (a : ℤ) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x'))
    (j := Fin.succ c') (Fin.succ_pos c')
    (m := ((1 + 0 + a : ℕ) : ℤ)) (Int.natCast_nonneg _)
    (by exact_mod_cast (show 1 + 0 + a < M by omega))
    (time_shift_cons M x' (1 + 0) a) U V hUV

/-! ## Part 4. A cube against a plaquette -/

/-- **CP6a. A CUBE AGAINST A PLAQUETTE OF A SLICE**, both heights in the range of the cluster
inequality: the mirror of the cube of the cell of time `1 + a` against the plaquette of the slice
`1 + b`. -/
theorem cold_cube_slicePlaq_cov_sq_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (q : Plaquette3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 2 * a + 4 ≤ M) (hb : 2 * b + 4 ≤ M) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦
            plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) (reflLinkConfig0 U)) *
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q))))) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))))) ^ 2 ≤
      (((3 * (d : ℝ) + 2) / d) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * a : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hwL : 1 + 1 ≤ 2 * M := by omega
  exact cold_pair_cov_sq_le R hβ.le hN₀ hcold k M hM
    (F := fun U ↦ plaqCubeCellField (charPlaq G R)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x) U)
    (H := fun U ↦ charPlaq G R (plaquetteHolonomy4D U
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))))
    (isWinPoly_plaqCube R hβ 1 (le_refl 1) hwL x)
    (continuous_plaqCubeCellField (continuous_charPlaq G R) _)
    (isWinPoly_charPlaq_slice R hβ 1 (Nat.zero_le 1) hwL q)
    ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G _))
    a b ha hb
    (cube_shift_posHalf R M x a (by omega))
    (slicePlaq_shift_posHalf R M q b (by omega))

/-- **CP6b. A CUBE AGAINST A PLAQUETTE WITH A TIME SIDE**, both heights in the range. -/
theorem cold_cube_layerPlaq_cov_sq_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (e : Link3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 2 * a + 4 ≤ M) (hb : 2 * b + 4 ≤ M) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦
            plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) (reflLinkConfig0 U)) *
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e))))) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))))) ^ 2 ≤
      (((3 * (d : ℝ) + 2) / d) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * a : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hwL : 1 + 1 ≤ 2 * M := by omega
  exact cold_pair_cov_sq_le R hβ.le hN₀ hcold k M hM
    (F := fun U ↦ plaqCubeCellField (charPlaq G R)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x) U)
    (H := fun U ↦ charPlaq G R (plaquetteHolonomy4D U
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))))
    (isWinPoly_plaqCube R hβ 1 (le_refl 1) hwL x)
    (continuous_plaqCubeCellField (continuous_charPlaq G R) _)
    (isWinPoly_charPlaq_layer R hβ 1 Nat.zero_lt_one hwL e)
    ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G _))
    a b ha hb
    (cube_shift_posHalf R M x a (by omega))
    (layerPlaq_shift_posHalf R M e b (by omega))

/-- **CP6c. THE ANTIPODAL CASE: A CUBE AT ANY HEIGHT BELOW `M` AGAINST A PLAQUETTE WITH A TIME
SIDE** whose height is in the range of the cluster inequality.  The cube enters by its supremum. -/
theorem cold_cube_layerPlaq_cov_sq_le_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (e : Link3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦
            plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) (reflLinkConfig0 U)) *
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e))))) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hwL : 1 + 1 ≤ 2 * M := by omega
  exact cold_pair_cov_sq_le_one R hβ.le hN₀ hcold k M hM
    (F := fun U ↦ plaqCubeCellField (charPlaq G R)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x) U)
    (H := fun U ↦ charPlaq G R (plaquetteHolonomy4D U
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))))
    (isWinPoly_plaqCube R hβ 1 (le_refl 1) hwL x)
    (continuous_plaqCubeCellField (continuous_charPlaq G R) _)
    (isWinPoly_charPlaq_layer R hβ 1 Nat.zero_lt_one hwL e)
    ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G _))
    a b hb
    (cube_shift_posHalf R M x a ha)
    (layerPlaq_shift_posHalf R M e b (by omega))

/-- **CP6d. THE ANTIPODAL CASE FOR A PLAQUETTE OF A SLICE: A CUBE AT ANY HEIGHT BELOW `M` AGAINST A
PLAQUETTE OF A SLICE** whose height is in the range of the cluster inequality.  The cube enters by
its supremum. -/
theorem cold_cube_slicePlaq_cov_sq_le_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (q : Plaquette3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦
            plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) (reflLinkConfig0 U)) *
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q))))) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              charPlaq G R (plaquetteHolonomy4D (shift0Conf (b : ℤ) U)
                (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
                  (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hwL : 1 + 1 ≤ 2 * M := by omega
  exact cold_pair_cov_sq_le_one R hβ.le hN₀ hcold k M hM
    (F := fun U ↦ plaqCubeCellField (charPlaq G R)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x) U)
    (H := fun U ↦ charPlaq G R (plaquetteHolonomy4D U
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))))
    (isWinPoly_plaqCube R hβ 1 (le_refl 1) hwL x)
    (continuous_plaqCubeCellField (continuous_charPlaq G R) _)
    (isWinPoly_charPlaq_slice R hβ 1 (Nat.zero_le 1) hwL q)
    ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G _))
    a b hb
    (cube_shift_posHalf R M x a ha)
    (slicePlaq_shift_posHalf R M q b (by omega))

end

end Aperanton.ColdPairCluster4D

#print axioms Aperanton.ColdPairCluster4D.winPoly_refl_pair_abs_le
#print axioms Aperanton.ColdPairCluster4D.winPoly_refl_var_at_le
#print axioms Aperanton.ColdPairCluster4D.winPoly_refl_var_at_le_const
#print axioms Aperanton.ColdPairCluster4D.cold_pair_cov_sq_le
#print axioms Aperanton.ColdPairCluster4D.cold_pair_cov_sq_le_one
#print axioms Aperanton.ColdPairCluster4D.plaqSpace_posHalf
#print axioms Aperanton.ColdPairCluster4D.plaqTime_posHalf
#print axioms Aperanton.ColdPairCluster4D.cube_shift_posHalf
#print axioms Aperanton.ColdPairCluster4D.slicePlaq_shift_posHalf
#print axioms Aperanton.ColdPairCluster4D.layerPlaq_shift_posHalf
#print axioms Aperanton.ColdPairCluster4D.cold_cube_slicePlaq_cov_sq_le
#print axioms Aperanton.ColdPairCluster4D.cold_cube_layerPlaq_cov_sq_le
#print axioms Aperanton.ColdPairCluster4D.cold_cube_layerPlaq_cov_sq_le_one
#print axioms Aperanton.ColdPairCluster4D.cold_cube_slicePlaq_cov_sq_le_one
