/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SameSideWilsonCurvature4D
import Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D
import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
import Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
import Aperanton.CentreFluxSlab4D
import Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D

/-!
# The variance of the Wilson action from the defect on the same side

Keep the measured transfer rate in the reflected covariance of one cube.
Reflecting in each coordinate gives a product of four geometric majorants
on the full torus. The difference of the full and twice the half variance
is controlled by the same defect. The resulting variance bound retains
the volume factor and applies at the coupling where the defect is read.
-/

namespace Aperanton.WilsonVarianceCluster

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D Aperanton.Peristrophe Aperanton.ClaySpecCellReflection4D
open Aperanton.SlabPolynomialCluster4D Aperanton.CubeFieldWindow4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D Aperanton.ColdPairTail4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D (abs_cubeCubeCov_charPlaq_le_two)
open Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D
open Aperanton.ColdCubeVarianceRate4D (swapDefect4D_eq_exactAxis0Defect_cubeRep)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov_action_eq_cube)
open Aperanton.CubeFieldStaticResponse4D (card_mul_cov_cube_plaqSum card_site4D_real)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (signed_variance)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (defectCurvature_eq_two_mul_actionVariance_sub)
open Aperanton.Klitys (actionVariance)

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ
local notation "C" => cubeCubeCov G χ

private def paired (S : Fin 4 → ℕ) [∀ μ, NeZero (S μ)] (t : ℝ) (j : ℕ) :=
  let F := plaqCubeCellField χ (0 : Site4D S)
  E t S (fun U ↦ F (reflLinkConfig0 U) * F (shift0Conf (j : ℤ) U)) - E t S F ^ 2

private theorem paired_eq (L : ℕ) [NeZero L] (t : ℝ) (j : ℕ) :
    paired (cube4 L) t j = C t (0 : Site4D (cube4 L)) (tick L (j + 1)) := by
  have h0 : tick L 0 = 0 := by ext i; simp [tick]
  have hj : tick L j = shift0Site (j : ℤ) (0 : Site4D (cube4 L)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [tick,shift0Site]
    simp [tick,shift0Site,hi]
  have hp := on_axis χ t L 0 j
  rw [zero_add, h0, hj, reflected (charPlaq_conj G R) (charPlaq_inv G R)] at hp
  have hf : plaqCubeCellField χ (shift0Site (j : ℤ) (0 : Site4D (cube4 L))) =
      fun U ↦ plaqCubeCellField χ (0 : Site4D (cube4 L)) (shift0Conf (j : ℤ) U) :=
    funext (plaqCubeCellField_shift0 χ _ _)
  rw [hf, ymExpect4D_shift0Conf G χ t _ _ (plaqCubeCellField χ 0), ← sq] at hp
  exact hp

private theorem log_bound {t u : ℝ} {M : ℕ} [NeZero M] (hu : 0 < u)
    (h : Real.exp (A t M) - 1 ≤ Real.exp (-8 * M * u)) : A t M < Real.log 2 := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have he : Real.exp (-8 * M * u) < 1 := Real.exp_lt_one_iff.mpr (by
    linarith only [mul_pos hm hu])
  exact (Real.lt_log_iff_exp_lt two_pos).mpr (by linarith)

/-- The reflected pair with a single gap, using the actual excited weight. -/
private theorem paired_le (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 < t) (ha : A t M < Real.log 2)
    (j : ℕ) (hj : j + 3 ≤ M) :
    paired (cube4 (2 * M)) t (j + 1) ≤
      (Real.exp (A t M) - 1) ^ ((j : ℝ) / M) * paired (cube4 (2 * M)) t 1 +
      192 * (Real.exp (A t M) - 1) := by
  let B := fun _ : Fin 3 ↦ 2 * M
  let S := cons4 (2 * M) B
  have hA := swapDefect4D_eq_exactAxis0Defect_cubeRep G R ht.le M
  have hcongr (P Q : Fin 4 → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (Q i)] (h : P = Q) :
      paired P = paired Q := by subst Q; rfl
  rw [hcongr _ S (CubeMeshContraction4D.cube4_eq_cons4 _),hA]
  rw [hA] at ha
  have hwL : 1 + 1 ≤ 2 * M := by omega
  obtain ⟨ι, _, sl, c, hw, hs, hf⟩ := isWinPoly_plaqCube R ht 0 (k := 0) (w := 1)
    (by omega) hwL (0 : Site3D B)
  have hz : consSite4D ((0 + 0 : ℕ) : ZMod (2 * M)) (0 : Site3D B) = (0 : Site4D S) := by
    funext i
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact Nat.cast_zero
  simp only [hz, Nat.cast_zero, shift0Conf_zero] at hf
  have hfun : plaqCubeCellField χ (0 : Site4D S) = slabPoly G R t sl c := funext hf
  let g := 2 * M - 4 - j
  have hg : M ≤ g + 1 := by unfold g; omega
  have hc := wilson_slabPoly_variance_cluster G (L := 2 * M) R ht.le M ha sl c 1 hw 0 j g
    (by unfold g; omega) hg
  have hdiv : (g + 1) / M = 1 := Nat.div_eq_of_lt_le (by omega) (by unfold g; omega)
  simp only [zero_add,hdiv,pow_one] at hc
  unfold paired
  dsimp only
  rw [hfun]
  refine (le_abs_self _).trans (hc.trans (add_le_add le_rfl ?_))
  have hnn := (abs_nonneg _).trans (abs_slabPoly_le G R ht.le sl c hw hwL (fun _ ↦ 1))
  have ha0 : 0 ≤ A t M := (interfaceICrit_swapDefect4D_char G R).hA_nonneg t M
  rw [hA] at ha0
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha0))
  norm_num at hs
  linarith only [pow_le_pow_left₀ hnn hs 2]

private theorem height_decay (M : ℕ) [NeZero M] {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : Real.exp (A t M) - 1 ≤ Real.exp (-8 * M * u))
    (b j : ℕ) (hj : j + 1 = b + b) (hb : j + 3 ≤ M) :
    height (2 * M) χ t b ≤ 194 * Real.exp (-8 * u * j) := by
  have h1 := paired_le M ht (log_bound hu h) j hb
  rw [paired_eq, hj] at h1
  have h2 : paired (cube4 (2 * M)) t 1 ≤ 2 := by
    rw [paired_eq]
    exact (le_abs_self _).trans (abs_cubeCubeCov_charPlaq_le_two G R t _ _)
  have he : 0 ≤ Real.exp (A t M) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    ((interfaceICrit_swapDefect4D_char G R).hA_nonneg t M))
  have h3 : (Real.exp (A t M) - 1) ^ ((j : ℝ) / M) ≤ Real.exp (-8 * u * j) := by
    refine (Real.rpow_le_rpow he h (by positivity : 0 ≤ (j : ℝ) / M)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp
  have h4 : Real.exp (A t M) - 1 ≤ Real.exp (-8 * u * j) := by
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hjm : (j : ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
    linarith only [mul_le_mul_of_nonneg_left hjm hu.le]
  refine h1.trans ?_
  linarith only [h4,mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg he ((j : ℝ) / M)),h3]

/-- A displaced pair is tested against two heights. Only the shorter
one needs the transfer estimate, including at antipodal separation. -/
private theorem axial (M : ℕ) [NeZero M] {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hu' : u ≤ 1 / 8) (h : Real.exp (A t M) - 1 ≤ Real.exp (-8 * M * u))
    (x y : Site4D (cube4 (2 * M))) (d : ℕ) (hd : d ≤ M)
    (he : y 0 = x 0 + (d : ZMod (cube4 (2 * M) 0))) :
    |C t x y| ≤ 256 * Real.exp (-4 * u * d) := by
  have ex (j : ℕ) (hj : d ≤ j + 4) :
      Real.exp (-8 * u * j) ≤ 81 * Real.exp (-8 * u * d) := by
    have hd' : (d : ℝ) ≤ j + 4 := by exact_mod_cast hj
    have h3 : Real.exp 4 ≤ 81 := by
      rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4).trans_eq (by norm_num)
    refine (Real.exp_le_exp.mpr (show -8 * u * j ≤ 4 + -8 * u * d by
      linarith only [mul_le_mul_of_nonneg_left hd' hu.le,hu'])).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← Real.exp_nat_mul,show ↑(2 : ℕ) * (-4 * u * d) = -8 * u * d by
    push_cast; ring]
  by_cases hsmall : d ≤ 3
  · have h0 := ex 0 (by omega)
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero] at h0
    have h2 := sq_le_sq.mpr ((abs_cubeCubeCov_charPlaq_le_two G R t x y).trans (le_abs_self 2))
    linarith only [h0,h2]
  let b := (d - 2) / 2
  let a := d - 1 - b
  let j := b + b - 1
  have ha : a < M := by unfold a b; omega
  have hb : b < M := by unfold b; omega
  let v := tick (2 * M) a
  let w := y - x + cellRefl0 v
  have hw : w 0 = b := by
    simp only [w,v,Pi.add_apply,Pi.sub_apply,he,cellRefl0,Function.update_self,tick_zero]
    rw [show d = a + b + 1 by unfold a b; omega]
    push_cast
    ring
  have hs := continuous_charPlaq G R
  have hc := charPlaq_conj G R
  have hi := charPlaq_inv G R
  have hcs := reflection_cs (show 2 * M = 2 * M from rfl) hs hc hi t v w ha hb
    (tick_zero _ _) hw
  have hg : C t (cellRefl0 v) w = C t x y := by
    rw [displacement,displacement χ t x y]
    unfold w
    rw [add_sub_cancel_right]
  rw [hg] at hcs
  have ha2 : height (2 * M) χ t a ≤ 2 :=
    (le_abs_self _).trans (abs_cubeCubeCov_charPlaq_le_two G R t _ _)
  have hb0 := height_nn (show 2 * M = 2 * M from rfl) hs hc hi t hb
  have hb2 := height_decay M ht hu h b j (by unfold j; omega) (by unfold j b; omega)
  refine hcs.trans ((mul_le_mul ha2 hb2 hb0 two_pos.le).trans ?_)
  linarith only [ex j (by unfold j b; omega),Real.exp_pos (-8 * u * d)]

private theorem product_bound (M : ℕ) [NeZero M] {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hu' : u ≤ 1 / 8) (h : Real.exp (A t M) - 1 ≤ Real.exp (-8 * M * u))
    (x y : Site4D (cube4 (2 * M))) :
    |C t x y| ≤ 256 * ∏ i : Fin 4, Real.exp (-u) ^ circ (y i - x i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 4 ↦ circ (y i - x i)) Finset.univ_nonempty
  let d := circ (y i - x i)
  have hd : d ≤ M := by
    have hc : 2 * d ≤ 2 * M := two_mul_circ_le (y i - x i)
    omega
  have ha (z w : Site4D (cube4 (2 * M))) (he : w i = z i + (d : ZMod (cube4 (2 * M) i))) :
      |C t z w| ≤ 256 * Real.exp (-4 * u * d) := by
    rw [← cubeCubeCov_ofPerm G (charPlaq_conj G R) (charPlaq_inv G R) t (Equiv.swap 0 i) z w]
    apply axial M ht hu hu' h _ _ d hd
    exact (ColdPairAxes4D.actSite_swap_zero (2 * M) i w).trans (he.trans
      (congrArg (fun z : ZMod (2 * M) ↦ z + (d : ZMod (2 * M)))
        (ColdPairAxes4D.actSite_swap_zero (2 * M) i z).symm))
  have hab : |C t x y| ≤ 256 * Real.exp (-4 * u * d) := by
    rcases circ_cases (x i) (y i) with hxy | hyx
    · exact ha x y hxy
    rw [cubeCubeCov_symm G χ t x y]
    exact ha y x hyx
  refine hab.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have eq : Real.exp (-4 * u * d) = ∏ _ : Fin 4, Real.exp (-u) ^ d := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [eq]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦
    pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (hi j hj)

/-- The sum of the absolute covariances, with the four coordinate sums
taken at the rate supplied by this very box. -/
theorem susceptibility (M : ℕ) [NeZero M] {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hu' : u ≤ 1 / 8) (h : Real.exp (A t M) - 1 ≤ Real.exp (-8 * M * u))
    (x : Site4D (cube4 (2 * M))) :
    ∑ y : Site4D (cube4 (2 * M)), |C t x y| ≤ 256 * (4 / u) ^ 4 := by
  have he := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have he' := sub_pos.mpr he
  have hh : 2 / (1 - Real.exp (-u)) ≤ 4 / u := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
    apply (div_le_div_iff₀ he' hu).mpr
    linarith only [hm,mul_le_mul_of_nonneg_right (show u + 1 ≤ 2 by linarith) he'.le]
  refine (Finset.sum_le_sum fun y _ ↦ product_bound M ht hu hu' h x y).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hf := Fintype.prod_sum
    (fun (i : Fin 4) (z : ZMod (cube4 (2 * M) i)) ↦ Real.exp (-u) ^ circ (z - x i))
  refine hf.symm.le.trans ?_
  have hc : (4 / u) ^ 4 = ∏ _ : Fin 4, (4 / u) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun z _ ↦ by positivity)
    fun i _ ↦ (sum_pow_circ_le (Real.exp_pos _).le he (x i)).trans hh

/-- The variance of the full action, at the rate of this same side. -/
theorem full (M : ℕ) [NeZero M] {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hu' : u ≤ 1 / 8) (h : Real.exp (A t M) - 1 ≤ Real.exp (-8 * M * u)) :
    actionVariance χ t (cube4 (2 * M)) ≤
      144 * (2 * (M : ℝ)) ^ 4 * (256 * (4 / u) ^ 4) := by
  let S := cube4 (2 * M)
  let x : Site4D S := 0
  have hs := continuous_charPlaq G R
  have h1 : χ 1 = 2 := by simpa using CarrierSmallBallRate4D.charPlaq_one_dim R
  have hv := card_mul_cov_cube_plaqSum hs t x
  have hw := wCov_action_eq_cube hs (by rw [h1]; norm_num) t S
    (continuous_plaqCubeCellField hs x)
  have hc : (Fintype.card (Site4D S) : ℝ) = (2 * (M : ℝ)) ^ 4 := by
    rw [card_site4D_real]
    simp [S,cube4]
  change (Fintype.card (Site4D S) : ℝ) * _ = actionVariance χ t S / (6 * χ 1) at hv
  unfold DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D.wCov at hw
  rw [hw,hc,h1] at hv
  have eq : actionVariance χ t S =
      144 * (2 * (M : ℝ)) ^ 4 * ∑ y : Site4D S, C t x y := by
    unfold cubeCubeCov
    linarith only [hv]
  rw [eq]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ ↦ le_abs_self _).trans
    (susceptibility M ht hu hu' h x)) (by positivity)

private theorem seam (N : ℕ) [NeZero N] (hN : 8 ≤ N) {t u : ℝ} (ht : 0 < t)
    (hu : 0 < u) (h : Real.exp (A t (2 * N)) - 1 ≤ Real.exp (-8 * (↑(2 * N) : ℝ) * u)) :
    2 * actionVariance χ t (boxHalf4D (2 * N)) -
      actionVariance χ t (cube4 (2 * (2 * N))) ≤
      1000000000 * (N : ℝ) ^ 4 * (4 / u) ^ 4 := by
  have hn : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hA := log_bound hu h
  have hq := SameSideWilsonCurvature4D.upper N (by omega) ht hA
  rw [signed_variance] at hq
  change Klitys.defectCurvature χ t (2 * N) ≤
    589824 * (N : ℝ) ^ 7 * (44 * N + 35) * (2 * (2 : ℝ) + 1) ^ 2 *
      (Real.exp (A t (2 * N)) - 1) ^ (((N : ℝ) - 4) / (2 * (N : ℝ))) at hq
  rw [defectCurvature_eq_two_mul_actionVariance_sub G R ht N] at hq
  have hc : cons4 (2 * (2 * N)) (TraceRung.slice4 N) = cube4 (2 * (2 * N)) := by
    funext i
    refine Fin.cases rfl (fun _ ↦ ?_) i
    change 4 * N = 2 * (2 * N)
    ring
  have hv {P Q : Fin 4 → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (Q i)] (e : P = Q) :
      actionVariance χ t P = actionVariance χ t Q := by subst Q; rfl
  rw [hv hc,← hv (CentreFluxSlab4D.boxHalf4D_two_mul_eq_cons4 N)] at hq
  have he : 0 ≤ Real.exp (A t (2 * N)) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    ((interfaceICrit_swapDefect4D_char G R).hA_nonneg t (2 * N)))
  have hpow : (Real.exp (A t (2 * N)) - 1) ^ (((N : ℝ) - 4) / (2 * (N : ℝ))) ≤
      Real.exp (-(4 * N * u)) := by
    refine (Real.rpow_le_rpow he h (div_nonneg (by linarith) (by positivity))).trans ?_
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    field_simp
    linarith only [hn]
  have hr : Real.exp (-(4 * N * u)) ≤ 24 / (4 * N * u) ^ 4 := by
    rw [Real.exp_neg]
    have hm := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 4 * N * u) 4
    norm_num at hm
    rw [inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  refine hq.trans ((mul_le_mul_of_nonneg_left (hpow.trans hr) (by positivity)).trans ?_)
  field_simp
  nlinarith

/-- Same-side half-box variance. If the defect lies in (0, log 2), one may take
`u = min (1/8) (-log (exp A - 1) / (16 N))`. The restriction on the
transfer rate is automatic at zero defect. -/
theorem half (N : ℕ) [NeZero N] (hN : 8 ≤ N) {t u : ℝ} (ht : 0 < t)
    (hu : 0 < u) (hu' : u ≤ 1 / 8)
    (h : Real.exp (A t (2 * N)) - 1 ≤ Real.exp (-8 * (↑(2 * N) : ℝ) * u)) :
    actionVariance χ t (boxHalf4D (2 * N)) ≤
      1000000000 * (N : ℝ) ^ 4 * (4 / u) ^ 4 := by
  have h1 := full (2 * N) ht hu hu' h
  have h2 := seam N hN ht hu h
  push_cast at h1
  have hp := show 0 ≤ (N : ℝ) ^ 4 * (4 / u) ^ 4 by positivity
  linarith only [h1,h2,hp]

/-- On a cold side the fourth power of the logarithm comes from summing
the four decay factors. The additive constant covers a rate above one
in lattice units. -/
theorem half_log (N : ℕ) [NeZero N] (hN : 8 ≤ N) {t : ℝ} (ht : 0 < t)
    (ha : A t (2 * N) ≤ 1 / 40) :
    actionVariance χ t (boxHalf4D (2 * N)) ≤ 1000000000 * (N : ℝ) ^ 4 *
      (32 + 128 * N / (1 - Real.log (A t (2 * N)))) ^ 4 := by
  let a := A t (2 * N)
  let T := 1 - Real.log a
  have ha0 : 0 ≤ a := (interfaceICrit_swapDefect4D_char G R).hA_nonneg _ _
  have ha' : a ≤ 1 / 40 := ha
  have hT : 0 < T := by
    unfold T
    linarith only [Real.log_nonpos ha0 (show a ≤ 1 by linarith)]
  have he : Real.exp a - 1 ≤ Real.exp (-T / 2) := by
    refine (OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul ha0 ha').trans ?_
    rcases ha0.eq_or_lt with hz|hp
    · rw [← hz,mul_zero]
      exact (Real.exp_pos _).le
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    have hl := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) ^ 3 * a by positivity)
    rw [Real.log_mul (by norm_num) hp.ne',Real.log_pow] at hl
    rw [Real.log_mul two_pos.ne' hp.ne']
    norm_num at hl
    unfold T
    linarith only [hl,ha',SwapDefectChain.two_fifths_lt_log_two]
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  let u := min (1 / 8) (T / (32 * N))
  have hu : 0 < u := by unfold u; positivity
  have hb : Real.exp a - 1 ≤ Real.exp (-8 * (↑(2 * N) : ℝ) * u) := by
    refine he.trans (Real.exp_le_exp.mpr ?_)
    have h := (le_div_iff₀ (show (0 : ℝ) < 32 * N by positivity)).mp
      (min_le_right (1 / 8) (T / (32 * N)))
    push_cast
    unfold u
    linarith only [h]
  have hu' : 4 / u ≤ 32 + 128 * N / T := by
    rcases min_choice (1 / 8) (T / (32 * N)) with h|h
    · rw [show u = _ from h]
      linarith only [show 0 < 128 * N / T by positivity]
    · rw [show u = _ from h,div_div_eq_mul_div]
      field_simp
      linarith
  refine (half N hN ht hu (min_le_left _ _) hb).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' 4) (by positivity)

/-- Vanishing of the variance of the action per volume, uniformly in
positive coupling when the side tends to infinity and the defect tends
to zero. This includes exact zeros of the defect. -/
theorem density {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ (N : ℕ) [NeZero N], M ≤ N →
      ∀ t : ℝ, 0 < t → A t (2 * N) ≤ δ →
        actionVariance χ t (boxHalf4D (2 * N)) ≤ ε * (N : ℝ) ^ 8 := by
  let c := max 1 (1000000000 * 4 ^ 4 / ε)
  have hc : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hc4 : (1000000000 : ℝ) * 4 ^ 4 ≤ c ^ 4 * ε :=
    (div_le_iff₀ hε).mp ((le_max_right 1 (1000000000 * 4 ^ 4 / ε)).trans
      (show c ≤ c ^ 4 by simpa using pow_le_pow_right₀ hc (show 1 ≤ 4 by decide)))
  obtain ⟨M,hM⟩ := exists_nat_gt (8 * c)
  let δ := min (1 / 40) (Real.exp (-16 * c) / 2)
  refine ⟨δ,by unfold δ; positivity,M,?_⟩
  intro N _ hN t ht ha
  have hu : 8 * c ≤ N := hM.le.trans (Nat.cast_le.mpr hN)
  have hn : 8 ≤ N := by exact_mod_cast (show (8 : ℝ) ≤ N by linarith)
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hx := OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul
    (show 0 ≤ A t (2 * N) from (interfaceICrit_swapDefect4D_char G R).hA_nonneg _ _)
    (ha.trans (min_le_left _ _))
  have hb : Real.exp (A t (2 * N)) - 1 ≤ Real.exp (-8 * (↑(2 * N) : ℝ) * (c / N)) := by
    rw [show -8 * (↑(2 * N) : ℝ) * (c / N) = -16 * c by push_cast; field_simp; ring]
    linarith only [hx,ha.trans (show δ ≤ Real.exp (-16 * c) / 2 from min_le_right _ _)]
  refine (half N hn ht (div_pos hc0 hp) ((div_le_iff₀ hp).mpr (by linarith only [hu])) hb).trans ?_
  calc
    _ = (1000000000 * 4 ^ 4 / c ^ 4) * (N : ℝ) ^ 8 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm ε])) (by positivity)

end
end Aperanton.WilsonVarianceCluster
