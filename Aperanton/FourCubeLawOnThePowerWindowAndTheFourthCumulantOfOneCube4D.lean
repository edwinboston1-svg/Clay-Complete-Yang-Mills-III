/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.GroundedYangMillsSimplyConnected4D

/-!
# The law of four cubes on the power window, and the fourth cumulant of one cube

Namespace `Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's connected four-site cumulant `connSiteCumulant4` of the cube field of SU(2) on the
tori `twoLoopTorusSide` of the rungs, the couplings of the faithful two-loop schedules
`faithfulTwoLoopBetaSchedule`, the law of four cubes in one chart (`cube_quad`, root 2291) and
the lattice projection `globalProj` onto closed forms.

## What it proves

* `wick4S`, `quad_scale`, `quad_sizes`, `all_quads`: THE LAW OF FOUR CUBES ON THE POWER WINDOW.
  For `T ≥ 2`, an even side `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`, at all displacements of sup norm
  below `8 T`: `T` times the square of the difference of `β⁴` times Wilson's connected
  four-point function of the cube field and the kernel of four cubes is at most `quadPrice`.
* `proj_gram`, `proj_symm`, `column_face`, `column_norm`, `proj_diag_lower`: the values of the
  lattice projection between faces are a symmetric Gram matrix, and its diagonal is at least
  `1 / 64`.
* `fourCycle_lower`, `quadKernel_same`: the sum of the three four-cycles of a symmetric kernel
  is at least three times the sum of the fourth powers of its diagonal; the kernel of four
  cubes at four equal displacements is at least `oneCubeFloor`.
* `one_cube_fourth`: on the power window, with `T` so large that
  `4 quadPrice ≤ T oneCubeFloor²`: `oneCubeFloor / 2 ≤ β⁴` times the fourth cumulant of the
  cube field at one site.
* `quad_along`, `one_cube_fourth_along`, `one_cube_fourth_twoLoop`: ALONG THE RUNGS. For every
  sequence of couplings that tends to infinity, on the tori of the rungs: at every large rung
  the law of four cubes at displacements below `8 T`, and `oneCubeFloor / 2 ≤ β⁴ κ₄` at one
  site; in particular along every faithful two-loop schedule.

## The domain of the theorems

SU(2) with its trace. The laws on the power window ask an even side `M = 2 m`, `m ≥ 2`. The
statements along the rungs hold for every base side `M₁ ≠ 0`, every sequence `Ks` of the tori
and every sequence of couplings that tends to infinity. No hypothesis of the measure.

## Its place

THE FIELD IT WORKS TOWARDS: the floor `CubeFieldFourPointFloorHyp` of root 1224 along the cold
faithful two-loop schedules (root 1244). `one_cube_fourth_twoLoop` is its inequality at four
equal sites along every faithful two-loop schedule, with `β⁴` in the place of the fourth power
of the scale; `quad_along` holds the four-point function at every large rung at lattice
displacements below `8 T`. The floor asks the same inequality at lattice displacements that
double from each rung to the next.
-/

namespace Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D hiding remainder

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D hiding outer fourth
  column
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D

open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D
open Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N
local notation "kap4" => Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G₂ χ
local notation "torus" => Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide
local notation "base" => Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase
variable {β : ℝ} {m : ℕ}
variable {T : ℕ}

/-! ## Section 1. The scale of the prices of the law of four plaquettes -/

theorem selfInvS (hT : 1 ≤ T) : Scale T (-1) ((T : ℝ))⁻¹ 1 := by
  refine ⟨by exact_mod_cast hT, by positivity, zero_le_one, ?_⟩
  rw [one_mul, zpow_neg, zpow_one]

theorem fourthS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-36) (fourthPrice β) (fourthPrice 1) := by
  unfold fourthPrice
  rw [div_eq_mul_inv _ (β ^ 2), div_eq_mul_inv _ ((1 : ℝ) ^ 2), ← inv_pow, ← inv_pow,
    inv_one]
  exact (((Scale.inv hT hb).pow 2).left _ (by positivity)).up _ (by decide)

theorem wickS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-36) (wickError β (reach T) (outer T)) (wickError 1 6 1) := by
  unfold wickError
  exact (((contact_scale hT hb).left 3 (by norm_num)).add
    ((fourthS hT hb).left _ mark_nn)).div 4 (by norm_num)

theorem faceS {C2 C2₀ C1 C1₀ : ℝ} (h2 : Scale T (-7) C2 C2₀) (h1 : Scale T (-36) C1 C1₀) :
    Scale T (-7) (facePrice C2 C1) (facePrice C2₀ C1₀) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have a := (h1.left _ hq).up (-7) (by decide)
  unfold facePrice
  exact ((h2.add a).add a).left 4 (by norm_num)

theorem rowExpandS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) {C C₀ : ℝ}
    (hC : Scale T (-36) C C₀) :
    Scale T (-36) (rowExpandPrice β (width (reach T)) C C) (rowExpandPrice 1 16 C₀ C₀) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have t1 := row2S hT hb hC
  have t2 := ((divS hT hb).left _ markFourth_nonneg).up (-36) (by decide)
  have t3 := ((divPriceS hT hb).left _ hq).up (-36) (by decide)
  have t4 := (((divS hT hb).left _ hq).left _ hq).up (-36) (by decide)
  unfold rowExpandPrice
  exact (((((t1.add t2).add t3).add t4).add t3).add t4).left 8 (by norm_num)

theorem row3S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) {C2 C2₀ C1 C1₀ : ℝ}
    (h2 : Scale T (-7) C2 C2₀) (h1 : Scale T (-36) C1 C1₀) :
    Scale T (-7) (rowPrice3 β (width (reach T)) C2 C1) (rowPrice3 1 16 C2₀ C1₀) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have a1 := ((fluxOverS hT hb).left _ markSixth_nonneg).up (-7) (by decide)
  have a2 := (invSqS hT hb (mul_nonneg markSixth_nonneg secondPrice_nn)).up (-7) (by decide)
  have a3 := ((divS hT hb).left _ (mul_nonneg markPrice_nn markFourth_nonneg)).up (-7)
    (by decide)
  have a4 := ((changeOverS hT hb).left _ markFourth_nonneg).up (-7) (by decide)
  have f := faceS h2 h1
  have e := ((rowExpandS hT hb h1).left _ hq).up (-7) (by decide)
  have s1 := (((a1.add a2).add a3).add a4).left 4 (by norm_num)
  have s2 := (((a4.add a4).add f).add f).left 4 (by norm_num)
  have s3 := (((f.add e).add e).add e).left 4 (by norm_num)
  unfold rowPrice3
  exact ((s1.add s2).add s3).left 4 (by norm_num)

theorem cyc3S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-7) (cycPrice3 β (width (reach T))) (cycPrice3 1 16) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have k := cycleS hT hb
  have a := (k.left _ markSixth_nonneg).up (-7) (by decide)
  have b := (k.left _ (mul_nonneg markPrice_nn markFourth_nonneg)).up (-7) (by decide)
  have c := ((k.left _ markFourth_nonneg).left _ hq).up (-7) (by decide)
  unfold cycPrice3
  exact ((((a.add b).add c).add c).add c).left 8 (by norm_num)

theorem smooth3S (hT : 1 ≤ T) {x c : ℝ} (h : Scale T (-7) x c) :
    Scale T (-1) (smoothingCost T x) (smoothingCost 1 c) := by
  unfold smoothingCost
  rw [Nat.cast_one]
  exact (((((Scale.radius hT).pow 2).div 2 (by norm_num)).pow 2).mul h).up _ (by decide)

theorem tailConstant3_nn : 0 ≤ tailConstant3 := by
  have h₁ := productPrice_nn
  have h₂ := markPrice_nn
  have h₃ := markFourth_nonneg
  have h₄ := markSixth_nonneg
  unfold tailConstant3 mixConstant
  positivity

theorem contact3S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) {C2 C2₀ C1 C1₀ : ℝ}
    (h2 : Scale T (-7) C2 C2₀) (h1 : Scale T (-36) C1 C1₀) :
    Scale T (-1) (contactPrice3 β (reach T) T C2 C1) (contactPrice3 1 6 1 C2₀ C1₀) := by
  have hx := ((row3S hT hb h2 h1).left 32 (by norm_num)).add
    ((cyc3S hT hb).left 128 (by norm_num))
  unfold contactPrice3
  rw [Nat.cast_one, div_eq_mul_inv, div_eq_mul_inv, inv_one]
  exact (((selfInvS hT).left _ tailConstant3_nn).add (smooth3S hT hx)).left 2 (by norm_num)

/-- The error of the Wick law of four plaquettes on the power window: with the radii `T`,
    `T⁷` and `T³⁶`, it is at most its value at the unit sizes over `T`. -/
theorem wick4S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-1) (wickError4 β (reach T) T (innerRadius T) (outer T))
      (wickError4 1 6 1 1 1) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have h1 := contact_scale hT hb
  have h2 := contact2S hT hb h1
  have f := ((faceS h2 h1).left _ hq).up (-1) (by decide)
  have comp := ((((contact3S hT hb h2 h1).add f).add f).add f).left 4 (by norm_num)
  have hf := fourthS hT hb
  have sm := (((hf.left _ markSixth_nonneg).add
    (hf.left _ (mul_nonneg markPrice_nn markFourth_nonneg))).left 2 (by norm_num)).up (-1)
      (by decide)
  have w := (((wickS hT hb).mul (Scale.fixed hT markFourth_nonneg)).left 16
    (by norm_num)).up (-1) (by decide)
  unfold wickError4 componentPrice4
  exact ((((((comp.add comp).add comp).left 4 (by norm_num)).add sm).add
    (((w.add w).add w).left 4 (by norm_num))).left 4 (by norm_num)).div 16 (by norm_num)

/-- The price of the law of four cubes on the power window. -/
def quadPrice : ℝ :=
  (2 * wickError4 1 6 1 1 1 + 2 * (9 * (Real.sqrt (freeError 1 6 1) *
    (Real.sqrt productPrice ^ 3 + 2 * Real.sqrt productPrice ^ 2 +
      4 * Real.sqrt productPrice + 8)) / 16) ^ 2) / 256

/-- **The scale of the error.** On the window `β ≥ T³⁰⁰` with the radii `T`, `T⁷` and `T³⁶`,
    `T` times the square of the error of the law of four cubes is at most `quadPrice`. -/
theorem quad_scale (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    (T : ℝ) * (quadCost β (reach T) T (innerRadius T) (outer T) / 16) ^ 2 ≤ quadPrice := by
  have hw := wick4S hT hb
  have hf := free_scale hT hb
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos (by exact_mod_cast hT)
  have bw : (T : ℝ) * wickError4 β (reach T) T (innerRadius T) (outer T) ≤
      wickError4 1 6 1 1 1 := by
    have hh := hw.bound
    rw [zpow_neg, zpow_one, ← div_eq_mul_inv] at hh
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hT0).mp hh)
  have bf : (T : ℝ) * freeError β (reach T) (outer T) ≤ freeError 1 6 1 := by
    have hh := (hf.up (-1) (by decide)).bound
    rw [zpow_neg, zpow_one, ← div_eq_mul_inv] at hh
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hT0).mp hh)
  have e1 := Real.sq_sqrt hw.nn
  have e2 := Real.sq_sqrt hf.nn
  have e3 := Real.sq_sqrt hf.ref
  unfold quadPrice quadCost
  generalize Real.sqrt productPrice ^ 3 + 2 * Real.sqrt productPrice ^ 2 +
    4 * Real.sqrt productPrice + 8 = Q
  generalize wickError4 β (reach T) T (innerRadius T) (outer T) = w at bw e1 ⊢
  generalize freeError β (reach T) (outer T) = fe at bf e2 ⊢
  generalize freeError 1 6 1 = f₀ at bf e3 ⊢
  generalize wickError4 1 6 1 1 1 = w₀ at bw ⊢
  generalize Real.sqrt w = a at e1 ⊢
  generalize Real.sqrt fe = s at e2 ⊢
  generalize Real.sqrt f₀ = s₀ at e3 ⊢
  have k1 : (a + 9 * (s * Q) / 16) ^ 2 ≤ 2 * w + 2 * (81 * (fe * Q ^ 2) / 256) := by
    have h0 := sq_nonneg (a - 9 * (s * Q) / 16)
    have e2Q : s ^ 2 * Q ^ 2 = fe * Q ^ 2 := by rw [e2]
    have ex : (a + 9 * (s * Q) / 16) ^ 2 + (a - 9 * (s * Q) / 16) ^ 2 =
        2 * a ^ 2 + 2 * (81 * (s ^ 2 * Q ^ 2) / 256) := by ring
    rw [e1, e2Q] at ex
    linarith
  have k2 : (9 * (s₀ * Q) / 16) ^ 2 = 81 * (f₀ * Q ^ 2) / 256 := by
    have h : (9 * (s₀ * Q) / 16) ^ 2 = 81 * (s₀ ^ 2 * Q ^ 2) / 256 := by ring
    rw [h, e3]
  have k3 : (T : ℝ) * fe * Q ^ 2 ≤ f₀ * Q ^ 2 := mul_le_mul_of_nonneg_right bf (sq_nonneg Q)
  have k4 : (T : ℝ) * (a + 9 * (s * Q) / 16) ^ 2 ≤
      (T : ℝ) * (2 * w + 2 * (81 * (fe * Q ^ 2) / 256)) :=
    mul_le_mul_of_nonneg_left k1 hT0.le
  have k5 : (T : ℝ) * (2 * w + 2 * (81 * (fe * Q ^ 2) / 256)) =
      2 * (T * w) + 2 * (81 * (T * fe * Q ^ 2) / 256) := by ring
  have ex2 : (T : ℝ) * ((a + 9 * (s * Q) / 16) / 16) ^ 2 =
      (T : ℝ) * (a + 9 * (s * Q) / 16) ^ 2 / 256 := by ring
  rw [k2, ex2]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

omit [NeZero M] in
/-- The sizes of the chart of the scale `T` with its three radii. -/
theorem quad_sizes (hT : 2 ≤ T) (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) :
    width (reach T) ≤ M ∧ 1 ≤ T ∧ 1 ≤ innerRadius T ∧ 1 ≤ outer T ∧
      2 * (4 * T) + 2 * T + 1 < reach T ∧
      2 * (4 * T) + 2 * innerRadius T + 1 < reach T ∧
      2 * (4 * T) + 2 * outer T + 1 < reach T ∧
      32 * (lineLength T : ℝ) ^ 3 ≤ β ∧
      32 * (lineLength (innerRadius T) : ℝ) ^ 3 ≤ β ∧
      32 * (lineLength (outer T) : ℝ) ^ 3 ≤ β := by
  obtain ⟨hw, hk, hk₁, hr, hr₁, hc, hc₁⟩ := triple_sizes hT hM hb
  have hTo : T ≤ outer T := by
    unfold outer
    exact Nat.le_self_pow (by norm_num) T
  have hl : (lineLength T : ℝ) ≤ lineLength (outer T) := by
    unfold lineLength
    exact_mod_cast (by omega : 4 * T + 1 ≤ 4 * outer T + 1)
  have hc' : 32 * (lineLength T : ℝ) ^ 3 ≤ β :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3)
      (by norm_num)).trans hc₁
  exact ⟨hw, by omega, hk, hk₁, by omega, hr, hr₁, hc', hc, hc₁⟩

/-- **The law of four cubes on the power window.** For `T ≥ 2`, an even side `M ≥ 16 T³⁶` and
    `β ≥ T³⁰⁰`: at all displacements of sup norm below `8 T`, `T` times the square of the
    difference of `β⁴` times Wilson's connected four-point function of the cube field and the
    kernel of four cubes is at most `quadPrice`. -/
theorem all_quads (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S)
    {x : Fin 4 → SiteZ4} (hx : ∀ i, infNormZ4 (x i) + 1 ≤ 8 * T) :
    (T : ℝ) * (β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun i ↦ atSite z (x i)) -
      quadKernel (x 0) (x 1) (x 2) (x 3)) ^ 2 ≤ quadPrice := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw, hk, hk₁, hk₂, hr, hr₁, hr₂, hc, hc₁, hc₂⟩ := quad_sizes hT hM hb
  have h := cube_quad he hm hp hw hk hk₁ hk₂ hr hr₁ hr₂ hc hc₁ hc₂ z (x := x)
    (fun i ↦ by have := hx i; omega)
  have h2 : (β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun i ↦ atSite z (x i)) -
      quadKernel (x 0) (x 1) (x 2) (x 3)) ^ 2 ≤
      (quadCost β (reach T) T (innerRadius T) (outer T) / 16) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (quad_scale (by omega) hb)

/-! ## Section 2. The diagonal of the lattice projection -/

/-- The value of the lattice projection between two faces is the inner product of the
    projections of their unit forms. -/
theorem proj_gram (a b : Face) :
    globalProj (basis a) b = ⟪globalProj (basis b), globalProj (basis a)⟫ := by
  rw [global_eq (global_mem (basis a)) (basis b), basis_dot]

theorem proj_symm (a b : Face) : globalProj (basis a) b = globalProj (basis b) a := by
  rw [proj_gram a b, proj_gram b a, real_inner_comm]

/-- The column of a link takes the value `-1` on a face that starts at the link. -/
theorem column_face (x : SiteZ4) {i j : Fin 4} (h : i < j) :
    column x j (x, ⟨(i, j), h⟩) = -1 := by
  have hs : shiftZ4 x i ≠ x := fun e ↦ by
    have h1 : x i + (if i = i then 1 else 0) = x i := congrFun e i
    rw [ite_eq_left_of_eq_true _ _ (eq_self i)] at h1
    omega
  have hij : i ≠ j := ne_of_lt h
  have e₁ : impulse x j (shiftZ4 x i) j = 0 :=
    ite_eq_right_of_eq_false _ _ (eq_false (fun hh ↦ hs hh.1))
  have e₂ : impulse x j x j = 1 := ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)
  have e₃ : impulse x j (shiftZ4 x j) i = 0 :=
    ite_eq_right_of_eq_false _ _ (eq_false (fun hh ↦ hij hh.2))
  have e₄ : impulse x j x i = 0 := ite_eq_right_of_eq_false _ _ (eq_false (fun hh ↦ hij hh.2))
  rw [column_apply x j x h]
  change (impulse x j (shiftZ4 x i) j - impulse x j x j) -
    (impulse x j (shiftZ4 x j) i - impulse x j x i) = -1
  rw [e₁, e₂, e₃, e₄]
  norm_num

theorem column_norm (x : SiteZ4) (j : Fin 4) : ‖column x j‖ ≤ 8 := by
  unfold column
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin 4) : ‖blade (unshiftZ4 x i) i j - blade x i j‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [blade_norm (unshiftZ4 x i) i j, blade_norm x i j])
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The diagonal of the lattice projection is at least `1 / 64`. -/
theorem proj_diag_lower (p : Face) : (1 / 64 : ℝ) ≤ globalProj (basis p) p := by
  obtain ⟨x, ⟨⟨i, j⟩, h⟩⟩ := p
  have e1 : ⟪globalProj (basis (x, ⟨(i, j), h⟩)), column x j⟫ = -1 := by
    rw [global_eq (column_closed x j), basis_dot]
    exact column_face x h
  have hn := column_norm x j
  have hcs := abs_real_inner_le_norm (globalProj (basis (x, ⟨(i, j), h⟩))) (column x j)
  rw [e1, abs_neg, abs_one] at hcs
  have h0 := norm_nonneg (globalProj (basis (x, ⟨(i, j), h⟩)))
  have h1 : (1 : ℝ) ≤ ‖globalProj (basis (x, ⟨(i, j), h⟩))‖ * 8 :=
    hcs.trans (mul_le_mul_of_nonneg_left hn h0)
  have hsq : globalProj (basis (x, ⟨(i, j), h⟩)) (x, ⟨(i, j), h⟩) =
      ‖globalProj (basis (x, ⟨(i, j), h⟩))‖ ^ 2 := by
    rw [proj_gram, real_inner_self_eq_norm_sq]
  rw [hsq]
  nlinarith [h1, h0, sq_nonneg (8 * ‖globalProj (basis (x, ⟨(i, j), h⟩))‖ - 1)]

/-! ## Section 3. The three four-cycles of a symmetric kernel -/

/-- The sum of the three four-cycles of a symmetric kernel on a finite set is at least three
    times the sum of the fourth powers of its diagonal. -/
theorem fourCycle_lower {ι : Type*} [Fintype ι] (g : ι → ι → ℝ) (hg : ∀ a b, g a b = g b a) :
    3 * ∑ q, g q q ^ 4 ≤ ∑ q, ∑ p, ∑ u, ∑ w,
      (g q p * g p u * g u w * g q w + g q p * g p w * g u w * g q u +
        g q u * g p u * g p w * g q w) := by
  have hd (q : ι) : g q q ^ 4 ≤ ∑ u, (∑ p, g q p * g p u) ^ 2 := by
    have h1 : g q q * g q q ≤ ∑ p, g q p * g p q :=
      Finset.single_le_sum (f := fun p ↦ g q p * g p q)
        (fun p _ ↦ by rw [hg p q]; exact mul_self_nonneg _) (Finset.mem_univ q)
    have h2 : (g q q * g q q) ^ 2 ≤ (∑ p, g q p * g p q) ^ 2 :=
      pow_le_pow_left₀ (mul_self_nonneg _) h1 2
    have h3 : (∑ p, g q p * g p q) ^ 2 ≤ ∑ u, (∑ p, g q p * g p u) ^ 2 :=
      Finset.single_le_sum (f := fun u ↦ (∑ p, g q p * g p u) ^ 2)
        (fun u _ ↦ sq_nonneg _) (Finset.mem_univ q)
    calc g q q ^ 4 = (g q q * g q q) ^ 2 := by ring
      _ ≤ (∑ p, g q p * g p q) ^ 2 := h2
      _ ≤ ∑ u, (∑ p, g q p * g p u) ^ 2 := h3
  have hsum : ∑ q, g q q ^ 4 ≤ ∑ q, ∑ u, (∑ p, g q p * g p u) ^ 2 :=
    Finset.sum_le_sum fun q _ ↦ hd q
  have s1 : ∑ q, ∑ p, ∑ u, ∑ w, g q p * g p u * g u w * g q w =
      ∑ q, ∑ u, (∑ p, g q p * g p u) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hg w u]
    ring
  have s2 : ∑ q, ∑ p, ∑ u, ∑ w, g q p * g p w * g u w * g q u =
      ∑ q, ∑ u, (∑ p, g q p * g p u) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have e : ∑ p, ∑ u, ∑ w, g q p * g p w * g u w * g q u =
        ∑ w, ∑ p, ∑ u, g q p * g p w * g u w * g q u :=
      calc ∑ p, ∑ u, ∑ w, g q p * g p w * g u w * g q u
          = ∑ p, ∑ w, ∑ u, g q p * g p w * g u w * g q u :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = ∑ w, ∑ p, ∑ u, g q p * g p w * g u w * g q u := Finset.sum_comm
    rw [e]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have s3 : ∑ q, ∑ p, ∑ u, ∑ w, g q u * g p u * g p w * g q w =
      ∑ q, ∑ u, (∑ p, g q p * g p u) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hg u p, hg w p]
    ring
  simp only [Finset.sum_add_distrib]
  rw [s1, s2, s3]
  linarith

/-- The floor of the kernel of four cubes at four equal displacements. -/
def oneCubeFloor : ℝ := (48 ^ 4 : ℝ)⁻¹ * (9 * (24 * (1 / 64) ^ 4))

theorem oneCubeFloor_pos : 0 < oneCubeFloor := by
  unfold oneCubeFloor
  positivity

/-- **The kernel of four cubes at one site.** At four equal displacements the kernel of four
    cubes is at least `oneCubeFloor`. -/
theorem quadKernel_same (x : SiteZ4) : oneCubeFloor ≤ quadKernel x x x x := by
  let g (q p : CubeFace4D) := globalProj (basis (cubeFace x q)) (cubeFace x p)
  have hg : ∀ a b, g a b = g b a := fun a b ↦ proj_symm _ _
  have h := fourCycle_lower g hg
  have hd : ∀ q : CubeFace4D, (1 / 64 : ℝ) ^ 4 ≤ g q q ^ 4 := fun q ↦
    pow_le_pow_left₀ (by norm_num) (proj_diag_lower _) 4
  have hs : (24 : ℝ) * (1 / 64) ^ 4 ≤ ∑ q : CubeFace4D, g q q ^ 4 := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun q _ ↦ hd q)
    rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    norm_num
  have e : quadKernel x x x x = (48 ^ 4 : ℝ)⁻¹ * (3 * ∑ q, ∑ p, ∑ u, ∑ w,
      (g q p * g p u * g u w * g q w + g q p * g p w * g u w * g q u +
        g q u * g p u * g p w * g q w)) := by
    unfold quadKernel
    congr 1
    simp only [quad, g, Finset.mul_sum]
  rw [e]
  unfold oneCubeFloor
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-! ## Section 4. The fourth cumulant of the cube field at one site -/

/-- **The fourth cumulant of one cube on the power window.** For `T ≥ 2` with
    `4 quadPrice ≤ T oneCubeFloor²`, an even side `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`: `β⁴` times the
    fourth cumulant of the cube field at one site is at least `oneCubeFloor / 2`. -/
theorem one_cube_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β)
    (hq : 4 * quadPrice ≤ T * oneCubeFloor ^ 2) (z : S) :
    oneCubeFloor / 2 ≤ β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun _ ↦ z) := by
  have h00 : infNormZ4 (0 : SiteZ4) = 0 := by simp [infNormZ4]
  have h := all_quads he hm hT hM hb z (x := fun _ ↦ 0)
    (fun _ ↦ by rw [h00]; omega)
  simp only [atSite_zero] at h
  have hk := quadKernel_same (0 : SiteZ4)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hf := oneCubeFloor_pos
  obtain ⟨X, hX⟩ : ∃ X : ℝ, β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun _ ↦ z) = X := ⟨_, rfl⟩
  rw [hX] at h ⊢
  have h4 : (T : ℝ) * (4 * (X - quadKernel 0 0 0 0) ^ 2) ≤ (T : ℝ) * oneCubeFloor ^ 2 := by
    linarith
  have h5 : (2 * (X - quadKernel 0 0 0 0)) ^ 2 ≤ oneCubeFloor ^ 2 := by
    have := le_of_mul_le_mul_left h4 hT0
    linarith
  have h6 := (abs_le_of_sq_le_sq' h5 hf.le).1
  linarith

/-! ## Section 5. Along the rungs -/

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc k + 1 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih h1
      _ = 2 ^ (k + 1) := by ring

/-- The sides of the tori of the rungs: twice a number at least two, and at least the rung. -/
theorem torus_sizes (M₁ : ℕ) [NeZero M₁] (Ks : ℕ → ℕ) {n C : ℕ} (hn : 1 ≤ n) (hC : C ≤ n) :
    2 ≤ 2 ^ Ks n * base M₁ n ∧ C ≤ torus M₁ Ks n := by
  have hM1 : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M₁)
  have hB : 2 ^ n ≤ base M₁ n := Nat.le_mul_of_pos_right _ hM1
  have hK : 1 ≤ 2 ^ Ks n := Nat.one_le_two_pow
  have hX : base M₁ n ≤ 2 ^ Ks n * base M₁ n := Nat.le_mul_of_pos_left _ hK
  have h22 : 2 ≤ 2 ^ n :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  refine ⟨h22.trans (hB.trans hX), ?_⟩
  exact hC.trans ((le_two_pow n).trans (hB.trans (hX.trans
    (Nat.le_mul_of_pos_left _ (by norm_num)))))

/-- **The law of four cubes along the rungs.** For every sequence of couplings that tends to
    infinity and every `T ≥ 2`: at every large rung, on the torus of the rung, the law of
    four cubes holds at all displacements of sup norm below `8 T`. -/
theorem quad_along (M₁ : ℕ) [NeZero M₁] (Ks : ℕ → ℕ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hT : 2 ≤ T) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Site4D (cube4 (torus M₁ Ks n))) (x : Fin 4 → SiteZ4),
      (∀ i, infNormZ4 (x i) + 1 ≤ 8 * T) →
      (T : ℝ) * (b n ^ 4 * kap4 (b n) (cube4 (torus M₁ Ks n)) (plaqCubeCellField χ)
        (fun i ↦ atSite z (x i)) - quadKernel (x 0) (x 1) (x 2) (x 3)) ^ 2 ≤ quadPrice := by
  have h1 : ∀ᶠ n in atTop, (T : ℝ) ^ 300 ≤ b n := hb.eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop (16 * T ^ 36), eventually_ge_atTop 1]
    with n hn1 hn2 hn3 z x hx
  obtain ⟨hm, hM⟩ := torus_sizes M₁ Ks hn3 hn2
  exact all_quads (M := torus M₁ Ks n) rfl hm hT hM hn1 z hx

/-- **The fourth cumulant of one cube along the rungs.** For every sequence of couplings that
    tends to infinity: at every large rung, `β⁴` times the fourth cumulant of the cube field
    at one site of the torus of the rung is at least `oneCubeFloor / 2`. -/
theorem one_cube_fourth_along (M₁ : ℕ) [NeZero M₁] (Ks : ℕ → ℕ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Site4D (cube4 (torus M₁ Ks n)),
      oneCubeFloor / 2 ≤ b n ^ 4 * kap4 (b n) (cube4 (torus M₁ Ks n))
        (plaqCubeCellField χ) (fun _ ↦ z) := by
  obtain ⟨T, hT2, hTq⟩ : ∃ T : ℕ, 2 ≤ T ∧ 4 * quadPrice ≤ T * oneCubeFloor ^ 2 := by
    have hpos : 0 < oneCubeFloor ^ 2 := pow_pos oneCubeFloor_pos 2
    obtain ⟨n, hn⟩ := exists_nat_ge (4 * quadPrice / oneCubeFloor ^ 2)
    refine ⟨n + 2, by omega, ?_⟩
    have h : 4 * quadPrice ≤ n * oneCubeFloor ^ 2 := (div_le_iff₀ hpos).mp hn
    push_cast
    nlinarith
  have h1 : ∀ᶠ n in atTop, (T : ℝ) ^ 300 ≤ b n := hb.eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop (16 * T ^ 36), eventually_ge_atTop 1]
    with n hn1 hn2 hn3 z
  obtain ⟨hm, hM⟩ := torus_sizes M₁ Ks hn3 hn2
  exact one_cube_fourth (M := torus M₁ Ks n) rfl hm hT2 hM hn1 hTq z

/-- **The fourth cumulant of one cube along every faithful two-loop schedule.** For every
    faithful carrier `F` of SU(2), every start `b₀` at least twice the one-loop slope and every
    correction `e` at least minus the slope that tends to zero: at every large rung of the
    two-loop schedule, `β⁴` times the fourth cumulant of the cube field at one site of the
    torus of the rung is at least `oneCubeFloor / 2`. -/
theorem one_cube_fourth_twoLoop {d' : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier SU2Group d')
    (M₁ : ℕ) [NeZero M₁] (Ks : ℕ → ℕ) {b₀ : ℝ} {e : ℕ → ℝ}
    (hb₀ : 2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ b₀)
    (he : ∀ n : ℕ, -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ e n)
    (he0 : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Site4D (cube4 (torus M₁ Ks n)),
      oneCubeFloor / 2 ≤
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F b₀ e n ^ 4 *
          kap4 (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F b₀ e n)
            (cube4 (torus M₁ Ks n)) (plaqCubeCellField χ) (fun _ ↦ z) :=
  one_cube_fourth_along M₁ Ks
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule_subseq_asymptotics
      F (ℓ_conf := 1) one_pos (M₀ := 1) one_pos hb₀ he he0 (ν := id) strictMono_id).2.2.1

end

end Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D
