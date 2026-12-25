/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CornerBilinearsOfTheUnitCubeOfSU2AsPairsOfSignedCurrentsInTheAxialChart4D
import Aperanton.WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D
import Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D

/-!
# The pair of two corner bilinears of SU(2) in one chart and the lattice projection

Namespace `Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of SU(2) on an even torus; the scaled bilinear curvature `cornerBil β y ε l₁ l₂` of
the two corner plaquettes of two planes at one corner of the unit cube at a site (the summands
of the pseudoscalar field and of the off-diagonal stress components, root 2494); the covariance
`lawCov β F H = dot β F H - mean β F * mean β H` of two functions under the law; the entries
`entry x q p` of the lattice projection onto closed two-forms between a face `q` of the cube at
the origin and a face `p` of the cube at the displacement `x` (root 1788).

## What it proves

* `lawCov_add_left`, `lawCov_add_right`, `lawCov_sum`, `lawCov_sq_le`: the covariance is
  additive in each argument, the covariance of two sums over the three colours is the double
  sum, and its square is at most four times the product of the two second moments.
* `cube_site`, `cube_box`: the corners of the unit cube at a site of the chart are sites of the
  chart, inside its box and one step inside the torus.
* `cornerBil_pair`: `cornerBil` is the sum over the colours of the signed pairs of its two
  faces in the frame of the chart, up to a function of second moment `cornerPrice β r`.
* `corr_entry`: the mean of a signed pair of a face of the cube at `x` and a face of the cube at
  the origin is twice the entry of the lattice projection, within `√(freeError β r K)`.
* `bilinear_pair`: THE PAIR OF TWO CORNER BILINEARS. For a corner `ε` of the cube at the
  displacement `x` with two different planes `l₁`, `l₂` and a corner `ε'` of the cube at the
  origin with two different planes `k₁`, `k₂`:

      |lawCov (cornerBil at x) (cornerBil at 0) -
        12 (entry x k₁' l₂' * entry x k₂' l₁' + entry x k₁' l₁' * entry x k₂' l₂')| ≤
          bilPairCost β r K,

  with `kᵢ'`, `lᵢ'` the faces of the two cubes in those planes at those corners.

## The constants at the values their hypotheses force

The factor `12` is the three colours times the two squares of the factor `2` of `corr_entry`;
with `l₁ = l₂` and `k₁ = k₂` (not admitted here) the right side would be `24 entry²`, sixteen
times the `(3 / 2) entry²` of two plaquette energies (root 1788), the bilinear of a plaquette
with itself being four times its energy at the leading order. `bilPairCost β r K` is three times
the square root of the price of the Wick estimate for four currents of one colour, six times
that of two colours (root 2501), six times `√(freeError β r K) (√productPrice + 2)` and two
terms with the square root of the frame price `cornerPrice β r = 9 · 256 · (8 (2 r + 4) + 5)² ·
thirdBound / β`: of the orders `K^(-1/2)`, `K² r / √β` and `r / √β`. It is small on the window
of root 1800 (`K = T⁷`, `r` of the order `T³⁶`, `β ≥ T³⁰⁰`) and on no window with `β` below a
power of `K`.

## The controls

The entries are at most `1` in size (`entry_bound`), so the main term is at most `24`. The
hypothesis `infNormZ4 x + 1 ≤ 2 d` with `2 d + 2 K + 1 < r` admits `x = 0`: there the two cubes
are one, the entries are the entries of the projection between the faces of one cube, and the
statement is the covariance of two corner bilinears of one cube.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42. The covariance of two pseudoscalar fields
and of two off-diagonal stress components at the scale of the lattice is a sum over the corners
and the planes of the covariances held here. It concludes no clause of the tower statement.
-/

namespace Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (Face Plane basis globalProj basis_bound global_norm basis_norm)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (liftFace freeError free_pair planeTile tile_offset)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D (index)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D (inBox4D)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D
  (displaced entry tile_at origin_face entry_bound)
open Aperanton.GaugeCurvatureDualAndStress4D
  (curvBilinear orientedCornerPlaq continuous_orientedCornerPlaq)
open Aperanton.CornerBilinearsOfTheUnitCubeAsPairsOfSignedCurrents4D
  (baseCorner base_left base_right corner_pair)
open Aperanton.WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D
  (four_current four_current_cross tripleContactPrice crossContactPrice)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r d K m : ℕ} {β : ℝ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N

/-! ## Section 1. The covariance of two functions under Wilson's law -/

/-- The covariance of two functions under Wilson's law. -/
def lawCov (β : ℝ) (F H : Ω → ℝ) := dot β F H - mean β F * mean β H

theorem lawCov_add_left {F G H : Ω → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) :
    lawCov β (fun U ↦ F U + G U) H = lawCov β F H + lawCov β G H := by
  have i₁ : Integrable (fun U ↦ F U * H U) (law M β) := integrable β (hF.mul hH)
  have i₂ : Integrable (fun U ↦ G U * H U) (law M β) := integrable β (hG.mul hH)
  have d₁ : dot β (fun U ↦ F U + G U) H = dot β F H + dot β G H := by
    have e : (fun U ↦ (F U + G U) * H U) = fun U ↦ F U * H U + G U * H U := by
      funext U
      ring
    change (∫ U, (F U + G U) * H U ∂law M β) = _
    rw [e]
    exact integral_add i₁ i₂
  have m₁ : mean β (fun U ↦ F U + G U) = mean β F + mean β G :=
    integral_add (integrable β hF) (integrable β hG)
  unfold lawCov
  rw [d₁,m₁]
  ring

theorem lawCov_add_right {F G H : Ω → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) :
    lawCov β F (fun U ↦ G U + H U) = lawCov β F G + lawCov β F H := by
  have i₁ : Integrable (fun U ↦ F U * G U) (law M β) := integrable β (hF.mul hG)
  have i₂ : Integrable (fun U ↦ F U * H U) (law M β) := integrable β (hF.mul hH)
  have d₁ : dot β F (fun U ↦ G U + H U) = dot β F G + dot β F H := by
    have e : (fun U ↦ F U * (G U + H U)) = fun U ↦ F U * G U + F U * H U := by
      funext U
      ring
    change (∫ U, F U * (G U + H U) ∂law M β) = _
    rw [e]
    exact integral_add i₁ i₂
  have m₁ : mean β (fun U ↦ G U + H U) = mean β G + mean β H :=
    integral_add (integrable β hG) (integrable β hH)
  unfold lawCov
  rw [d₁,m₁]
  ring

theorem lawCov_sum_left {F : Fin 3 → Ω → ℝ} {H : Ω → ℝ} (hF : ∀ i, Continuous (F i))
    (hH : Continuous H) : lawCov β (fun U ↦ ∑ i, F i U) H = ∑ i, lawCov β (F i) H := by
  have e : (fun U ↦ ∑ i, F i U) = fun U ↦ F 0 U + F 1 U + F 2 U := by
    funext U
    rw [Fin.sum_univ_three]
  have h01 : Continuous (fun U ↦ F 0 U + F 1 U) := (hF 0).add (hF 1)
  rw [e,lawCov_add_left h01 (hF 2) hH,lawCov_add_left (hF 0) (hF 1) hH,Fin.sum_univ_three]

theorem lawCov_sum_right {F : Ω → ℝ} {H : Fin 3 → Ω → ℝ} (hF : Continuous F)
    (hH : ∀ j, Continuous (H j)) :
    lawCov β F (fun U ↦ ∑ j, H j U) = ∑ j, lawCov β F (H j) := by
  have e : (fun U ↦ ∑ j, H j U) = fun U ↦ H 0 U + H 1 U + H 2 U := by
    funext U
    rw [Fin.sum_univ_three]
  have h01 : Continuous (fun U ↦ H 0 U + H 1 U) := (hH 0).add (hH 1)
  rw [e,lawCov_add_right hF h01 (hH 2),lawCov_add_right hF (hH 0) (hH 1),Fin.sum_univ_three]

/-- The covariance of two sums over the three colours. -/
theorem lawCov_sum {F H : Fin 3 → Ω → ℝ} (hF : ∀ i, Continuous (F i))
    (hH : ∀ j, Continuous (H j)) :
    lawCov β (fun U ↦ ∑ i, F i U) (fun U ↦ ∑ j, H j U) =
      ∑ i, ∑ j, lawCov β (F i) (H j) := by
  rw [lawCov_sum_left hF (continuous_finsetSum _ fun j _ ↦ hH j)]
  exact Finset.sum_congr rfl fun i _ ↦ lawCov_sum_right (hF i) hH

/-- The square of a covariance is at most four times the product of the second moments. -/
theorem lawCov_sq_le {F H : Ω → ℝ} {a b : ℝ} (hF : SqCost β a F) (hH : SqCost β b H) :
    lawCov β F H ^ 2 ≤ 4 * (a * b) := by
  have h₁ := dot_bound hF hH
  have h₂ := cost_mean hF
  have h₃ := cost_mean hH
  have h₄ : (mean β F * mean β H) ^ 2 ≤ a * b := by
    rw [mul_pow]
    exact mul_le_mul h₂ h₃ (sq_nonneg _) hF.nonneg
  unfold lawCov
  linarith only [h₁,h₄,sq_nonneg (dot β F H + mean β F * mean β H)]

/-- A number whose square is at most `b` is at most `√b` in size. -/
theorem abs_le_sqrt {x b : ℝ} (h : x ^ 2 ≤ b) : |x| ≤ Real.sqrt b :=
  (Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt h)

/-- Two products of numbers that are close to twice two others. -/
theorem prod_close {u w e f s B : ℝ} (hu : |u - 2 * e| ≤ s) (hw : |w - 2 * f| ≤ s)
    (hB : |w| ≤ B) (he : |e| ≤ 1) : |u * w - 4 * (e * f)| ≤ s * (B + 2) := by
  have hs : 0 ≤ s := (abs_nonneg _).trans hu
  have e1 : u * w - 4 * (e * f) = (u - 2 * e) * w + 2 * (e * (w - 2 * f)) := by ring
  have h1 : |(u - 2 * e) * w| ≤ s * B := by
    rw [abs_mul]
    exact mul_le_mul hu hB (abs_nonneg _) hs
  have h2 : |2 * (e * (w - 2 * f))| ≤ 2 * (1 * s) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul he hw (abs_nonneg _) zero_le_one)
      (by norm_num)
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1,h2]

/-! ## Section 2. The cube at a site of the chart -/

/-- The corner `η` of the unit cube as a site of `ℤ⁴`. -/
def cornerOffset (η : Fin 4 → Bool) : SiteZ4 := fun i ↦ if η i then 1 else 0

omit [NeZero M] in
/-- A corner of the unit cube at a site of the chart is a site of the chart. -/
theorem cube_site (z : S) (y : SiteZ4) (η : Fin 4 → Bool) :
    cubeShiftSite (atSite z y) η = atSite z (y + cornerOffset η) := by
  funext i
  rw [cubeShiftSite_apply]
  unfold atSite
  cases h : η i
  · simp [cornerOffset,h]
  · simp [cornerOffset,h,add_assoc]

theorem corner_bound (η : Fin 4 → Bool) : infNormZ4 (cornerOffset η) ≤ 1 := by
  refine Finset.sup_le fun i _ ↦ ?_
  unfold cornerOffset
  split <;> simp

omit [NeZero M] in
/-- The corners of the unit cube at a site of the chart lie in the box of the chart and one
step inside the torus. -/
theorem cube_box (hM : width r ≤ M) (z : S) {y : SiteZ4} (hy : infNormZ4 y + 1 ≤ r)
    (η : Fin 4 → Bool) (i : Fin 4) :
    ((cubeShiftSite (atSite z y) η + chart r z) i).val < width r ∧
      ((cubeShiftSite (atSite z y) η + chart r z) i).val + 1 < M := by
  rw [cube_site]
  have h : infNormZ4 (y + cornerOffset η) ≤ r :=
    (norm_add _ _).trans (by have := corner_bound η; omega)
  exact (chart_bounds hM z h i).2

/-! ## Section 3. The corner bilinear as a sum of signed pairs of the chart -/

/-- The face of the unit cube in the plane `l` that contains the corner `ε`. -/
def cornerFace (ε : Fin 4 → Bool) (l : Plane) : CubeFace4D :=
  ⟨(baseCorner ε l.1.1 l.1.2,l),base_left ε (ne_of_lt l.2),base_right ε l.1.1 l.1.2⟩

/-- The scaled bilinear curvature of the two corner plaquettes of two planes at one corner of
the unit cube at a site. -/
def cornerBil (β : ℝ) (y : S) (ε : Fin 4 → Bool) (l₁ l₂ : Plane) (U : Ω) : ℝ :=
  β * curvBilinear χ (orientedCornerPlaq U y ε l₁.1.1 l₁.1.2)
    (orientedCornerPlaq U y ε l₂.1.1 l₂.1.2)

omit [NeZero M] in
theorem cornerBil_cont (β : ℝ) (y : S) (ε : Fin 4 → Bool) (l₁ l₂ : Plane) :
    Continuous (cornerBil β y ε l₁ l₂) := by
  have h₁ := continuous_orientedCornerPlaq (G := G₂) y ε l₁.1.1 l₁.1.2
  have h₂ := continuous_orientedCornerPlaq (G := G₂) y ε l₂.1.1 l₂.1.2
  have hc := continuous_charPlaq G₂ su2FundRep
  unfold cornerBil curvBilinear
  exact continuous_const.mul ((hc.comp (h₁.inv.mul h₂)).sub (hc.comp (h₁.mul h₂)))

/-- The second moment of the frame error of one corner bilinear. -/
def cornerPrice (β : ℝ) (r : ℕ) := 9 * (256 * lengthBound (width r) ^ 2 * thirdBound / β)

/-- **The corner bilinear is the sum over the colours of the signed pairs of its two faces** in
the frame of the chart, up to a function of small second moment. -/
theorem cornerBil_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (z : S) {y : SiteZ4} (hy : infNormZ4 y + 1 ≤ r) (ε : Fin 4 → Bool) {l₁ l₂ : Plane}
    (hl : l₂ ≠ l₁) :
    SqCost β (cornerPrice β r)
      (fun U ↦ cornerBil β (atSite z y) ε l₁ l₂ U -
        ∑ i, pair β (frame (chart r z)) i (tile (atSite z y) (cornerFace ε l₁))
          (tile (atSite z y) (cornerFace ε l₂)) U) :=
  corner_pair he hm hb (chart r z) (atSite z y) ε l₁.2 l₂.2
    (fun h ↦ hl (Subtype.ext h))
    (fun η i ↦ (cube_box hM z hy η i).1) (fun η i ↦ (cube_box hM z hy η i).2)

/-! ## Section 4. The mean of a signed pair and the lattice projection -/

/-- The mean of the signed pair of a face of the cube at `x` and a face of the cube at the
origin is twice the entry of the lattice projection. -/
theorem corr_entry (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) (j : Fin 3) (q p : CubeFace4D) :
    |corr β (frame (chart r z)) j (tile (atSite z x) p) (tile z q) - 2 * entry x q p| ≤
      Real.sqrt (freeError β r K) := by
  have hp : (displaced x p).1 ∈ boxZ4 (2 * d) := by
    apply (mem_boxZ4_iff _ _).mpr
    exact (norm_add _ _).trans ((Nat.add_le_add_right (offset_bound p) _).trans (by omega))
  rw [corr_swap,origin_face,tile_at]
  exact abs_le_sqrt (free_pair he hm hb hM hK hr ht z j (q := index q)
    ((offset_bound q).trans_lt (by omega)) (p := displaced x p) hp)

omit [NeZero M] in
/-- The faces of the cube at a displacement inside the inner box lie in the box of the chart. -/
theorem far_box (hM : width r ≤ M) (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d)
    (hr : 2 * d + 1 ≤ r) (u : CubeFace4D) :
    inBox4D (width r) ((tile (atSite z x) u).1 + chart r z) := by
  rw [tile_at]
  exact local_box (d := d) hM z u ((mem_boxZ4_iff _ _).mpr (by omega)) hr

omit [NeZero M] in
/-- The faces of the cube at the origin lie in the box of the chart. -/
theorem near_box (hM : width r ≤ M) (z : S) (hr : 2 * d + 1 ≤ r) (u : CubeFace4D) :
    inBox4D (width r) ((tile z u).1 + chart r z) := by
  rw [← moved_zero]
  exact local_box (d := d) hM z u ((mem_boxZ4_iff _ _).mpr (by simp [infNormZ4])) hr

/-! ## Section 5. The pair of two corner bilinears -/

/-- The cost of the pair of two corner bilinears. -/
def bilPairCost (β : ℝ) (r K : ℕ) :=
  3 * Real.sqrt (tripleContactPrice β r K) + 6 * Real.sqrt (crossContactPrice β r K) +
    6 * (Real.sqrt (freeError β r K) * (Real.sqrt productPrice + 2)) +
    (Real.sqrt (4 * (cornerPrice β r * (9 * productPrice))) +
      Real.sqrt (4 * (2 * (9 * productPrice + cornerPrice β r) * cornerPrice β r)))

/-- The sum of the signed pairs of two faces over the three colours has a bounded second
moment. -/
theorem pairSum_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (p q : P) :
    SqCost β (9 * productPrice) (fun U ↦ ∑ i, pair β (frame v) i p q U) := by
  have hs := SqCost.sum (Finset.univ : Finset (Fin 3)) (X := fun i ↦ pair β (frame v) i p q)
    fun i _ ↦ pair_cost he hm hb (frame_cont v) i p q
  refine hs.mono (le_of_eq ?_)
  rw [Finset.card_univ,Fintype.card_fin]
  push_cast
  ring

/-- **The pair of two corner bilinears of SU(2) in one chart.** -/
theorem bilinear_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) (ε ε' : Fin 4 → Bool)
    {l₁ l₂ k₁ k₂ : Plane} (hl : l₂ ≠ l₁) (hk : k₂ ≠ k₁) :
    |lawCov β (cornerBil β (atSite z x) ε l₁ l₂) (cornerBil β z ε' k₁ k₂) -
      12 * (entry x (cornerFace ε' k₁) (cornerFace ε l₂) *
          entry x (cornerFace ε' k₂) (cornerFace ε l₁) +
        entry x (cornerFace ε' k₁) (cornerFace ε l₁) *
          entry x (cornerFace ε' k₂) (cornerFace ε l₂))| ≤ bilPairCost β r K := by
  let v := chart r z
  let a := tile (atSite z x) (cornerFace ε l₁)
  let b := tile (atSite z x) (cornerFace ε l₂)
  let c := tile z (cornerFace ε' k₁)
  let t := tile z (cornerFace ε' k₂)
  -- the faces in the box of the chart
  have ha : inBox4D (width r) (a.1 + v) := far_box hM z hx (by omega) _
  have hb' : inBox4D (width r) (b.1 + v) := far_box hM z hx (by omega) _
  have hc : inBox4D (width r) (c.1 + v) := near_box (d := d) hM z (by omega) _
  have hx0 : (0 : SiteZ4) ∈ boxZ4 (2 * d) := (mem_boxZ4_iff _ _).mpr (by simp [infNormZ4])
  -- the numbers of the statement
  let D (i j : Fin 3) : ℝ := dot β (pair β (frame v) i a b) (pair β (frame v) j c t)
  let kab (i : Fin 3) : ℝ := corr β (frame v) i a b
  let kct (j : Fin 3) : ℝ := corr β (frame v) j c t
  let kbc (j : Fin 3) : ℝ := corr β (frame v) j b c
  let kat (j : Fin 3) : ℝ := corr β (frame v) j a t
  let kac (j : Fin 3) : ℝ := corr β (frame v) j a c
  let kbt (j : Fin 3) : ℝ := corr β (frame v) j b t
  let ebc : ℝ := entry x (cornerFace ε' k₁) (cornerFace ε l₂)
  let eat : ℝ := entry x (cornerFace ε' k₂) (cornerFace ε l₁)
  let eac : ℝ := entry x (cornerFace ε' k₁) (cornerFace ε l₁)
  let ebt : ℝ := entry x (cornerFace ε' k₂) (cornerFace ε l₂)
  let sT : ℝ := Real.sqrt (tripleContactPrice β r K)
  let sC : ℝ := Real.sqrt (crossContactPrice β r K)
  let sF : ℝ := Real.sqrt (freeError β r K)
  let sP : ℝ := Real.sqrt productPrice
  -- the Wick estimate for one colour and for two
  have hW (j : Fin 3) : |D j j - kab j * kct j - kbc j * kat j - kac j * kbt j| ≤ sT := by
    have h := four_current he hm hb hM hK hr ht z j (cornerFace ε' k₂) hx0 ha hb' hc
    rw [moved_zero] at h
    exact abs_le_sqrt h
  have hX (i j : Fin 3) (hij : i ≠ j) : |D i j - kab i * kct j| ≤ sC := by
    have h := four_current_cross he hm hb hM hK hr ht z hij (cornerFace ε' k₂) hx0 ha hb' hc
    rw [moved_zero] at h
    exact abs_le_sqrt h
  -- the four means against the lattice projection
  have fbc (j : Fin 3) : |kbc j - 2 * ebc| ≤ sF := corr_entry he hm hb hM hK hr ht z hx j _ _
  have fat (j : Fin 3) : |kat j - 2 * eat| ≤ sF := corr_entry he hm hb hM hK hr ht z hx j _ _
  have fac (j : Fin 3) : |kac j - 2 * eac| ≤ sF := corr_entry he hm hb hM hK hr ht z hx j _ _
  have fbt (j : Fin 3) : |kbt j - 2 * ebt| ≤ sF := corr_entry he hm hb hM hK hr ht z hx j _ _
  have bat (j : Fin 3) : |kat j| ≤ sP := abs_le_sqrt (corr_sq he hm hb (frame_cont v) j a t)
  have bbt (j : Fin 3) : |kbt j| ≤ sP := abs_le_sqrt (corr_sq he hm hb (frame_cont v) j b t)
  have hL (j : Fin 3) : |kbc j * kat j + kac j * kbt j - 4 * (ebc * eat + eac * ebt)| ≤
      2 * (sF * (sP + 2)) := by
    have h₁ := prod_close (fbc j) (fat j) (bat j) (entry_bound x _ _)
    have h₂ := prod_close (fac j) (fbt j) (bbt j) (entry_bound x _ _)
    have e1 : kbc j * kat j + kac j * kbt j - 4 * (ebc * eat + eac * ebt) =
        (kbc j * kat j - 4 * (ebc * eat)) + (kac j * kbt j - 4 * (eac * ebt)) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith only [h₁,h₂]
  -- the double sum over the colours
  have hsum : |(∑ i, ∑ j, (D i j - kab i * kct j)) - 12 * (ebc * eat + eac * ebt)| ≤
      3 * sT + 6 * sC + 6 * (sF * (sP + 2)) := by
    have w0 := abs_le.mp (hW 0)
    have w1 := abs_le.mp (hW 1)
    have w2 := abs_le.mp (hW 2)
    have x01 := abs_le.mp (hX 0 1 (by decide))
    have x02 := abs_le.mp (hX 0 2 (by decide))
    have x10 := abs_le.mp (hX 1 0 (by decide))
    have x12 := abs_le.mp (hX 1 2 (by decide))
    have x20 := abs_le.mp (hX 2 0 (by decide))
    have x21 := abs_le.mp (hX 2 1 (by decide))
    have l0 := abs_le.mp (hL 0)
    have l1 := abs_le.mp (hL 1)
    have l2 := abs_le.mp (hL 2)
    simp only [Fin.sum_univ_three]
    rw [abs_le]
    constructor
    · linarith only [w0.1,w1.1,w2.1,x01.1,x02.1,x10.1,x12.1,x20.1,x21.1,l0.1,l1.1,l2.1]
    · linarith only [w0.2,w1.2,w2.2,x01.2,x02.2,x10.2,x12.2,x20.2,x21.2,l0.2,l1.2,l2.2]
  -- the two corner bilinears as sums of pairs and errors
  let A (i : Fin 3) : Ω → ℝ := pair β (frame v) i a b
  let C (j : Fin 3) : Ω → ℝ := pair β (frame v) j c t
  have hA (i : Fin 3) : Continuous (A i) := (pair_cost he hm hb (frame_cont v) i a b).1
  have hC (j : Fin 3) : Continuous (C j) := (pair_cost he hm hb (frame_cont v) j c t).1
  let sA : Ω → ℝ := fun U ↦ ∑ i, A i U
  let sCC : Ω → ℝ := fun U ↦ ∑ j, C j U
  have hsA : SqCost β (9 * productPrice) sA := pairSum_cost he hm hb v a b
  have hsCC : SqCost β (9 * productPrice) sCC := pairSum_cost he hm hb v c t
  let B₁ : Ω → ℝ := cornerBil β (atSite z x) ε l₁ l₂
  let B₂ : Ω → ℝ := cornerBil β z ε' k₁ k₂
  have hB₁ : Continuous B₁ := cornerBil_cont β _ ε l₁ l₂
  let E₁ : Ω → ℝ := fun U ↦ B₁ U - sA U
  let E₂ : Ω → ℝ := fun U ↦ B₂ U - sCC U
  have hE₁ : SqCost β (cornerPrice β r) E₁ :=
    cornerBil_pair he hm hb hM z (y := x) (by omega) ε hl
  have h0 : infNormZ4 (0 : SiteZ4) + 1 ≤ r := by
    have h00 := (mem_boxZ4_iff _ _).mp hx0
    omega
  have hE₂ : SqCost β (cornerPrice β r) E₂ := by
    have h := cornerBil_pair he hm hb hM z (y := 0) h0 ε' hk
    rw [atSite_zero] at h
    exact h
  have eB₁ : B₁ = fun U ↦ sA U + E₁ U := by
    funext U
    change B₁ U = sA U + (B₁ U - sA U)
    ring
  have eB₂ : B₂ = fun U ↦ sCC U + E₂ U := by
    funext U
    change B₂ U = sCC U + (B₂ U - sCC U)
    ring
  have hB₁c : SqCost β (2 * (9 * productPrice + cornerPrice β r)) B₁ := by
    have h := hsA.add hE₁
    rwa [← eB₁] at h
  have key : lawCov β B₁ B₂ = lawCov β sA sCC + lawCov β E₁ sCC + lawCov β B₁ E₂ := by
    have e1 : lawCov β B₁ B₂ = lawCov β B₁ sCC + lawCov β B₁ E₂ := by
      have h := lawCov_add_right (β := β) hB₁ hsCC.1 hE₂.1
      rwa [← eB₂] at h
    have e2 : lawCov β B₁ sCC = lawCov β sA sCC + lawCov β E₁ sCC := by
      have h := lawCov_add_left (β := β) hsA.1 hE₁.1 hsCC.1
      rwa [← eB₁] at h
    rw [e1,e2]
  have hmain : lawCov β sA sCC = ∑ i, ∑ j, (D i j - kab i * kct j) := lawCov_sum hA hC
  have h₁ : |lawCov β E₁ sCC| ≤ Real.sqrt (4 * (cornerPrice β r * (9 * productPrice))) :=
    abs_le_sqrt (lawCov_sq_le hE₁ hsCC)
  have h₂ : |lawCov β B₁ E₂| ≤
      Real.sqrt (4 * (2 * (9 * productPrice + cornerPrice β r) * cornerPrice β r)) :=
    abs_le_sqrt (lawCov_sq_le hB₁c hE₂)
  change |lawCov β B₁ B₂ - 12 * (ebc * eat + eac * ebt)| ≤ _
  have e3 : lawCov β B₁ B₂ - 12 * (ebc * eat + eac * ebt) =
      ((∑ i, ∑ j, (D i j - kab i * kct j)) - 12 * (ebc * eat + eac * ebt)) +
        lawCov β E₁ sCC + lawCov β B₁ E₂ := by
    rw [key,hmain]
    ring
  rw [e3]
  have hfin := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hsum h₁)) h₂)
  refine hfin.trans (le_of_eq ?_)
  unfold bilPairCost sT sC sF sP
  ring

end

end Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D
