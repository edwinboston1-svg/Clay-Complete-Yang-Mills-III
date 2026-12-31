/-
  Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D
  The lower side of the stiffness of the integrated slice on a mode. If the fine weight is
  midpoint convex along the block variable of a mode with the curvature `lam` of the mode, the
  stiffness of the marginal under the block kernel of sharpness `α` is at least
  `α lam / (α + lam)` on that mode: the curvature of the mode minus the error
  `lam² / (α + lam)`. The kernel's term adds its own sharpness to the modulus of the fibre
  along the mode by an identity and one Cauchy-Schwarz.
-/
import Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D
import Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

set_option linter.style.header false

/-!
# The stiffness of the integrated slice on a mode is at least the Schur value

## What it binds

The box mean `boxProbExpect` of the chart boxes, the block kernel `blockKernelPotential` with
its block variable `blockVariable` (root 984), the lower side of the stiffness under a general
midpoint modulus of the fibre potential (root 996,
`blockKernel_stiffness_lower_of_general_modulus`).

## What the module proves

* `SVM0` (`schurValue_eq`, `schurValue_ge`, `schurValue_le`). THE SCHUR VALUE OF A MODE: for
  `0 < α` and `0 ≤ lam`, `α lam / (α + lam) = lam − lam² / (α + lam)`; it is at least
  `lam − lam² / α` and at most `lam`.
* `SVM1` (`blockVariable_sub`, `blockVariable_sub_sq_le`). The difference of the block variable
  at two points is the pairing of `c` with the difference of the block map, and its square is
  at most `|c|²` times the squared difference of the block map.
* `SVM2` (`blockKernelTerm_midpoint_eq`). THE KERNEL'S TERM HAS AN EXACT MIDPOINT DEFECT: for a
  block map that takes midpoints to midpoints, the term `(α / 2) |y + t c − B x|²` at the
  midpoint is the mean of its two values minus `(α / 8) |B x − B x'|²`.
* `SVM3` (`blockKernel_stiffness_lower_of_mode_modulus`). FROM a midpoint defect
  `(ν / 8) (h x − h x')²` of the fibre potential along the block variable `h` of `c`, `0 < ν`,
  the stiffness `α |c|² − α² Var(h)` is at least `α |c|² − α² / ν`.
* `SVM4` (`blockKernel_fibre_mode_modulus`). THE MODULUS OF THE FIBRE ALONG A MODE: FROM a
  midpoint defect `(μ / 8) (h x − h x')²` of the FINE weight along the block variable, with a
  block map that takes midpoints to midpoints and `|c|² = S > 0`, the fibre potential has the
  defect `((μ + α / S) / 8) (h x − h x')²`.
* `SVM5` (`blockKernel_stiffness_lower_on_mode_of_sum`, `blockKernel_stiffness_lower_on_mode`).
  THE STIFFNESS ON A MODE: under the hypotheses of `SVM4` with `0 ≤ μ`, the stiffness is at
  least `α S − α² S / (μ S + α)`.
* `SVM6` (`blockKernel_stiffness_lower_on_eigenmode_of_sum`,
  `blockKernel_stiffness_lower_on_eigenmode`, `blockKernel_stiffness_lower_on_smooth_mode`).
  THE SCHUR VALUE: with the defect `(lam / S / 8) (h x − h x')²` of the fine weight (the
  curvature `lam` of the mode, `0 ≤ lam`), the stiffness is at least
  `(α lam / (α + lam)) S = (lam − lam² / (α + lam)) S`, and so at least `(lam − lam² / α) S`.

## How it meets the other roots

Root 984 holds the lower side `(κ₀ α / (κ₀ + α)) |c|²` with `κ₀` the SMALLEST curvature of the
fibre potential over all directions of the box; root 996 replaced the scalar `κ₀` by a general
modulus `q` with the constant `L` of the block variable in `√q`. Here the modulus is asked of
the fine weight ALONG ONE BLOCK VARIABLE only, and the constant is computed: the kernel's term
has the exact defect `(α / 8) |B x − B x'|²` (`SVM2`), which is at least
`(α / (8 |c|²)) (h x − h x')²` by Cauchy-Schwarz (`SVM1`), so the fibre has the modulus
`μ + α / |c|²` along the mode and root 996 gives the Schur value. Part (d1) of the rung tool
(Task B1 of the plan of the seven statements) reads `Q_j` on the smooth modes with the error
`lam² / (a_ker + lam)` on a mode of curvature `lam` (the table of the plan's section 3): `SVM6`
is that statement's lower side on a chart box, FROM the convexity of the fine weight along the
block variable of the mode. The upper side is the lift formula (roots 993, 994, 997). The count
read from root 961 stays seven.

## The floor at the lattice's chart density (added 2026-12-09)

* `SVM7` (`modeModulus_of_scalarModulus`). A scalar midpoint modulus `(κ / 8) |x − x'|²` of
  the fine weight and a block map with `Σ_j (B_j x − B_j x')² ≤ Λ |x − x'|²` give the midpoint
  defect along the block variable of every mode at the curvature `lam = κ / Λ`.
* `SVM8` (`blockKernel_stiffness_lower_of_scalarModulus`). With it the stiffness under the
  block kernel is at least the Schur value of `κ / Λ` times `|c|²`.
* `SVM9` (`stapledChart_blockKernel_stiffness_lower`). THE LATTICE'S CHART DENSITY AS THE FINE
  WEIGHT: at `stapledChartNegLogDensity L Nc Nf (a_ker β) β W_bg V`, under the hypotheses of
  its midpoint convexity (the module of the toron backgrounds), the floor of `SVM8` holds with
  `κ = kappaStapledChart L a_ker β`, for every such block map, every `α > 0` and every `c`.
* `SVM10` (added 2026-12-10: `condFluctExpect_toron_chartEvent_variance_le`). THE VARIANCE UNDER
  THE LATTICE'S OWN FIBRE LAW, ON THE CHART EVENT. The exact chart law
  (`condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect`) carries the sharp variance
  bound of a chart box (`boxProbExpect_variance_le_of_midpoint_convex`) to the conditional mean
  `condFluctExpect` of one block step at the coarse field `V`: for every continuous observable
  of the fine field that the gauge moves inside the blocks do not change and that is
  `Λ`-Lipschitz in the chart coordinates, its mean square deviation from its conditional mean,
  on the chart event, is at most the weight of the chart event times
  `Λ² / kappaStapledChart L a_ker β`. No moment hypothesis and no hypothesis on `β` beyond
  `0 ≤ β`.

## Its strength

`SVM3` to `SVM6` take the midpoint defect along the block variable as a hypothesis on the box.
No matrix is inverted and no eigenvector is computed: the mode enters through its block
variable `h = Σ_j c_j B_j` and the number `lam`. `SVM7` to `SVM9` supply that hypothesis from
a scalar modulus, at the curvature `κ / Λ`: the same number on every mode, so a mode softer
than `κ / Λ` gets the floor of `κ / Λ` and a stiffer one gets no more. In `SVM9` the fine
weight is the chart density of the block step at a FIXED coarse field (the stapled kernel is
inside it) and the block kernel is a quadratic coupling of the chart coordinates to an outside
variable: the statement is the stiffness of the chart box under such a coupling. The stiffness
of the lattice's own integrated slice in a coarse link reads the stapled kernel's dependence
on the coarse field in the place of the quadratic coupling (roots 983, 994 hold that form:
the mean curvature of the joint potential minus the variance of its derivative), and the
exact chart law equates box means with the lattice's conditional means on the chart event,
for observables unchanged by the gauge moves inside the blocks, under the chart density
alone.

`SVM10` is that passage for the variance: the term `Var` of the form "mean curvature minus the
variance of the derivative" is bounded on the chart event, under the lattice's own conditional
law, for every observable with a Lipschitz constant in the chart. What the lower side of the
lattice's stiffness reads after it, by name: the Lipschitz constant in the chart of the
derivative of the joint exponent along a lift of a coarse mode (the plan's item (B)), and the
weight of the complement of the chart event under the fibre law (part (c) of the rung tool),
where the deviation is bounded by its supremum.

## The domain of the theorems

Every dimension, every box with `a < b`, every continuous fine weight, every continuous block
map that takes midpoints to midpoints (every linear block map), every sharpness `α > 0`, every
`y`, every time, every `c` with `|c|² > 0`, every `μ ≥ 0` and every `lam ≥ 0`; `SVM3` for
every continuous block map and every `α`. `SVM9`, `SVM10`: every compact connected simple Lie
group, every doubled four-dimensional torus, `0 < a_ker ≤ 1 / (10¹⁷ d²)`, `0 ≤ β`, a background
with small fine plaquettes and wires aligned with the coarse field, a small chart box.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D

noncomputable section

/-! ## Section 0 (`SVM0`). The Schur value of a mode -/

/-- **`SVM0` (`schurValue_eq`).** THE SCHUR VALUE OF A MODE IS THE CURVATURE MINUS THE ERROR:
    for `0 < α` and `0 ≤ lam`, `α lam / (α + lam) = lam − lam² / (α + lam)`. -/
theorem schurValue_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    α * lam / (α + lam) = lam - lam ^ 2 / (α + lam) := by
  have hd : α + lam ≠ 0 := (add_pos_of_pos_of_nonneg hα hlam).ne'
  rw [div_eq_iff hd]
  calc α * lam = lam * (α + lam) - lam ^ 2 := by ring
    _ = lam * (α + lam) - lam ^ 2 / (α + lam) * (α + lam) := by
        rw [div_mul_cancel₀ _ hd]
    _ = (lam - lam ^ 2 / (α + lam)) * (α + lam) := by ring

/-- **`SVM0` (`schurValue_ge`).** The Schur value is at least `lam − lam² / α`: on a mode with
    `lam ≤ α` the error is at most `lam² / α`. -/
theorem schurValue_ge {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    lam - lam ^ 2 / α ≤ α * lam / (α + lam) := by
  rw [schurValue_eq hα hlam]
  have h : lam ^ 2 / (α + lam) ≤ lam ^ 2 / α :=
    div_le_div_of_nonneg_left (sq_nonneg lam) hα (by linarith)
  linarith

/-- **`SVM0` (`schurValue_le`).** The Schur value is at most the curvature of the mode. -/
theorem schurValue_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    α * lam / (α + lam) ≤ lam := by
  rw [schurValue_eq hα hlam]
  have h : 0 ≤ lam ^ 2 / (α + lam) :=
    div_nonneg (sq_nonneg lam) (add_pos_of_pos_of_nonneg hα hlam).le
  linarith

/-! ## Section 1 (`SVM1`, `SVM2`). The block variable and the kernel's term at a midpoint -/

/-- **`SVM1` (`blockVariable_sub`).** The difference of the block variable at two points is
    the pairing of `c` with the difference of the block map. -/
theorem blockVariable_sub {D m : ℕ} (B : Fin m → (Fin D → ℝ) → ℝ) (c : Fin m → ℝ)
    (x x' : Fin D → ℝ) :
    blockVariable B c x - blockVariable B c x' = ∑ j : Fin m, c j * (B j x - B j x') := by
  unfold blockVariable
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`SVM1` (`blockVariable_sub_sq_le`).** CAUCHY-SCHWARZ ON A MODE: the squared difference
    of the block variable is at most `|c|²` times the squared difference of the block map. -/
theorem blockVariable_sub_sq_le {D m : ℕ} (B : Fin m → (Fin D → ℝ) → ℝ) (c : Fin m → ℝ)
    (x x' : Fin D → ℝ) :
    (blockVariable B c x - blockVariable B c x') ^ 2 ≤
      (∑ j : Fin m, c j ^ 2) * ∑ j : Fin m, (B j x - B j x') ^ 2 := by
  rw [blockVariable_sub]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun j ↦ B j x - B j x')

/-- **`SVM2` (`blockKernelTerm_midpoint_eq`).** THE KERNEL'S TERM HAS AN EXACT MIDPOINT
    DEFECT: for a block map that takes midpoints to midpoints, the term
    `(α / 2) |y + t c − B x|²` at the midpoint of two points is the mean of its two values
    minus `(α / 8) |B x − B x'|²`. -/
theorem blockKernelTerm_midpoint_eq {D m : ℕ} {B : Fin m → (Fin D → ℝ) → ℝ}
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) (x x' : Fin D → ℝ) :
    (α / 2) * ∑ j : Fin m, (y j + t * c j - B j (fun i ↦ (x i + x' i) / 2)) ^ 2 =
      ((α / 2) * ∑ j : Fin m, (y j + t * c j - B j x) ^ 2 +
        (α / 2) * ∑ j : Fin m, (y j + t * c j - B j x') ^ 2) / 2 -
        (α / 8) * ∑ j : Fin m, (B j x - B j x') ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hBmid j x x']
  ring

/-! ## Section 2 (`SVM3`). The stiffness from a modulus of the fibre along the mode -/

/-- **`SVM3` (`blockKernel_stiffness_lower_of_mode_modulus`).** FROM a midpoint defect
    `(ν / 8) (h x − h x')²` of the fibre potential along the block variable `h` of `c` on the
    box, `0 < ν`, the stiffness `α |c|² − α² Var(h)` of the marginal of the box under the block
    kernel is at least `α |c|² − α² / ν`. -/
theorem blockKernel_stiffness_lower_of_mode_modulus {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W B α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W B α y c t x + blockKernelPotential W B α y c t x') / 2 -
          (ν / 8) * (blockVariable B c x - blockVariable B c x') ^ 2) :
    α * ∑ j : Fin m, c j ^ 2 - α ^ 2 / ν ≤
      α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have hinv : (0 : ℝ) ≤ 1 / ν := (one_div_pos.mpr hν).le
  have hL2 : Real.sqrt (1 / ν) ^ 2 = 1 / ν := Real.sq_sqrt hinv
  have hq : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      0 ≤ ν * (blockVariable B c x - blockVariable B c x') ^ 2 :=
    fun x x' _ _ ↦ mul_nonneg hν.le (sq_nonneg _)
  have hsc' : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W B α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W B α y c t x + blockKernelPotential W B α y c t x') / 2 -
          ν * (blockVariable B c x - blockVariable B c x') ^ 2 / 8 := by
    intro x x' hx hx'
    have h := hsc x x' hx hx'
    linarith
  have hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |blockVariable B c x - blockVariable B c x'| ≤
        Real.sqrt (1 / ν) *
          Real.sqrt (ν * (blockVariable B c x - blockVariable B c x') ^ 2) := by
    intro x x' _ _
    have hprod : (1 / ν) * (ν * (blockVariable B c x - blockVariable B c x') ^ 2) =
        (blockVariable B c x - blockVariable B c x') ^ 2 := by
      rw [← mul_assoc, one_div_mul_cancel hν.ne', one_mul]
    have hEq : Real.sqrt (1 / ν) *
          Real.sqrt (ν * (blockVariable B c x - blockVariable B c x') ^ 2) =
        |blockVariable B c x - blockVariable B c x'| := by
      rw [← Real.sqrt_mul hinv, hprod, Real.sqrt_sq_eq_abs]
    exact hEq.ge
  have hmain := blockKernel_stiffness_lower_of_general_modulus hlt hW hB α y c t
    (L := Real.sqrt (1 / ν))
    (q := fun x x' ↦ ν * (blockVariable B c x - blockVariable B c x') ^ 2) hq hsc' hlip
  rw [hL2, mul_one_div] at hmain
  exact hmain

/-! ## Section 3 (`SVM4`). The modulus of the fibre along a mode -/

/-- **`SVM4` (`blockKernel_fibre_mode_modulus`).** THE MODULUS OF THE FIBRE ALONG A MODE: FROM
    a midpoint defect `(μ / 8) (h x − h x')²` of the fine weight along the block variable `h`
    of `c`, with a block map that takes midpoints to midpoints and `|c|² = S > 0`, the fibre
    potential under the block kernel of sharpness `α > 0` has the midpoint defect
    `((μ + α / S) / 8) (h x − h x')²`. -/
theorem blockKernel_fibre_mode_modulus {a b : ℝ} {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ}
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α μ S : ℝ} (hα : 0 < α) (y c : Fin m → ℝ) (t : ℝ)
    (hSeq : ∑ j : Fin m, c j ^ 2 = S) (hS : 0 < S)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (μ / 8) * (blockVariable B c x - blockVariable B c x') ^ 2)
    (x x' : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) (hx' : ∀ i, x' i ∈ Set.Icc a b) :
    blockKernelPotential W B α y c t (fun i ↦ (x i + x' i) / 2) ≤
      (blockKernelPotential W B α y c t x + blockKernelPotential W B α y c t x') / 2 -
        ((μ + α / S) / 8) * (blockVariable B c x - blockVariable B c x') ^ 2 := by
  have hS0 : S ≠ 0 := hS.ne'
  have hw := hWmod x x' hx hx'
  have hk := blockKernelTerm_midpoint_eq hBmid α y c t x x'
  have hcs := blockVariable_sub_sq_le B c x x'
  rw [hSeq] at hcs
  have h1 := mul_le_mul_of_nonneg_left hcs (div_nonneg hα.le hS.le)
  have h2 : (α / S) * (S * ∑ j : Fin m, (B j x - B j x') ^ 2) =
      α * ∑ j : Fin m, (B j x - B j x') ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ α hS0]
  have hexp : ((μ + α / S) / 8) * (blockVariable B c x - blockVariable B c x') ^ 2 =
      (μ / 8) * (blockVariable B c x - blockVariable B c x') ^ 2 +
        ((α / S) * (blockVariable B c x - blockVariable B c x') ^ 2) / 8 := by ring
  unfold blockKernelPotential
  rw [hk, hexp]
  linarith

/-! ## Section 4 (`SVM5`). The stiffness on a mode -/

/-- **`SVM5` (`blockKernel_stiffness_lower_on_mode_of_sum`).** THE STIFFNESS ON A MODE: FROM a
    midpoint defect `(μ / 8) (h x − h x')²` of the fine weight along the block variable `h` of
    `c`, `0 ≤ μ`, with a block map that takes midpoints to midpoints, `0 < α` and
    `|c|² = S > 0`, the stiffness of the marginal of the box under the block kernel is at
    least `α S − α² S / (μ S + α)`. -/
theorem blockKernel_stiffness_lower_on_mode_of_sum {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α μ S : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) (y c : Fin m → ℝ) (t : ℝ)
    (hSeq : ∑ j : Fin m, c j ^ 2 = S) (hS : 0 < S)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (μ / 8) * (blockVariable B c x - blockVariable B c x') ^ 2) :
    α * S - α ^ 2 * (S / (μ * S + α)) ≤
      α * S -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have hS0 : S ≠ 0 := hS.ne'
  have hν : 0 < μ + α / S := add_pos_of_nonneg_of_pos hμ (div_pos hα hS)
  have hmain := blockKernel_stiffness_lower_of_mode_modulus hlt hW hB α y c t hν
    (fun x x' hx hx' ↦
      blockKernel_fibre_mode_modulus hBmid hα y c t hSeq hS hWmod x x' hx hx')
  have h1 : (μ + α / S) * S = μ * S + α := by
    rw [add_mul, div_mul_cancel₀ α hS0]
  have h2 : μ + α / S = (μ * S + α) / S := eq_div_of_mul_eq hS0 h1
  rw [hSeq, h2, div_div_eq_mul_div, mul_div_assoc] at hmain
  exact hmain

/-- **`SVM5` (`blockKernel_stiffness_lower_on_mode`).** The statement of
    `blockKernel_stiffness_lower_on_mode_of_sum` with `|c|²` written out. -/
theorem blockKernel_stiffness_lower_on_mode {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) (y c : Fin m → ℝ) (t : ℝ)
    (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (μ / 8) * (blockVariable B c x - blockVariable B c x') ^ 2) :
    α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * ((∑ j : Fin m, c j ^ 2) / (μ * (∑ j : Fin m, c j ^ 2) + α)) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) :=
  blockKernel_stiffness_lower_on_mode_of_sum hlt hW hB hBmid hα hμ y c t rfl hS hWmod

/-! ## Section 5 (`SVM6`). The Schur value on a mode of curvature `lam` -/

/-- **`SVM6` (`blockKernel_stiffness_lower_on_eigenmode_of_sum`).** THE SCHUR VALUE: FROM the
    midpoint defect `(lam / S / 8) (h x − h x')²` of the fine weight along the block variable
    `h` of `c` (`lam ≥ 0` the curvature of the mode, `|c|² = S > 0`), with a block map that
    takes midpoints to midpoints and `0 < α`, the stiffness of the marginal of the box under
    the block kernel is at least `(α lam / (α + lam)) S`. -/
theorem blockKernel_stiffness_lower_on_eigenmode_of_sum {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α lam S : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (y c : Fin m → ℝ) (t : ℝ)
    (hSeq : ∑ j : Fin m, c j ^ 2 = S) (hS : 0 < S)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (lam / S / 8) * (blockVariable B c x - blockVariable B c x') ^ 2) :
    α * lam / (α + lam) * S ≤
      α * S -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have hS0 : S ≠ 0 := hS.ne'
  have hmain := blockKernel_stiffness_lower_on_mode_of_sum hlt hW hB hBmid hα
    (div_nonneg hlam hS.le) y c t hSeq hS hWmod
  have hd : lam + α ≠ 0 := (add_pos_of_nonneg_of_pos hlam hα).ne'
  have e1 : α * S - α ^ 2 * (S / (lam + α)) = α * lam * S / (lam + α) := by
    rw [eq_div_iff hd]
    calc (α * S - α ^ 2 * (S / (lam + α))) * (lam + α)
        = α * S * (lam + α) - α ^ 2 * (S / (lam + α) * (lam + α)) := by ring
      _ = α * S * (lam + α) - α ^ 2 * S := by rw [div_mul_cancel₀ S hd]
      _ = α * lam * S := by ring
  have e2 : α * lam / (α + lam) * S = α * lam * S / (lam + α) := by
    rw [add_comm α lam]
    ring
  rw [div_mul_cancel₀ lam hS0, e1, ← e2] at hmain
  exact hmain

/-- **`SVM6` (`blockKernel_stiffness_lower_on_eigenmode`).** THE CURVATURE OF THE MODE MINUS
    THE ERROR: under the hypotheses of `blockKernel_stiffness_lower_on_eigenmode_of_sum` the
    stiffness is at least `(lam − lam² / (α + lam)) |c|²`. -/
theorem blockKernel_stiffness_lower_on_eigenmode {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (y c : Fin m → ℝ) (t : ℝ)
    (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (lam / (∑ j : Fin m, c j ^ 2) / 8) *
          (blockVariable B c x - blockVariable B c x') ^ 2) :
    (lam - lam ^ 2 / (α + lam)) * (∑ j : Fin m, c j ^ 2) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have h := blockKernel_stiffness_lower_on_eigenmode_of_sum hlt hW hB hBmid hα hlam y c t rfl
    hS hWmod
  rw [schurValue_eq hα hlam] at h
  exact h

/-- **`SVM6` (`blockKernel_stiffness_lower_on_smooth_mode`).** ON A SMOOTH MODE THE ERROR IS
    AT MOST `lam² / α`: under the same hypotheses the stiffness is at least
    `(lam − lam² / α) |c|²`. -/
theorem blockKernel_stiffness_lower_on_smooth_mode {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (y c : Fin m → ℝ) (t : ℝ)
    (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (lam / (∑ j : Fin m, c j ^ 2) / 8) *
          (blockVariable B c x - blockVariable B c x') ^ 2) :
    (lam - lam ^ 2 / α) * (∑ j : Fin m, c j ^ 2) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have h := blockKernel_stiffness_lower_on_eigenmode_of_sum hlt hW hB hBmid hα hlam y c t rfl
    hS hWmod
  have h2 := mul_le_mul_of_nonneg_right (schurValue_ge hα hlam) hS.le
  linarith

/-! ## Section 6 (`SVM7`, `SVM8`). The floor FROM a scalar modulus of the fine weight -/

private lemma scalarModulus_mode_aux {κ Λ S T q : ℝ} (hκ : 0 ≤ κ) (hΛ : 0 < Λ) (hS : 0 < S)
    (hq : q ≤ S * Λ * T) : κ / Λ / S / 8 * q ≤ κ / 8 * T := by
  have hc : 0 ≤ κ / Λ / S / 8 :=
    div_nonneg (div_nonneg (div_nonneg hκ hΛ.le) hS.le) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hq hc
  have e : κ / Λ / S / 8 * (S * Λ * T) = κ / Λ * Λ / S * S / 8 * T := by ring
  rw [e, div_mul_cancel₀ κ hΛ.ne', div_mul_cancel₀ κ hS.ne'] at h1
  exact h1

/-- **`SVM7` (`modeModulus_of_scalarModulus`).** FROM A SCALAR MODULUS TO THE MODULUS ALONG A
    MODE: FROM the midpoint defect `(κ / 8) |x − x'|²` of the fine weight on the box, `0 ≤ κ`,
    and a block map with `Σ_j (B_j x − B_j x')² ≤ Λ |x − x'|²`, `0 < Λ`, the fine weight has
    the midpoint defect `(κ / Λ / |c|² / 8) (h x − h x')²` along the block variable `h` of
    every `c` with `|c|² = S > 0`: the hypothesis of `SVM5`, `SVM6` at the curvature
    `lam = κ / Λ`. -/
theorem modeModulus_of_scalarModulus {a b : ℝ} {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} {κ Λ S : ℝ} (hκ : 0 ≤ κ)
    (hΛ : 0 < Λ)
    (hBlip : ∀ x x' : Fin D → ℝ,
      ∑ j : Fin m, (B j x - B j x') ^ 2 ≤ Λ * ∑ i : Fin D, (x i - x' i) ^ 2)
    (c : Fin m → ℝ) (hSeq : ∑ j : Fin m, c j ^ 2 = S) (hS : 0 < S)
    (hWsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (x x' : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) (hx' : ∀ i, x' i ∈ Set.Icc a b) :
    W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
      (κ / Λ / S / 8) * (blockVariable B c x - blockVariable B c x') ^ 2 := by
  have hw := hWsc x x' hx hx'
  have hcs := blockVariable_sub_sq_le B c x x'
  rw [hSeq] at hcs
  have hq : (blockVariable B c x - blockVariable B c x') ^ 2 ≤
      S * Λ * ∑ i : Fin D, (x i - x' i) ^ 2 := by
    refine hcs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBlip x x') hS.le
  have haux := scalarModulus_mode_aux hκ hΛ hS hq
  linarith

/-- **`SVM8` (`blockKernel_stiffness_lower_of_scalarModulus`).** THE FLOOR FROM A SCALAR
    MODULUS: FROM the midpoint defect `(κ / 8) |x − x'|²` of the fine weight on the box and a
    block map that takes midpoints to midpoints with `Σ_j (B_j x − B_j x')² ≤ Λ |x − x'|²`,
    the stiffness of the marginal of the box under the block kernel of sharpness `α > 0` is at
    least the Schur value of the curvature `κ / Λ`, times `|c|²`. -/
theorem blockKernel_stiffness_lower_of_scalarModulus {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α κ Λ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hΛ : 0 < Λ)
    (hBlip : ∀ x x' : Fin D → ℝ,
      ∑ j : Fin m, (B j x - B j x') ^ 2 ≤ Λ * ∑ i : Fin D, (x i - x' i) ^ 2)
    (y c : Fin m → ℝ) (t : ℝ) (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hWsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2) :
    (κ / Λ - (κ / Λ) ^ 2 / (α + κ / Λ)) * (∑ j : Fin m, c j ^ 2) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) :=
  blockKernel_stiffness_lower_on_eigenmode hlt hW hB hBmid hα (div_nonneg hκ hΛ.le) y c t hS
    (fun x x' hx hx' ↦ modeModulus_of_scalarModulus hκ hΛ hBlip c rfl hS hWsc x x' hx hx')

/-! ## Section 7 (`SVM9`). The floor at the chart density of the lattice -/

open Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

/-- **`SVM9` (`stapledChart_blockKernel_stiffness_lower`).** THE FLOOR WITH THE LATTICE'S CHART
    DENSITY AS THE FINE WEIGHT. The fine weight is the exact chart density of one block step,
    `stapledChartNegLogDensity L Nc Nf (a_ker β) β W_bg V` (Wilson's weight, the stapled
    kernel at the coarse field `V` and the Haar Jacobian, in the chart of the fine links that
    are not on the tree, around the background `W_bg`), under the hypotheses of its midpoint
    convexity: `0 < a_ker ≤ 1 / (10¹⁷ d²)`, `0 ≤ β`, a background with small fine plaquettes
    and wires aligned with `V`, a small box. Its scalar modulus `kappaStapledChart L a_ker β`
    is the hypothesis of `SVM8`: for every continuous block map that takes midpoints to
    midpoints with `Σ_j (B_j x − B_j x')² ≤ Λ |x − x'|²`, the stiffness of the marginal of the
    chart box under the block kernel of sharpness `α > 0` is at least the Schur value of the
    curvature `kappaStapledChart L a_ker β / Λ`, times `|c|²`. -/
theorem stapledChart_blockKernel_stiffness_lower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∀ {m : ℕ} {B : Fin m → (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ},
          (∀ j, Continuous (B j)) →
          (∀ (j : Fin m) (x x' : Fin (blockFibreDim L Nc Nf) → ℝ),
            B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2) →
          ∀ {α Λ : ℝ}, 0 < α → 0 < Λ →
          (∀ x x' : Fin (blockFibreDim L Nc Nf) → ℝ,
            ∑ j : Fin m, (B j x - B j x') ^ 2 ≤
              Λ * ∑ i : Fin (blockFibreDim L Nc Nf), (x i - x' i) ^ 2) →
          ∀ (y c : Fin m → ℝ) (t : ℝ), 0 < ∑ j : Fin m, c j ^ 2 →
            (kappaStapledChart L a_ker β / Λ -
                (kappaStapledChart L a_ker β / Λ) ^ 2 /
                  (α + kappaStapledChart L a_ker β / Λ)) * (∑ j : Fin m, c j ^ 2) ≤
              α * (∑ j : Fin m, c j ^ 2) -
                α ^ 2 * (boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf
                    (blockKernelPotential
                      (stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V) B α y c t)
                    (fun x ↦ blockVariable B c x ^ 2) -
                  boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf
                    (blockKernelPotential
                      (stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V) B α y c t)
                    (blockVariable B c) ^ 2) := by
  obtain ⟨r_0, hr0, _, _, hmain⟩ := stapledChartNegLogDensity_toron_midpoint_strong_convex L
  refine ⟨r_0, hr0, ?_⟩
  intro Nc Nf _ _ hNf a_ker β r_sf r_plaq r_align W_bg V ha hale hβ hr hrp hra hsq hplaq
    halign hsmall m B hB hBmid α Λ hα hΛ hBlip y c t hS
  obtain ⟨hκpos, hcont, hconv⟩ :=
    hmain hNf W_bg V ha hale hβ hr.le hrp hra hsq hplaq halign hsmall
  exact blockKernel_stiffness_lower_of_scalarModulus (by linarith) hcont hB hBmid hα hκpos.le
    hΛ hBlip y c t hS hconv

/-! ## Section 8 (`SVM10`). The variance under the lattice's own fibre law on the chart event -/

open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-- **`SVM10` (`condFluctExpect_toron_chartEvent_variance_le`).** THE VARIANCE BOUND UNDER THE
    LATTICE'S OWN FIBRE LAW, ON THE CHART EVENT. Under the hypotheses of the midpoint convexity
    of the chart density (`0 < a_ker ≤ 1 / (10¹⁷ d²)`, `0 ≤ β`, a background with small fine
    plaquettes and wires aligned with `V`, a small box), for every continuous observable `F_H`
    of the fine field that the gauge moves inside the blocks do not change and that is
    `Λ`-Lipschitz in the chart coordinates on the box:
    1. the box mean `E_cond` of `F_H` under the chart density is its conditional mean under
       `condFluctExpect` on the chart event;
    2. the mean under `condFluctExpect` of `(F_H − E_cond)²` on the chart event is at most the
       weight of the chart event times `Λ² / kappaStapledChart L a_ker β`;
    3. and so at most `Λ² / kappaStapledChart L a_ker β`.
    The chart law carries the sharp variance bound of a midpoint strongly convex density on a
    box to Wilson's weight times the stapled kernel at the coarse field `V`. -/
theorem condFluctExpect_toron_chartEvent_variance_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∀ {F_H : (Link4D Nf → carrierRange L) → ℝ} {Λ : ℝ},
          Continuous F_H →
          (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
            ∀ U : Link4D Nf → G,
              F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
                F_H (fun e ↦ carrierOnto L (U e))) →
          0 ≤ Λ →
          (∀ x y : Fin (blockFibreDim L Nc Nf) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            |F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x) -
                F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) y)| ≤
              Λ * Real.sqrt (∑ i : Fin (blockFibreDim L Nc Nf), (x i - y i) ^ 2)) →
          let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
          let E_cond := boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf
            (stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V)
            (fun x ↦ F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x))
          E_cond =
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) V /
              condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (G_chart.indicator fun _ ↦ (1 : ℝ)) V ∧
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun U ↦
                (F_H (fun e ↦ carrierOnto L (U e)) - E_cond) ^ 2) V ≤
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
              (Λ ^ 2 / kappaStapledChart L a_ker β) ∧
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun U ↦
                (F_H (fun e ↦ carrierOnto L (U e)) - E_cond) ^ 2) V ≤
            Λ ^ 2 / kappaStapledChart L a_ker β := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, _, hconv_thm⟩ :=
    stapledChartNegLogDensity_toron_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, ?_⟩
  intro Nc Nf _ _ hNf a_ker β r_sf r_plaq r_align W_bg V ha_pos ha_max hβ hrsf_pos hrplaq
    hralign hrm_le hplaq_bg halign_bg hr_cap F_H Λ hF_c hF_inv hΛ hF_lip
  set G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
  set V_bg := nonTreeBgToGroupField L W_bg
  set W_s := stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V
  set f : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ :=
    fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x)
  set E_cond := boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf W_s f
  obtain ⟨hκ_pos, hWs_cont, hWs_sc⟩ :=
    hconv_thm hNf W_bg V ha_pos ha_max hβ hrsf_pos.le hrplaq hralign
      hrm_le hplaq_bg halign_bg hr_cap
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hP_bds, hfact⟩ :=
    condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart
  have hPV_pos := (hP_bds V).1
  have hPV_le1 := (hP_bds V).2
  have hlt : -r_sf < r_sf := by linarith
  -- the chart's group field is continuous in the chart coordinates
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl (carrierRange L)
        (isClosed_carrierRange L)).comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_eq_right he]
      exact continuous_const
  have hf_c : Continuous f := hF_c.comp hgrp_c
  -- 1. the conditional mean on the chart event
  have hmean_fact := (hfact hF_c hF_inv).1 V
  have hE_eq : E_cond =
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) V /
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V := by
    rw [hmean_fact, mul_div_cancel_left₀ _ hPV_pos.ne']
  -- 2. the squared deviation is an observable of the same kind
  let F_sq : (Link4D Nf → carrierRange L) → ℝ := fun U_H ↦ (F_H U_H - E_cond) ^ 2
  have hFs_c : Continuous F_sq := (hF_c.sub continuous_const).pow 2
  have hFs_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        F_sq (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          F_sq (fun e ↦ carrierOnto L (U e)) := fun g hg U ↦ by
    dsimp only [F_sq]
    rw [hF_inv g hg U]
  have hsq_fact := (hfact hFs_c hFs_inv).1 V
  dsimp only [F_sq] at hsq_fact
  -- the sharp variance bound of the chart box
  have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ_pos hΛ hWs_cont hf_c
    hWs_sc hF_lip
  have hcen := boxProbExpect_centered_sq hlt hWs_cont hf_c E_cond rfl
  have hbox : boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf W_s
      (fun x ↦ (f x - E_cond) ^ 2) ≤ Λ ^ 2 / kappaStapledChart L a_ker β := by
    rw [hcen]
    exact hvar
  have hmain : condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (G_chart.indicator fun U ↦ (F_H (fun e ↦ carrierOnto L (U e)) - E_cond) ^ 2) V ≤
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
        (Λ ^ 2 / kappaStapledChart L a_ker β) := by
    rw [hsq_fact]
    exact mul_le_mul_of_nonneg_left hbox hPV_pos.le
  exact ⟨hE_eq, hmain, hmain.trans
    (mul_le_of_le_one_left (div_nonneg (sq_nonneg Λ) hκ_pos.le) hPV_le1)⟩

end

end Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D
