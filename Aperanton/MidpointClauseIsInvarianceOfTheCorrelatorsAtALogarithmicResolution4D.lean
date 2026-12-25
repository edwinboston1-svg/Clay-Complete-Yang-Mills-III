/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
import Aperanton.OneRotationDistribution4D
import Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D

/-!
# The midpoint clause is the invariance of the correlators at a logarithmic resolution

Namespace `Aperanton.MidpointClauseAtALogarithmicResolution4D`.

The midpoint clause of the second premise (`TestFreeOffDiagMidpointHyp`, the second conjunct of
`CoverSpanningCutSetLayer2AHyp` with no test function) asks, for every number `k ≥ 2` of points
and every shell, a kernel `K_iso m` at every rung: invariant under `O(4)`, twice differentiable,
with derivatives at most a power of the logarithm of the spacing, and within a vanishing error
of the `k`-point function of the rescaled cube field at the midpoints of the cells. Here the
kernel is built from the `k`-point functions, and the clause becomes a statement on them alone.

* `smear g Ψ w`: the integral of `g t • Ψ (w - t)`. `hasFDerivAt_smear`: its derivative is the
  smear of the derivative of `Ψ`. `norm_smear_le`: it is at most the bound of `g` where
  `Ψ (w - t)` is not zero, times the integral of the norm of `Ψ`.
* `bump`: a smooth function on the configurations that is not negative, vanishes off the unit
  ball, and is invariant under `O(4)`; `integral_bump_pos`.
* `orbitMean u`: the mean of `u` over its orbit under `O(4)`; `orbitMean_o4`: it is invariant.
* `isoKernel u h`: the mean over the orbits, smeared at the scale `h`.
* `exists_invariant_kernel_at_resolution`: THE KERNEL. For every `k` there are two numbers
  `C₁`, `C₂` such that for every bounded measurable `u` and every `h > 0` there is a twice
  continuously differentiable `K`, invariant under `O(4)`, with: at every `y`, if `u` is within
  `ε` of a number `c` at every turn of every point within `h` of `y`, then `K y` is within `ε` of
  `c`; if `|u| ≤ M` at those points, then `|K y| ≤ M` and the first two derivatives of `K` at
  `y` are at most `C₁ M / h` and `C₂ M / h ^ 2`.
* `resol a q = ((1 + |log a|) ^ q)⁻¹`: THE RESOLUTION.
* `KernelClause a S`: THE CLAUSE AT ONE NUMBER `k` OF POINTS, for functions `S m` of `k` cells at
  the spacings `a m`. `testFreeOffDiagMidpoint_iff_kernelClause`: `TestFreeOffDiagMidpointHyp` is
  this clause, at every `k ≥ 2`, for `rungCorr`, the `k`-point functions of the rescaled field.
* `ResolutionInvariance a S`: THE STATEMENT ON THE CORRELATORS at one number `k` of points. On
  every shell there are `C`, `p`, `q` with, eventually in the rung, `S m` at most
  `C (1 + |log (a m)|) ^ p` on the shell, and, for every `ε > 0`, eventually in the rung, `S m` at
  two tuples of cells within `ε` of each other whenever the midpoints of the second are within
  `resol (a m) q` of a turn of the midpoints of the first.
* `kernelClause_iff_resolutionInvariance`: THE CLAUSE IS THE INVARIANCE, at one number of points,
  for spacings that are positive and tend to zero and functions bounded at every rung.
* `kernelClause_rungCorr_iff` and `testFreeOffDiagMidpoint_iff_resolutionInvariance`: the same for
  Wilson's correlators along any schedule, at one `k` and at every `k ≥ 2`, for `0 < ℓ`.

FROM WHICH HYPOTHESES. `0 < ℓ` alone; none on Wilson's law. The schedule `β`, the exponents `K` and
the carrier are arbitrary; no coupling is asked to be large or small.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the kernel at the rung `m` is taken at the scale
`h = resol a (q + 1) / 4`; the powers of the logarithm it gives are `p + 2 (q + 1)`.

THE CONTROLS: for functions `S m` that are zero both sides hold; for a family that is bounded by a
power of the logarithm on the shells and is not asymptotically invariant at any logarithmic
resolution neither side holds, so the clause is not met by a choice of the kernel.

THE FIELD IT WORKS TOWARDS: the second conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626) and
of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the premise `h2A` of the end theorems.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology Set

namespace Aperanton.MidpointClauseAtALogarithmicResolution4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN)
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.OneRotationDistribution4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
  (o4EquivN_mul_apply)

noncomputable section

/-! ## Section 1. The smear of a function at a scale -/

section Smear

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The smear of `g` by `Ψ`: the integral of `g t • Ψ (w - t)`. -/
def smear (g : SpacetimeN k → ℝ) (Ψ : SpacetimeN k → V) (w : SpacetimeN k) : V :=
  ∫ t, g t • Ψ (w - t)

theorem hasFDerivAt_smear {g : SpacetimeN k → ℝ} (hg : LocallyIntegrable g volume)
    {Ψ : SpacetimeN k → V} (hc : HasCompactSupport Ψ) (hΨ : ContDiff ℝ 1 Ψ)
    (w : SpacetimeN k) :
    HasFDerivAt (smear g Ψ) (smear g (fderiv ℝ Ψ) w) w :=
  hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg hΨ w

theorem contDiff_smear {g : SpacetimeN k → ℝ} (hg : LocallyIntegrable g volume)
    {Ψ : SpacetimeN k → V} (hc : HasCompactSupport Ψ) (hΨ : ContDiff ℝ 2 Ψ) :
    ContDiff ℝ 2 (smear g Ψ) :=
  hc.contDiff_convolution_right (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ) hg hΨ

/-- The smear at `w` is at most a bound of `g` where `Ψ (w - t)` is not zero, times the integral
    of the norm of `Ψ`. -/
theorem norm_smear_le {g : SpacetimeN k → ℝ} {Ψ : SpacetimeN k → V} (hΨ : Continuous Ψ)
    (hc : HasCompactSupport Ψ) {w : SpacetimeN k} {M : ℝ}
    (hM : ∀ t, Ψ (w - t) ≠ 0 → |g t| ≤ M) :
    ‖smear g Ψ w‖ ≤ M * ∫ t, ‖Ψ t‖ := by
  have hint : Integrable (fun t ↦ ‖Ψ t‖) (volume : Measure (SpacetimeN k)) :=
    (hΨ.integrable_of_hasCompactSupport hc).norm
  have hint' : Integrable (fun t ↦ ‖Ψ (w - t)‖) (volume : Measure (SpacetimeN k)) :=
    hint.comp_sub_left w
  have h1 : ‖smear g Ψ w‖ ≤ ∫ t, M * ‖Ψ (w - t)‖ := by
    refine norm_integral_le_of_norm_le (hint'.const_mul M) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    by_cases h : Ψ (w - t) = 0
    · rw [h, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hM t h) (norm_nonneg _)
  rw [integral_const_mul, integral_sub_left_eq_self (fun t ↦ ‖Ψ t‖) volume w] at h1
  exact h1

end Smear

/-! ## Section 2. The smooth function invariant under `O(4)` -/

section Bump

variable {k : ℕ}

/-- The sum of the squares of all coordinates of a configuration. -/
def quad (z : SpacetimeN k) : ℝ := ∑ i, euclidNormSq4 (z i)

theorem quad_o4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (z : SpacetimeN k) :
    quad (o4EquivN k Q z) = quad z :=
  Finset.sum_congr rfl fun i _ ↦ euclidNormSq4_o4Equiv4 Q (z i)

theorem sq_coord_le_quad (z : SpacetimeN k) (i : Fin k) (μ : Fin 4) : (z i μ) ^ 2 ≤ quad z := by
  have h1 : (z i μ) ^ 2 ≤ euclidNormSq4 (z i) :=
    Finset.single_le_sum (f := fun ν : Fin 4 ↦ (z i ν) ^ 2) (fun ν _ ↦ sq_nonneg _)
      (Finset.mem_univ μ)
  exact h1.trans (Finset.single_le_sum (f := fun j ↦ euclidNormSq4 (z j))
    (fun j _ ↦ euclidNormSq4_nonneg _) (Finset.mem_univ i))

theorem norm_le_one_of_quad_le_one {z : SpacetimeN k} (h : quad z ≤ 1) : ‖z‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro μ
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (sq_coord_le_quad z i μ).trans h

theorem contDiff_quad {n : WithTop ℕ∞} : ContDiff ℝ n (quad (k := k)) := by
  unfold quad euclidNormSq4
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun μ _ ↦ (contDiff_apply_apply ℝ i μ).pow 2

/-- A smooth function of the sum of the squares that vanishes from `1` on. -/
def bump (z : SpacetimeN k) : ℝ := Real.smoothTransition (1 - quad z)

theorem bump_o4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (z : SpacetimeN k) :
    bump (o4EquivN k Q z) = bump z := by
  unfold bump
  rw [quad_o4]

theorem bump_nonneg (z : SpacetimeN k) : 0 ≤ bump z := Real.smoothTransition.nonneg _

theorem norm_le_one_of_bump_ne_zero {z : SpacetimeN k} (h : bump z ≠ 0) : ‖z‖ ≤ 1 := by
  refine norm_le_one_of_quad_le_one ?_
  by_contra hq
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.mp hq]))

theorem contDiff_bump : ContDiff ℝ 3 (bump (k := k)) :=
  (Real.smoothTransition.contDiff (n := 3)).comp (contDiff_const.sub contDiff_quad)

theorem support_bump_subset : Function.support (bump (k := k)) ⊆ Metric.closedBall 0 1 :=
  fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact norm_le_one_of_bump_ne_zero hz

theorem tsupport_bump_subset : tsupport (bump (k := k)) ⊆ Metric.closedBall 0 1 :=
  closure_minimal support_bump_subset Metric.isClosed_closedBall

theorem hasCompactSupport_bump : HasCompactSupport (bump (k := k)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) support_bump_subset

theorem integral_bump_pos : 0 < ∫ z, bump (k := k) z := by
  refine contDiff_bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_bump (fun z ↦ bump_nonneg z) (x := 0) ?_
  have h0 : quad (0 : SpacetimeN k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Pi.zero_apply]
      exact euclidNormSq4_zero
  unfold bump
  rw [h0, sub_zero, Real.smoothTransition.one]
  exact one_ne_zero

end Bump

/-! ## Section 3. The mean over the orbits, and the kernel -/

section Kernel

variable {k : ℕ}

/-- The mean of `u` over the orbit of `y` under `O(4)`. -/
def orbitMean (u : SpacetimeN k → ℝ) (y : SpacetimeN k) : ℝ :=
  ∫ Q, u (o4EquivN k Q⁻¹ y) ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))

theorem orbitMean_o4 (u : SpacetimeN k → ℝ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (y : SpacetimeN k) : orbitMean u (o4EquivN k R y) = orbitMean u y := by
  unfold orbitMean
  rw [← integral_mul_left_eq_self
    (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ u (o4EquivN k Q⁻¹ y)) R⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun Q ↦ ?_)
  change u (o4EquivN k Q⁻¹ (o4EquivN k R y)) = u (o4EquivN k (R⁻¹ * Q)⁻¹ y)
  rw [mul_inv_rev, inv_inv, o4EquivN_mul_apply]

theorem measurable_uncurry_orbit {u : SpacetimeN k → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry
      fun (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k) ↦ u (o4EquivN k Q⁻¹ y)) := by
  have hc : Continuous (fun p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN k ↦
      o4EquivN k p.1⁻¹ p.2) :=
    (continuous_o4EquivN_eval k).comp (continuous_fst.inv.prodMk continuous_snd)
  exact hu.comp hc.measurable

theorem measurable_orbitMean {u : SpacetimeN k → ℝ} (hu : Measurable u) :
    Measurable (orbitMean u) :=
  ((measurable_uncurry_orbit hu).stronglyMeasurable.integral_prod_left).measurable

/-- The mean over the orbit is within `ε` of a number if the function is at every turn. -/
theorem abs_orbitMean_sub_le {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) {y : SpacetimeN k} {c ε : ℝ}
    (h : ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ, |u (o4EquivN k Q y) - c| ≤ ε) :
    |orbitMean u y - c| ≤ ε := by
  have hc : Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ o4EquivN k Q⁻¹ y :=
    (continuous_o4EquivN_eval k).comp (continuous_inv.prodMk continuous_const)
  have hm : Measurable fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ u (o4EquivN k Q⁻¹ y) :=
    hu.comp hc.measurable
  have hi : Integrable (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ u (o4EquivN k Q⁻¹ y))
      (probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)) :=
    Integrable.of_bound hm.aestronglyMeasurable B
      (Eventually.of_forall fun Q ↦ by rw [Real.norm_eq_abs]; exact hB _)
  have e : orbitMean u y - c = ∫ Q, (u (o4EquivN k Q⁻¹ y) - c)
      ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
    rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
    rfl
  rw [e, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const
    (μ := probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)) (C := ε)
    (f := fun Q ↦ u (o4EquivN k Q⁻¹ y) - c)
    (Eventually.of_forall fun Q ↦ by rw [Real.norm_eq_abs]; exact h Q⁻¹)
  rwa [probReal_univ, mul_one] at hb

/-- The kernel: the mean over the orbits, smeared at the scale `h`. -/
def isoKernel (u : SpacetimeN k → ℝ) (h : ℝ) (y : SpacetimeN k) : ℝ :=
  (∫ z, bump (k := k) z)⁻¹ * smear (fun t ↦ orbitMean u (h • t)) bump (h⁻¹ • y)

theorem isoKernel_o4 (u : SpacetimeN k → ℝ) (h : ℝ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (y : SpacetimeN k) : isoKernel u h (o4EquivN k R y) = isoKernel u h y := by
  unfold isoKernel
  congr 1
  unfold smear
  rw [← (measurePreserving_o4EquivN k R).integral_comp
    (o4EquivN k R).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  change orbitMean u (h • o4EquivN k R t) • bump (h⁻¹ • o4EquivN k R y - o4EquivN k R t) =
    orbitMean u (h • t) • bump (h⁻¹ • y - t)
  rw [← map_smul (o4EquivN k R) h t, ← map_smul (o4EquivN k R) h⁻¹ y, ← map_sub, orbitMean_o4,
    bump_o4]

theorem abs_orbitMean_le {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) (y : SpacetimeN k) : |orbitMean u y| ≤ B := by
  have h := abs_orbitMean_sub_le hu hB (y := y) (c := 0) (ε := B) fun Q ↦ by
    rw [sub_zero]
    exact hB _
  rwa [sub_zero] at h

theorem locallyIntegrable_orbitMean_smul {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) (h : ℝ) :
    LocallyIntegrable (fun t : SpacetimeN k ↦ orbitMean u (h • t)) volume := by
  have hm : Measurable fun t : SpacetimeN k ↦ orbitMean u (h • t) :=
    (measurable_orbitMean hu).comp (measurable_const_smul h)
  exact (memLp_top_of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs]
    exact abs_orbitMean_le hu hB _)).locallyIntegrable le_top

theorem norm_smul_sub_le_of_norm_le_one {h : ℝ} (hh : 0 < h) {y t : SpacetimeN k}
    (ht : ‖h⁻¹ • y - t‖ ≤ 1) : ‖h • t - y‖ ≤ h := by
  have e : h • t - y = -(h • (h⁻¹ • y - t)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, neg_sub]
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hh.le]
  exact mul_le_of_le_one_right hh.le ht

/-- The kernel is within `ε` of a number if the function is, at every turn of every point within
    the scale. -/
theorem abs_isoKernel_sub_le {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) {h : ℝ} (hh : 0 < h) {y : SpacetimeN k} {c ε : ℝ}
    (H : ∀ z, ‖z - y‖ ≤ h → ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      |u (o4EquivN k Q z) - c| ≤ ε) :
    |isoKernel u h y - c| ≤ ε := by
  have hIpos : 0 < ∫ z, bump (k := k) z := integral_bump_pos
  have hgm : AEStronglyMeasurable (fun t : SpacetimeN k ↦ orbitMean u (h • t)) volume :=
    ((measurable_orbitMean hu).comp (measurable_const_smul h)).aestronglyMeasurable
  have hb : Integrable (fun t : SpacetimeN k ↦ bump (h⁻¹ • y - t)) volume :=
    (contDiff_bump.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_bump).comp_sub_left _
  have hgb : Integrable (fun t : SpacetimeN k ↦ orbitMean u (h • t) * bump (h⁻¹ • y - t))
      volume :=
    hb.bdd_mul (c := B) hgm (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]
      exact abs_orbitMean_le hu hB _)
  have e : smear (fun t : SpacetimeN k ↦ orbitMean u (h • t) - c) bump (h⁻¹ • y) =
      smear (fun t ↦ orbitMean u (h • t)) bump (h⁻¹ • y) - c * ∫ z, bump (k := k) z := by
    unfold smear
    rw [← integral_sub_left_eq_self (fun t : SpacetimeN k ↦ bump t) volume (h⁻¹ • y),
      ← integral_const_mul, ← integral_sub (by simpa only [smul_eq_mul] using hgb)
        (hb.const_mul c)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change (orbitMean u (h • t) - c) • bump (h⁻¹ • y - t) =
      orbitMean u (h • t) • bump (h⁻¹ • y - t) - c * bump (h⁻¹ • y - t)
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hn := norm_smear_le (g := fun t : SpacetimeN k ↦ orbitMean u (h • t) - c)
    contDiff_bump.continuous hasCompactSupport_bump (w := h⁻¹ • y) (M := ε)
    (fun t ht ↦ abs_orbitMean_sub_le hu hB fun Q ↦
      H _ (norm_smul_sub_le_of_norm_le_one hh (norm_le_one_of_bump_ne_zero ht)) Q)
  have hi : (∫ t, ‖bump (k := k) t‖) = ∫ z, bump (k := k) z :=
    integral_congr_ae (Eventually.of_forall fun t ↦ Real.norm_of_nonneg (bump_nonneg t))
  rw [hi, e, Real.norm_eq_abs] at hn
  have e2 : isoKernel u h y - c = (∫ z, bump (k := k) z)⁻¹ *
      (smear (fun t ↦ orbitMean u (h • t)) bump (h⁻¹ • y) - c * ∫ z, bump (k := k) z) := by
    unfold isoKernel
    rw [mul_sub, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hIpos.ne', one_mul]
  rw [e2, abs_mul, abs_of_pos (inv_pos.mpr hIpos)]
  refine (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hIpos).le).trans_eq ?_
  rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hIpos.ne', one_mul]

theorem hasFDerivAt_smear_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpacetimeN k → ℝ} (hg : LocallyIntegrable g volume) {Ψ : SpacetimeN k → V}
    (hc : HasCompactSupport Ψ) (hΨ : ContDiff ℝ 1 Ψ) (b : ℝ) (y : SpacetimeN k) :
    HasFDerivAt (fun y ↦ smear g Ψ (b • y)) (b • smear g (fderiv ℝ Ψ) (b • y)) y := by
  have h1 : HasFDerivAt (fun y : SpacetimeN k ↦ b • y)
      (b • ContinuousLinearMap.id ℝ (SpacetimeN k)) y := (hasFDerivAt_id y).const_smul b
  have h2 := (hasFDerivAt_smear hg hc hΨ (b • y)).comp y h1
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h2
  exact h2

theorem fderiv_isoKernel {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) (h : ℝ) (y : SpacetimeN k) :
    fderiv ℝ (isoKernel u h) y = (∫ z, bump (k := k) z)⁻¹ •
      h⁻¹ • smear (fun t ↦ orbitMean u (h • t)) (fderiv ℝ bump) (h⁻¹ • y) :=
  HasFDerivAt.fderiv ((hasFDerivAt_smear_smul (locallyIntegrable_orbitMean_smul hu hB h)
    hasCompactSupport_bump (contDiff_bump.of_le (by norm_num)) h⁻¹ y).const_mul _)

theorem fderiv_fderiv_isoKernel {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) (h : ℝ) (y : SpacetimeN k) :
    fderiv ℝ (fderiv ℝ (isoKernel u h)) y = (∫ z, bump (k := k) z)⁻¹ • h⁻¹ •
      h⁻¹ • smear (fun t ↦ orbitMean u (h • t)) (fderiv ℝ (fderiv ℝ bump)) (h⁻¹ • y) := by
  have e : fderiv ℝ (isoKernel u h) = fun y ↦ (∫ z, bump (k := k) z)⁻¹ •
      h⁻¹ • smear (fun t ↦ orbitMean u (h • t)) (fderiv ℝ bump) (h⁻¹ • y) :=
    funext fun y ↦ fderiv_isoKernel hu hB h y
  rw [e]
  exact HasFDerivAt.fderiv (((hasFDerivAt_smear_smul (locallyIntegrable_orbitMean_smul hu hB h)
    (hasCompactSupport_bump.fderiv ℝ) (contDiff_bump.fderiv_right (by norm_num))
    h⁻¹ y).fun_const_smul _).fun_const_smul _)

theorem contDiff_isoKernel {u : SpacetimeN k → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ y, |u y| ≤ B) (h : ℝ) : ContDiff ℝ 2 (isoKernel u h) :=
  contDiff_const.mul ((contDiff_smear (locallyIntegrable_orbitMean_smul hu hB h)
    hasCompactSupport_bump (contDiff_bump.of_le (by norm_num))).comp
      (contDiff_const_smul h⁻¹))

/-- **THE KERNEL AT A SCALE.** For every number `k` of points there are `C₁`, `C₂` such that for
    every bounded measurable function `u` of the configurations and every `h > 0` there is a twice
    continuously differentiable `K`, invariant under `O(4)`, with: at every `y`, if `u` is within
    `ε` of `c` at every turn of every point within `h` of `y`, then `K y` is within `ε` of `c`;
    and if `|u| ≤ M` at those points, `|K y| ≤ M`, and the first and the second derivative of `K`
    at `y` are at most `C₁ M / h` and `C₂ M / h ^ 2`. -/
theorem exists_invariant_kernel_at_resolution (k : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ u : SpacetimeN k → ℝ, Measurable u → ∀ B : ℝ,
      (∀ y, |u y| ≤ B) → ∀ h : ℝ, 0 < h → ∃ K : SpacetimeN k → ℝ, ContDiff ℝ 2 K ∧
        (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K (o4EquivN k Q y) = K y) ∧
        (∀ (y : SpacetimeN k) (c ε : ℝ),
          (∀ z, ‖z - y‖ ≤ h → ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
            |u (o4EquivN k Q z) - c| ≤ ε) → |K y - c| ≤ ε) ∧
        ∀ (y : SpacetimeN k) (M : ℝ),
          (∀ z, ‖z - y‖ ≤ h → ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
            |u (o4EquivN k Q z)| ≤ M) →
          |K y| ≤ M ∧ ‖fderiv ℝ K y‖ ≤ C₁ * M / h ∧
            ‖fderiv ℝ (fderiv ℝ K) y‖ ≤ C₂ * M / h ^ 2 := by
  have hI : 0 < ∫ z, bump (k := k) z := integral_bump_pos
  have hI' : 0 ≤ (∫ z, bump (k := k) z)⁻¹ := (inv_pos.mpr hI).le
  refine ⟨(∫ z, bump (k := k) z)⁻¹ * ∫ z, ‖fderiv ℝ (bump (k := k)) z‖,
    (∫ z, bump (k := k) z)⁻¹ * ∫ z, ‖fderiv ℝ (fderiv ℝ (bump (k := k))) z‖,
    mul_nonneg hI' (integral_nonneg fun _ ↦ norm_nonneg _),
    mul_nonneg hI' (integral_nonneg fun _ ↦ norm_nonneg _), fun u hu B hB h hh ↦
      ⟨isoKernel u h, contDiff_isoKernel hu hB h, isoKernel_o4 u h,
        fun y c ε H ↦ abs_isoKernel_sub_le hu hB hh H, fun y M H ↦ ⟨?_, ?_, ?_⟩⟩⟩
  · have h1 := abs_isoKernel_sub_le hu hB hh (y := y) (c := 0) (ε := M) fun z hz Q ↦ by
      rw [sub_zero]
      exact H z hz Q
    rwa [sub_zero] at h1
  · have hsupp : ∀ t : SpacetimeN k, fderiv ℝ bump (h⁻¹ • y - t) ≠ 0 →
        |orbitMean u (h • t)| ≤ M := fun t ht ↦ by
      have h1 : ‖h⁻¹ • y - t‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (tsupport_bump_subset (support_fderiv_subset ℝ ht))
      have h2 := abs_orbitMean_sub_le hu hB (y := h • t) (c := 0) (ε := M) fun Q ↦ by
        rw [sub_zero]
        exact H _ (norm_smul_sub_le_of_norm_le_one hh h1) Q
      rwa [sub_zero] at h2
    have hn := norm_smear_le (contDiff_bump.continuous_fderiv (by norm_num))
      (hasCompactSupport_bump.fderiv ℝ) hsupp
    rw [fderiv_isoKernel hu hB h y, norm_smul, norm_smul, Real.norm_of_nonneg hI',
      Real.norm_of_nonneg (inv_pos.mpr hh).le]
    calc _ ≤ (∫ z, bump (k := k) z)⁻¹ *
          (h⁻¹ * (M * ∫ z, ‖fderiv ℝ (bump (k := k)) z‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hh).le) hI'
      _ = _ := by
          rw [div_eq_mul_inv]
          ring
  · have hsupp : ∀ t : SpacetimeN k, fderiv ℝ (fderiv ℝ bump) (h⁻¹ • y - t) ≠ 0 →
        |orbitMean u (h • t)| ≤ M := fun t ht ↦ by
      have h1 : ‖h⁻¹ • y - t‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (tsupport_bump_subset (tsupport_fderiv_subset ℝ
          (support_fderiv_subset ℝ ht)))
      have h2 := abs_orbitMean_sub_le hu hB (y := h • t) (c := 0) (ε := M) fun Q ↦ by
        rw [sub_zero]
        exact H _ (norm_smul_sub_le_of_norm_le_one hh h1) Q
      rwa [sub_zero] at h2
    have hn := norm_smear_le
      ((contDiff_bump.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num))
      ((hasCompactSupport_bump.fderiv ℝ).fderiv ℝ) hsupp
    rw [fderiv_fderiv_isoKernel hu hB h y, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg hI', Real.norm_of_nonneg (inv_pos.mpr hh).le]
    calc _ ≤ (∫ z, bump (k := k) z)⁻¹ *
          (h⁻¹ * (h⁻¹ * (M * ∫ z, ‖fderiv ℝ (fderiv ℝ (bump (k := k))) z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hh).le) (inv_pos.mpr hh).le) hI'
      _ = _ := by
          rw [div_eq_mul_inv, ← inv_pow]
          ring

end Kernel

/-! ## Section 4. The resolution, the shells and the cells -/

section Resolution

/-- **THE RESOLUTION** at the spacing `a`: the inverse of a power of `1 + |log a|`. -/
def resol (a : ℝ) (q : ℕ) : ℝ := ((1 + |Real.log a|) ^ q)⁻¹

theorem one_le_logBase (a : ℝ) : 1 ≤ 1 + |Real.log a| := by linarith [abs_nonneg (Real.log a)]

theorem resol_pos (a : ℝ) (q : ℕ) : 0 < resol a q :=
  inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos (one_le_logBase a)) q)

theorem resol_succ_le (a : ℝ) (q : ℕ) : resol a (q + 1) ≤ resol a q :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos (one_le_logBase a)) q)
    (pow_le_pow_right₀ (one_le_logBase a) (Nat.le_succ q))

theorem tendsto_logBase {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun m ↦ 1 + |Real.log (a m)|) atTop atTop := by
  have h1 : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall ha⟩
  have h2 : Tendsto (fun m ↦ Real.log (a m)) atTop atBot := Real.tendsto_log_nhdsGT_zero.comp h1
  exact tendsto_atTop_add_const_left _ 1 (tendsto_abs_atBot_atTop.comp h2)

theorem tendsto_resol_succ {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    (q : ℕ) : Tendsto (fun m ↦ resol (a m) (q + 1)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (Nat.succ_ne_zero q)).comp (tendsto_logBase ha ha0))

/-- The spacing is below every resolution, from a rung on. -/
theorem eventually_le_resol {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    (q : ℕ) : ∀ᶠ m in atTop, a m ≤ resol (a m) q := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero q).comp (tendsto_logBase ha ha0)
  have h2 : ∀ᶠ m in atTop, a m < 1 := ha0.eventually (gt_mem_nhds one_pos)
  have h3 := h1.eventually (gt_mem_nhds (Real.exp_pos (-1)))
  filter_upwards [h2, h3] with m hm1 hm2
  have hneg : Real.log (a m) < 0 := Real.log_neg (ha m) hm1
  have hx : 0 < (1 + |Real.log (a m)|) ^ q :=
    pow_pos (lt_of_lt_of_le one_pos (one_le_logBase (a m))) q
  have hexp : Real.exp (-(1 + |Real.log (a m)|)) = Real.exp (-1) * a m := by
    rw [abs_of_neg hneg, ← Real.exp_log (ha m), ← Real.exp_add, Real.exp_log (ha m)]
    congr 1
    ring
  change (1 + |Real.log (a m)|) ^ q * Real.exp (-(1 + |Real.log (a m)|)) < Real.exp (-1) at hm2
  rw [hexp] at hm2
  have h4 : (1 + |Real.log (a m)|) ^ q * a m < 1 := by
    have h5 : Real.exp (-1) * ((1 + |Real.log (a m)|) ^ q * a m) < Real.exp (-1) * 1 := by
      rw [mul_one]
      calc _ = (1 + |Real.log (a m)|) ^ q * (Real.exp (-1) * a m) := by ring
        _ < _ := hm2
    exact lt_of_mul_lt_mul_left h5 (Real.exp_pos _).le
  unfold resol
  rw [← one_div, le_div_iff₀ hx, mul_comm]
  exact h4.le

/-- A statement at every positive level, from a rung on, at levels that tend to zero. -/
theorem exists_seq_of_eventually {A : ℕ → ℝ → Prop}
    (hmono : ∀ m ε ε', ε ≤ ε' → A m ε → A m ε')
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, A m ε) :
    ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m in atTop, A m (e m) := by
  have hbdd : ∀ m, BddBelow {ε : ℝ | 0 ≤ ε ∧ A m ε} := fun m ↦ ⟨0, fun _ hx ↦ hx.1⟩
  have hnn : ∀ m, 0 ≤ sInf {ε : ℝ | 0 ≤ ε ∧ A m ε} := fun m ↦
    Real.sInf_nonneg fun _ hx ↦ hx.1
  refine ⟨fun m ↦ sInf {ε : ℝ | 0 ≤ ε ∧ A m ε} + 1 / ((m : ℝ) + 1), fun m ↦
    add_nonneg (hnn m) (by positivity), ?_, ?_⟩
  · have h1 : Tendsto (fun m : ℕ ↦ sInf {ε : ℝ | 0 ≤ ε ∧ A m ε}) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun m ↦ hb.trans_le (hnn m),
        fun b hb ↦ ?_⟩
      filter_upwards [h (b / 2) (half_pos hb)] with m hm
      exact (csInf_le (hbdd m) ⟨(half_pos hb).le, hm⟩).trans_lt (half_lt_self hb)
    have h2 := h1.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h2
  · filter_upwards [h 1 one_pos] with m hm
    obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt (s := {ε : ℝ | 0 ≤ ε ∧ A m ε})
      ⟨1, zero_le_one, hm⟩
      (lt_add_of_pos_right (sInf {ε : ℝ | 0 ≤ ε ∧ A m ε})
        (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
    exact hmono m x _ hlt.le hx.2

variable {k : ℕ}

theorem euclidNormSq4_le_of_norm_le {v : Spacetime4} {r : ℝ} (h : ‖v‖ ≤ r) :
    euclidNormSq4 v ≤ 4 * r ^ 2 := by
  have hc : ∀ μ : Fin 4, (v μ) ^ 2 ≤ r ^ 2 := fun μ ↦ by
    have h1 : |v μ| ≤ r := (norm_le_pi_norm v μ).trans h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [euclidNormSq4_eq]
  linarith [hc 0, hc 1, hc 2, hc 3]

/-- A turn of a configuration at most doubles its largest coordinate. -/
theorem norm_o4EquivN_le (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : SpacetimeN k) :
    ‖o4EquivN k Q v‖ ≤ 2 * ‖v‖ := by
  have h0 : 0 ≤ 2 * ‖v‖ := by positivity
  rw [pi_norm_le_iff_of_nonneg h0]
  intro i
  rw [pi_norm_le_iff_of_nonneg h0]
  intro μ
  have h1 : (o4EquivN k Q v i μ) ^ 2 ≤ euclidNormSq4 (o4EquivN k Q v i) :=
    Finset.single_le_sum (f := fun ν : Fin 4 ↦ (o4EquivN k Q v i ν) ^ 2)
      (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ μ)
  have h2 : euclidNormSq4 (o4EquivN k Q v i) = euclidNormSq4 (v i) :=
    euclidNormSq4_o4Equiv4 Q (v i)
  have h3 : euclidNormSq4 (v i) ≤ 4 * ‖v‖ ^ 2 := euclidNormSq4_le_of_norm_le (norm_le_pi_norm v i)
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ h0
  calc (o4EquivN k Q v i μ) ^ 2 ≤ 4 * ‖v‖ ^ 2 := by rw [h2] at h1; exact h1.trans h3
    _ = (2 * ‖v‖) ^ 2 := by ring

theorem mem_offDiagShell4D_half_of_near {δ ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : 8 * ρ ≤ δ)
    {x y : SpacetimeN k} (hx : x ∈ offDiagShell4D k δ) (h : ‖y - x‖ ≤ ρ) :
    y ∈ offDiagShell4D k (δ / 2) := by
  intro i j hij
  have h1 := hx i j hij
  have hn : ‖(y i - y j) - (x i - x j)‖ ≤ 2 * ρ := by
    have e : (y i - y j) - (x i - x j) = (y - x) i - (y - x) j := by
      rw [Pi.sub_apply, Pi.sub_apply]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [(norm_le_pi_norm (y - x) i).trans h, (norm_le_pi_norm (y - x) j).trans h]
  have h2 := euclidNormSq4_le_of_norm_le hn
  have h3 : euclidNormSq4 (x i - x j) ≤
      2 * euclidNormSq4 (y i - y j) + 2 * euclidNormSq4 ((y i - y j) - (x i - x j)) := by
    unfold euclidNormSq4
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg ((x i μ - x j μ) - 2 * (y i μ - y j μ))]
  nlinarith

theorem euclidNormSq4_le_of_near {R ρ : ℝ} (hR : 0 < R) (hρ0 : 0 ≤ ρ) (hρ : 2 * ρ ≤ 1)
    {x y : SpacetimeN k} (hx : ∀ i, euclidNormSq4 (x i) ≤ R ^ 2) (h : ‖y - x‖ ≤ ρ) (i : Fin k) :
    euclidNormSq4 (y i) ≤ (R + 1) ^ 2 := by
  have hn : ‖y i - x i‖ ≤ ρ := (norm_le_pi_norm (y - x) i).trans h
  have h2 := euclidNormSq4_le_of_norm_le hn
  have h3 : R * euclidNormSq4 (y i) ≤
      (R + 1) * euclidNormSq4 (x i) + R * (R + 1) * euclidNormSq4 (y i - x i) := by
    unfold euclidNormSq4
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x i μ - R * (y i μ - x i μ))]
  have h4 : euclidNormSq4 (y i - x i) ≤ 1 := by nlinarith
  have h5 : R * euclidNormSq4 (y i) ≤ R * (R + 1) ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_left (hx i) (by linarith : (0 : ℝ) ≤ R + 1)
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ R * (R + 1))
    nlinarith
  exact le_of_mul_le_mul_left h5 hR

theorem o4EquivN_mem_offDiagShell4D {δ : ℝ} (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    {x : SpacetimeN k} (hx : x ∈ offDiagShell4D k δ) : o4EquivN k Q x ∈ offDiagShell4D k δ :=
  offDiagShell4D_o4 k δ Q hx

theorem cellIdx_midpoint {a : ℝ} (ha : 0 < a) (n : Fin k → Fin 4 → ℤ) :
    cellIdx a k (gridMidpointN a k n) = n := by
  funext i μ
  change ⌊(((n i μ : ℝ) + 1 / 2) * a) / a⌋ = n i μ
  rw [mul_div_cancel_right₀ _ ha.ne']
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- The midpoint of the cell of a point is within half of the spacing of the point. -/
theorem norm_midpoint_cell_sub_le {a : ℝ} (ha : 0 < a) (z : SpacetimeN k) :
    ‖gridMidpointN a k (cellIdx a k z) - z‖ ≤ a / 2 := by
  have h0 : 0 ≤ a / 2 := by positivity
  rw [pi_norm_le_iff_of_nonneg h0]
  intro i
  rw [pi_norm_le_iff_of_nonneg h0]
  intro μ
  have h1 := Int.floor_le (z i μ / a)
  have h2 := Int.lt_floor_add_one (z i μ / a)
  rw [le_div_iff₀ ha] at h1
  rw [div_lt_iff₀ ha] at h2
  change |((⌊z i μ / a⌋ : ℝ) + 1 / 2) * a - z i μ| ≤ a / 2
  rw [abs_le]
  constructor <;> nlinarith

end Resolution

/-! ## Section 5. The clause and the statement on the correlators, for one number of points -/

section Clause

variable {k : ℕ}

/-- The midpoints of the cells `n` at the spacing `a` lie on the shell `δ`, within `R`. -/
def OnShell (a δ R : ℝ) (n : Fin k → Fin 4 → ℤ) : Prop :=
  gridMidpointN a k n ∈ offDiagShell4D k δ ∧
    ∀ i : Fin k, euclidNormSq4 (gridMidpointN a k n i) ≤ R ^ 2

theorem OnShell.half {a δ R : ℝ} (hR : 0 < R) {n : Fin k → Fin 4 → ℤ}
    (h : OnShell a δ R n) : OnShell a (δ / 2) (R + 1) n :=
  ⟨fun i j hij ↦ le_trans (by nlinarith) (h.1 i j hij), fun i ↦ (h.2 i).trans (by nlinarith)⟩

/-- **THE MIDPOINT CLAUSE AT ONE NUMBER `k` OF POINTS**, for a function `S m` of `k` cells at the
    spacing `a m` at every rung `m`: the clause of `TestFreeOffDiagMidpointHyp` at this `k`. -/
def KernelClause (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ {δ R : ℝ}, 0 < δ → 0 < R →
    ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_K : ℝ) (p_k : ℕ),
      (∀ m : ℕ, 0 ≤ ε_mid m) ∧
      Tendsto ε_mid atTop (𝓝 0) ∧
      0 ≤ C_K ∧
      (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
        K_iso m (o4EquivN k Q x) = K_iso m x) ∧
      (∀ (m : ℕ) (y : SpacetimeN k),
        y ∈ offDiagOpenShell4D k (δ / 2) → ContDiffAt ℝ (2 : ℕ) (K_iso m) y) ∧
      ∀ᶠ m : ℕ in atTop,
        (∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2) →
          |K_iso m y| ≤ C_K * (1 + |Real.log (a m)|) ^ p_k ∧
          ‖fderiv ℝ (K_iso m) y‖ ≤ C_K * (1 + |Real.log (a m)|) ^ p_k ∧
          ‖fderiv ℝ (fderiv ℝ (K_iso m)) y‖ ≤ C_K * (1 + |Real.log (a m)|) ^ p_k) ∧
        (∀ n : Fin k → Fin 4 → ℤ,
          gridMidpointN (a m) k n ∈ offDiagShell4D k δ →
          (∀ i : Fin k, euclidNormSq4 (gridMidpointN (a m) k n i) ≤ R ^ 2) →
          |S m n - K_iso m (gridMidpointN (a m) k n)| ≤ ε_mid m)

/-- **THE INVARIANCE AT A LOGARITHMIC RESOLUTION, AT ONE NUMBER `k` OF POINTS.** On every shell
    there are `C ≥ 0`, `p`, `q` with, eventually in the rung: `S m` is at most
    `C (1 + |log (a m)|) ^ p` on the shell; and, for every `ε > 0`, eventually in the rung, `S m`
    at two tuples of cells of the shell is the same within `ε` whenever the midpoints of the
    second are within `resol (a m) q` of a turn of the midpoints of the first. -/
def ResolutionInvariance (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ {δ R : ℝ}, 0 < δ → 0 < R → ∃ (C : ℝ) (p q : ℕ), 0 ≤ C ∧
    (∀ᶠ m : ℕ in atTop, ∀ n : Fin k → Fin 4 → ℤ, OnShell (a m) δ R n →
      |S m n| ≤ C * (1 + |Real.log (a m)|) ^ p) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (n n' : Fin k → Fin 4 → ℤ)
      (Q : Matrix.orthogonalGroup (Fin 4) ℝ), OnShell (a m) δ R n → OnShell (a m) δ R n' →
      ‖gridMidpointN (a m) k n' - o4EquivN k Q (gridMidpointN (a m) k n)‖ ≤ resol (a m) q →
      |S m n - S m n'| ≤ ε

/-- From the invariance of the correlators to the kernel. -/
theorem kernelClause_of_resolutionInvariance {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ}
    (hS : ∀ m, ∃ B : ℝ, ∀ n, |S m n| ≤ B) (H : ResolutionInvariance a S) :
    KernelClause a S := by
  intro δ R hδ hR
  obtain ⟨C, p, q, hC, hbd, hosc⟩ := H (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)
  obtain ⟨C₁, C₂, hC₁, hC₂, hker⟩ := exists_invariant_kernel_at_resolution k
  choose B hB using hS
  have hu : ∀ m, Measurable fun z : SpacetimeN k ↦ S m (cellIdx (a m) k z) := fun m ↦
    (measurable_of_countable (S m)).comp (measurable_cellIdx (a m) k)
  have hh : ∀ m, 0 < resol (a m) (q + 1) / 4 := fun m ↦ div_pos (resol_pos _ _) four_pos
  choose K hK2 hKinv hKnear hKbd using fun m ↦
    hker (fun z ↦ S m (cellIdx (a m) k z)) (hu m) (B m) (fun y ↦ hB m _) _ (hh m)
  have hgeo : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      (∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2) → ∀ z, ‖z - y‖ ≤ resol (a m) (q + 1) / 4 →
      ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
        OnShell (a m) (δ / 2) (R + 1) (cellIdx (a m) k (o4EquivN k Q z)) ∧
        ‖gridMidpointN (a m) k (cellIdx (a m) k (o4EquivN k Q z)) - o4EquivN k Q y‖ ≤
          resol (a m) q := by
    have hr0 := tendsto_resol_succ ha ha0 q
    filter_upwards [eventually_le_resol ha ha0 (q + 1),
      hr0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 8)),
      hr0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m h1 h2 h3 y hy hyR z hz Q
    have hrpos := resol_pos (a m) (q + 1)
    have hd : ‖gridMidpointN (a m) k (cellIdx (a m) k (o4EquivN k Q z)) - o4EquivN k Q y‖ ≤
        resol (a m) (q + 1) := by
      have e1 := norm_midpoint_cell_sub_le (ha m) (o4EquivN k Q z)
      have e2 : ‖o4EquivN k Q z - o4EquivN k Q y‖ ≤ resol (a m) (q + 1) / 2 := by
        rw [← map_sub]
        refine (norm_o4EquivN_le Q _).trans ?_
        linarith
      calc _ = ‖(gridMidpointN (a m) k (cellIdx (a m) k (o4EquivN k Q z)) - o4EquivN k Q z) +
            (o4EquivN k Q z - o4EquivN k Q y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ a m / 2 + resol (a m) (q + 1) / 2 := (norm_add_le _ _).trans (add_le_add e1 e2)
        _ ≤ _ := by linarith
    have hQR : ∀ i, euclidNormSq4 (o4EquivN k Q y i) ≤ R ^ 2 := fun i ↦
      (euclidNormSq4_o4Equiv4 Q (y i)).trans_le (hyR i)
    exact ⟨⟨mem_offDiagShell4D_half_of_near hrpos.le (by linarith)
        (o4EquivN_mem_offDiagShell4D Q hy) hd,
      fun i ↦ euclidNormSq4_le_of_near hR hrpos.le (by linarith) hQR hd i⟩,
      hd.trans (resol_succ_le _ _)⟩
  obtain ⟨e, he0, hetend, heA⟩ := exists_seq_of_eventually
    (A := fun m ε ↦ ∀ n : Fin k → Fin 4 → ℤ, OnShell (a m) δ R n →
      |S m n - K m (gridMidpointN (a m) k n)| ≤ ε)
    (fun m ε ε' hle h n hn ↦ (h n hn).trans hle) (fun ε hε ↦ by
      filter_upwards [hgeo, hosc ε hε] with m hg ho n hn
      have h1 := hKnear m (gridMidpointN (a m) k n) (S m n) ε (fun z hz Q ↦ by
        obtain ⟨hs, hd⟩ := hg _ hn.1 hn.2 z hz Q
        rw [abs_sub_comm]
        exact ho n _ Q (hn.half hR) hs hd)
      rwa [abs_sub_comm] at h1)
  refine ⟨K, e, C * (1 + 4 * C₁ + 16 * C₂), p + 2 * (q + 1), he0, hetend, by positivity,
    hKinv, fun m y _ ↦ by exact_mod_cast (hK2 m).contDiffAt, ?_⟩
  filter_upwards [hgeo, hbd, heA] with m hg hb hA
  refine ⟨fun y hy hyR ↦ ?_, fun n hn1 hn2 ↦ hA n ⟨hn1, hn2⟩⟩
  have hx1 : 1 ≤ 1 + |Real.log (a m)| := one_le_logBase _
  obtain ⟨h1, h2, h3⟩ := hKbd m y (C * (1 + |Real.log (a m)|) ^ p)
    (fun z hz Q ↦ hb _ (hg y hy hyR z hz Q).1)
  have hP : 0 ≤ C * (1 + |Real.log (a m)|) ^ p := by positivity
  have hW : 1 ≤ (1 + |Real.log (a m)|) ^ (q + 1) := one_le_pow₀ hx1
  have hW0 : 0 < (1 + |Real.log (a m)|) ^ (q + 1) := lt_of_lt_of_le one_pos hW
  have hpow : (1 + |Real.log (a m)|) ^ (p + 2 * (q + 1)) =
      (1 + |Real.log (a m)|) ^ p * ((1 + |Real.log (a m)|) ^ (q + 1)) ^ 2 := by
    rw [pow_add, ← pow_mul, mul_comm 2]
  have hW2 : (1 + |Real.log (a m)|) ^ (q + 1) ≤ ((1 + |Real.log (a m)|) ^ (q + 1)) ^ 2 := by
    nlinarith
  have hr : resol (a m) (q + 1) / 4 = (4 * (1 + |Real.log (a m)|) ^ (q + 1))⁻¹ := by
    unfold resol
    rw [mul_inv, mul_comm, div_eq_mul_inv]
  have hgoal : C * (1 + 4 * C₁ + 16 * C₂) * (1 + |Real.log (a m)|) ^ (p + 2 * (q + 1)) =
      C * (1 + |Real.log (a m)|) ^ p *
        ((1 + 4 * C₁ + 16 * C₂) * ((1 + |Real.log (a m)|) ^ (q + 1)) ^ 2) := by
    rw [hpow]
    ring
  have m1 := mul_le_mul_of_nonneg_left hW2 hC₁
  have m2 : 0 ≤ C₂ * ((1 + |Real.log (a m)|) ^ (q + 1)) ^ 2 := by positivity
  have m3 : 0 ≤ C₁ * ((1 + |Real.log (a m)|) ^ (q + 1)) ^ 2 := by positivity
  rw [hgoal]
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · refine le_mul_of_one_le_right hP ?_
    nlinarith
  · rw [hr, div_inv_eq_mul]
    calc _ = C * (1 + |Real.log (a m)|) ^ p * (4 * (C₁ * (1 + |Real.log (a m)|) ^ (q + 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hP
  · rw [hr, inv_pow, div_inv_eq_mul]
    calc _ = C * (1 + |Real.log (a m)|) ^ p *
          (16 * (C₂ * ((1 + |Real.log (a m)|) ^ (q + 1)) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hP

/-- From the kernel to the invariance of the correlators. -/
theorem resolutionInvariance_of_kernelClause {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (H : KernelClause a S) :
    ResolutionInvariance a S := by
  intro δ R hδ hR
  obtain ⟨K, e, C, p, _, hetend, hC, hKinv, hKdiff, hev⟩ :=
    H (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)
  refine ⟨C + 1, p, p + 1, by linarith, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hev, hetend.eventually (gt_mem_nhds one_pos)] with m hm he n hsh
    have hsh' := hsh.half hR
    have h1 := hm.2 n hsh'.1 hsh'.2
    have h2 := (hm.1 _ hsh'.1 hsh'.2).1
    have hx : 1 ≤ (1 + |Real.log (a m)|) ^ p := one_le_pow₀ (one_le_logBase _)
    have h3 := abs_add_le (S m n - K m (gridMidpointN (a m) k n)) (K m (gridMidpointN (a m) k n))
    rw [sub_add_cancel] at h3
    linarith
  · have hr0 := tendsto_resol_succ ha ha0 p
    have hinv : Tendsto (fun m ↦ C * (1 + |Real.log (a m)|)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (tendsto_logBase ha ha0)).const_mul C
      rwa [mul_zero] at h
    filter_upwards [hev, hetend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
      hinv.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
      hr0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 8)),
      hr0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m hm he hi h8 hhalf n n' Q hsh hsh' hd
    have hrpos := resol_pos (a m) (p + 1)
    have hQR : ∀ i, euclidNormSq4 (o4EquivN k Q (gridMidpointN (a m) k n) i) ≤ R ^ 2 := fun i ↦
      (euclidNormSq4_o4Equiv4 Q (gridMidpointN (a m) k n i)).trans_le (hsh.2 i)
    have hseg : ∀ w ∈ segment ℝ (o4EquivN k Q (gridMidpointN (a m) k n))
        (gridMidpointN (a m) k n'), w ∈ offDiagShell4D k (δ / 2) ∧
          ∀ i, euclidNormSq4 (w i) ≤ (R + 1) ^ 2 := by
      intro w hw
      have hwn : ‖w - o4EquivN k Q (gridMidpointN (a m) k n)‖ ≤ resol (a m) (p + 1) :=
        (norm_sub_le_of_mem_segment hw).trans hd
      exact ⟨mem_offDiagShell4D_half_of_near hrpos.le (by linarith)
        (o4EquivN_mem_offDiagShell4D Q hsh.1) hwn,
        fun i ↦ euclidNormSq4_le_of_near hR hrpos.le (by linarith) hQR hwn i⟩
    have hdiff : ∀ w ∈ segment ℝ (o4EquivN k Q (gridMidpointN (a m) k n))
        (gridMidpointN (a m) k n'), DifferentiableAt ℝ (K m) w := fun w hw ↦
      (hKdiff m w (offDiagShell4D_subset_offDiagOpenShell4D_half k (half_pos hδ)
        (hseg w hw).1)).differentiableAt (by norm_num)
    have hmv := (convex_segment (o4EquivN k Q (gridMidpointN (a m) k n))
      (gridMidpointN (a m) k n')).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun w hw ↦ (hm.1 w (hseg w hw).1 (hseg w hw).2).2.1) (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
    have hx0 : 0 < 1 + |Real.log (a m)| := lt_of_lt_of_le one_pos (one_le_logBase _)
    have hsmall : C * (1 + |Real.log (a m)|) ^ p *
        ‖gridMidpointN (a m) k n' - o4EquivN k Q (gridMidpointN (a m) k n)‖ ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
      have e1 : C * (1 + |Real.log (a m)|) ^ p * resol (a m) (p + 1) =
          C * (1 + |Real.log (a m)|)⁻¹ := by
        unfold resol
        rw [pow_succ]
        field_simp
      rw [e1]
      exact hi.le
    rw [Real.norm_eq_abs, hKinv] at hmv
    have hs := hsh.half hR
    have hs' := hsh'.half hR
    have h1 := abs_le.mp (hm.2 n hs.1 hs.2)
    have h2 := abs_le.mp (hm.2 n' hs'.1 hs'.2)
    have h3 := abs_le.mp (hmv.trans hsmall)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **THE CLAUSE IS THE INVARIANCE, AT ONE NUMBER OF POINTS.** For spacings that are positive and
    tend to zero and functions `S m` of the cells that are bounded at every rung. -/
theorem kernelClause_iff_resolutionInvariance {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ}
    (hS : ∀ m, ∃ B : ℝ, ∀ n, |S m n| ≤ B) :
    KernelClause a S ↔ ResolutionInvariance a S :=
  ⟨fun H ↦ resolutionInvariance_of_kernelClause ha ha0 H,
    fun H ↦ kernelClause_of_resolutionInvariance ha ha0 hS H⟩

end Clause

/-! ## Section 6. Wilson's correlators along a schedule -/

section Wilson

variable {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
  [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc] {d_sc : ℕ}

/-- The `k`-point function of the rescaled cube field at the rung `m`, at `k` cells. -/
def rungCorr (F_sc : FaithfulGaugeCarrier G_sc d_sc) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (k m : ℕ) (n : Fin k → Fin 4 → ℤ) : ℝ :=
  siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (faithfulRescaledCubeField F_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k
    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i))

/-- At every rung the `k`-point function takes finitely many values. -/
theorem exists_bound_rungCorr (F_sc : FaithfulGaugeCarrier G_sc d_sc) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (k m : ℕ) :
    ∃ B : ℝ, ∀ n, |rungCorr F_sc ℓ_conf M₁ K β_sc k m n| ≤ B :=
  ⟨_, fun n ↦ Finset.single_le_sum
    (f := fun σ : Fin k → Site4D (cube4 (twoLoopTorusSide M₁ K m)) ↦
      |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k σ|)
    (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)))⟩

/-- The midpoint clause of the library is the clause at every `k ≥ 2`. -/
theorem testFreeOffDiagMidpoint_iff_kernelClause (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc ↔
      ∀ k : ℕ, 2 ≤ k →
        KernelClause (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) :=
  ⟨fun h _ hk ↦ h hk, fun h k hk ↦ h k hk⟩

/-- **THE CLAUSE FOR WILSON'S CORRELATORS AT ONE NUMBER OF POINTS.** -/
theorem kernelClause_rungCorr_iff (F_sc : FaithfulGaugeCarrier G_sc d_sc) {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (k : ℕ) :
    KernelClause (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) ↔
      ResolutionInvariance (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) := by
  obtain ⟨hpos, _, _, hzero⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  exact kernelClause_iff_resolutionInvariance hpos hzero
    (exists_bound_rungCorr F_sc ℓ_conf M₁ K β_sc k)

/-- **THE MIDPOINT CLAUSE IS THE INVARIANCE OF THE CORRELATORS AT A LOGARITHMIC RESOLUTION.** For
    `0 < ℓ`, every faithful carrier, every schedule and every exponent of the tori:
    `TestFreeOffDiagMidpointHyp` holds if and only if, for every `k ≥ 2`, the `k`-point functions
    of the rescaled cube field are invariant at a logarithmic resolution. -/
theorem testFreeOffDiagMidpoint_iff_resolutionInvariance
    (F_sc : FaithfulGaugeCarrier G_sc d_sc) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc ↔
      ∀ k : ℕ, 2 ≤ k →
        ResolutionInvariance (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) := by
  rw [testFreeOffDiagMidpoint_iff_kernelClause]
  exact forall_congr' fun k ↦ forall_congr' fun _ ↦
    kernelClause_rungCorr_iff F_sc hℓ M₁ K β_sc k

end Wilson

end

end Aperanton.MidpointClauseAtALogarithmicResolution4D
