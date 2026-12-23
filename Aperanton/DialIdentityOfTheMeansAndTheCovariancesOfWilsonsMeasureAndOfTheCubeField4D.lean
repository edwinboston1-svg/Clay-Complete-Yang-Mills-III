/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubeFieldStaticResponse4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# The dial identity of the means and the covariances of Wilson's measure, and of the cube field

Namespace
`Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D G s β N` on a periodic lattice, for a continuous plaquette function
`s`, as a function of the coupling `β`; the action at the coupling one, `plaqSum s` (module
`SwapDefectSlope4D`); the cube field `plaqCubeCellField s x` and the sum of the cube field over
the sites, `sum_plaqCubeCellField` (root 412): the action is `6 s 1` times that sum.

## What it proves

`wCov s β N F H = E[F H] - E[F] E[H]` and
`wCum3 s β N F H K = E[F H K] - E[F H] E[K] - E[F K] E[H] - E[H K] E[F] + 2 E[F] E[H] E[K]`:
the covariance and the third joint cumulant under the Wilson mean.

* `hasDerivAt_integral_boltzmann_mul`: for a continuous `F` the integral of the Wilson weight
  times `F` has, in the coupling, the derivative the integral of the weight times `F` times the
  action.
* `hasDerivAt_ymExpect4D`: THE DIAL IDENTITY OF A MEAN. The mean of a continuous `F` has, in the
  coupling, the derivative `wCov F (plaqSum s)`.
* `hasDerivAt_wCov`: THE DIAL IDENTITY OF A COVARIANCE. The covariance of two continuous
  functions has, in the coupling, the derivative `wCum3 F H (plaqSum s)`.
* `expect_const_mul_sum`, `expect_mul_const_mul_sum`, `wCov_const_mul_sum_right`,
  `wCum3_const_mul_sum_right`: the mean, the covariance and the third cumulant of a constant
  times a finite sum in the last place.
* `plaqSum_eq_const_mul_sum_cube`, `wCov_action_eq_cube`, `wCum3_action_eq_cube`: where
  `s 1 ≠ 0`, the action is `6 s 1` times the sum of the cube field over the sites, and the
  covariance and the third cumulant with the action are `6 s 1` times the sums over the site
  of those with the cube field.
* `hasDerivAt_ymExpect4D_cube`, `hasDerivAt_wCov_cube`: the two identities with the cube field:
  the derivative of the mean of `F` is `6 s 1 ∑ x, wCov F (cube field at x)`, and the
  derivative of the covariance of `F`, `H` is `6 s 1 ∑ x, wCum3 F H (cube field at x)`.
* `hasDerivAt_cubeCov`: THE DIAL IDENTITY OF THE TWO-POINT FUNCTION OF THE CUBE FIELD. The
  covariance of the cube field at two sites `y`, `z` has, in the coupling, the derivative
  `6 s 1` times the sum over the third site of the third cumulant of the cube field at `y`,
  `z` and that site.

## The domain of the theorems

Every compact group, every continuous plaquette function, every coupling, every periodic
lattice. The identities are exact; no size of the lattice stands in them.

## Its place

THE FIELD IT WORKS TOWARDS: the four-point lower bound of `CoverSpanningCutSetLayer2AHyp` (root
626), through root 2209: there the fourth cumulant of a reflected pair is bounded below by a
squared third cumulant over a two-point function. Here the sum over the third site of the
third cumulant of the cube field is the slope of its two-point function in the coupling.
-/

open MeasureTheory

namespace Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D

open Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D Aperanton.CubeFieldStaticResponse4D

noncomputable section

/-! ## Section 1. The covariance, the third cumulant, and two rules of real numbers -/

/-- The covariance of two functions under the Wilson mean. -/
def wCov {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * H U) - ymExpect4D G s β N F * ymExpect4D G s β N H

/-- The third joint cumulant of three functions under the Wilson mean. -/
def wCum3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H K : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * H U * K U) -
    ymExpect4D G s β N (fun U ↦ F U * H U) * ymExpect4D G s β N K -
    ymExpect4D G s β N (fun U ↦ F U * K U) * ymExpect4D G s β N H -
    ymExpect4D G s β N (fun U ↦ H U * K U) * ymExpect4D G s β N F +
    2 * ymExpect4D G s β N F * ymExpect4D G s β N H * ymExpect4D G s β N K

/-- The value of the rule of the quotient. -/
theorem quotient_rule_value (a b c z : ℝ) (hz : z ≠ 0) :
    (a * z - b * c) / z ^ 2 = a / z - b / z * (c / z) := by
  rw [div_mul_div_comm, div_sub_div _ _ hz (mul_ne_zero hz hz),
    div_eq_div_iff (pow_ne_zero 2 hz) (mul_ne_zero hz (mul_ne_zero hz hz))]
  ring

/-- A finite sum of the combination of the third cumulant. -/
theorem sum_cum_combo {ι : Type*} (t : Finset ι) (a b c d : ι → ℝ) (P Q R : ℝ) :
    ∑ i ∈ t, (a i - P * b i - c i * Q - d i * R + 2 * R * Q * b i) =
      ∑ i ∈ t, a i - P * ∑ i ∈ t, b i - (∑ i ∈ t, c i) * Q - (∑ i ∈ t, d i) * R +
        2 * R * Q * ∑ i ∈ t, b i := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

/-! ## Section 2. The derivative of a mean and of a covariance in the coupling -/

/-- The integral of the Wilson weight times a continuous function is differentiable in the
    coupling; the derivative is the integral of the weight times the function times the
    action. -/
theorem hasDerivAt_integral_boltzmann_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    HasDerivAt
      (fun b : ℝ ↦ ∫ U : Link4D N → G, wilsonBoltzmann4D s b U * F U ∂(linkHaar4D G N))
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (F U * plaqSum s U) ∂(linkHaar4D G N))
      β := by
  have hSc : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ U : Link4D N → G, |plaqSum s U| ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := G)).exists_bound_of_continuousOn hs.continuousOn
    exact ⟨_, abs_plaqSum_le (B := C) fun u ↦ by simpa using hC u (Set.mem_univ u)⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ U : Link4D N → G, |F U| ≤ A := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Link4D N → G)).exists_bound_of_continuousOn
      hF.continuousOn
    exact ⟨C, fun U ↦ by simpa using hC U (Set.mem_univ U)⟩
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA (fun _ ↦ 1))
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ b ∈ Metric.ball β 1,
      ‖wilsonBoltzmann4D s b U * (F U * plaqSum s U)‖ ≤
        Real.exp ((|β| + 1) * B) * (A * B) := by
    refine Filter.Eventually.of_forall fun U b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb1 : |b| ≤ |β| + 1 := by
      have := abs_sub_abs_le_abs_sub b β
      linarith
    have hSU := hB U
    have hFU := hA U
    have hexp : wilsonBoltzmann4D s b U ≤ Real.exp ((|β| + 1) * B) := by
      rw [wilsonBoltzmann4D_eq_exp_plaqSum]
      apply Real.exp_le_exp.mpr
      calc b * plaqSum s U ≤ |b * plaqSum s U| := le_abs_self _
        _ = |b| * |plaqSum s U| := abs_mul _ _
        _ ≤ (|β| + 1) * B := mul_le_mul hb1 hSU (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s b U), abs_mul]
    exact mul_le_mul hexp (mul_le_mul hFU hSU (abs_nonneg _) hA0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ b ∈ Metric.ball β 1,
      HasDerivAt (fun b' : ℝ ↦ wilsonBoltzmann4D s b' U * F U)
        (wilsonBoltzmann4D s b U * (F U * plaqSum s U)) b := by
    refine Filter.Eventually.of_forall fun U b _ ↦ ?_
    have h1 : HasDerivAt (fun b' : ℝ ↦ b' * plaqSum s U) (plaqSum s U) b := by
      simpa using (hasDerivAt_id b).mul_const (plaqSum s U)
    have h2 : HasDerivAt (fun b' : ℝ ↦ wilsonBoltzmann4D s b' U)
        (wilsonBoltzmann4D s b U * plaqSum s U) b := h1.exp
    have h3 := h2.mul_const (F U)
    have e : wilsonBoltzmann4D s b U * plaqSum s U * F U =
        wilsonBoltzmann4D s b U * (F U * plaqSum s U) := by ring
    rw [e] at h3
    exact h3
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (b : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s b U * F U)
    (F' := fun (b : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s b U * (F U * plaqSum s U))
    (x₀ := β) (bound := fun _ ↦ Real.exp ((|β| + 1) * B) * (A * B))
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b ↦
      ((continuous_wilsonBoltzmann4D G (N := N) hs b).mul hF).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G (N := N) hs β).mul hF))
    ((continuous_wilsonBoltzmann4D G (N := N) hs β).mul (hF.mul hSc)).aestronglyMeasurable
    h_bound (integrable_const _) h_diff
  exact key.2

/-- **The dial identity of a mean.** The Wilson mean of a continuous function is differentiable
    in the coupling; its derivative is the covariance of the function with the action. -/
theorem hasDerivAt_ymExpect4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N F) (wCov s β N F (plaqSum s)) β := by
  have hnum := hasDerivAt_integral_boltzmann_mul hs β N hF
  have hZ := hasDerivAt_wilsonPartition4D hs β N
  have hZne : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  have hdiv := hnum.div hZ hZne
  have e : ((∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U * (F U * plaqSum s U) ∂(linkHaar4D G N)) *
        wilsonPartition4D G s β N -
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) *
        ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * plaqSum s U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N ^ 2 = wCov s β N F (plaqSum s) := by
    unfold wCov ymExpect4D
    exact quotient_rule_value _ _ _ _ hZne
  exact hdiv.congr_deriv e

/-- **The dial identity of a covariance.** The covariance of two continuous functions under the
    Wilson mean is differentiable in the coupling; its derivative is their third joint cumulant
    with the action. -/
theorem hasDerivAt_wCov {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) :
    HasDerivAt (fun b : ℝ ↦ wCov s b N F H) (wCum3 s β N F H (plaqSum s)) β := by
  have h12 : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ F U * H U))
      (wCov s β N (fun U ↦ F U * H U) (plaqSum s)) β :=
    hasDerivAt_ymExpect4D hs β N (hF.mul hH)
  have h1 := hasDerivAt_ymExpect4D hs β N hF
  have h2 := hasDerivAt_ymExpect4D hs β N hH
  have h : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ F U * H U) -
        ymExpect4D G s b N F * ymExpect4D G s b N H)
      (wCov s β N (fun U ↦ F U * H U) (plaqSum s) -
        (wCov s β N F (plaqSum s) * ymExpect4D G s β N H +
          ymExpect4D G s β N F * wCov s β N H (plaqSum s))) β := h12.sub (h1.mul h2)
  refine h.congr_deriv ?_
  unfold wCov wCum3
  ring

/-! ## Section 3. A constant times a finite sum in the last place -/

/-- The mean of a constant times a finite sum. -/
theorem expect_const_mul_sum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (c : ℝ) {ι : Type*} (t : Finset ι)
    (K : ι → (Link4D N → G) → ℝ) (hK : ∀ i ∈ t, Continuous (K i)) :
    ymExpect4D G s β N (fun U ↦ c * ∑ i ∈ t, K i U) =
      c * ∑ i ∈ t, ymExpect4D G s β N (K i) := by
  have e : ymExpect4D G s β N (fun U ↦ c * ∑ i ∈ t, K i U) =
      c * ymExpect4D G s β N (fun U ↦ ∑ i ∈ t, K i U) :=
    ymExpect4D_const_mul G s β N c _
  rw [e, Aperanton.Peristrophe.ymExpect4D_sum hs β t K hK]

/-- The mean of a continuous function times a constant times a finite sum. -/
theorem expect_mul_const_mul_sum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {X : (Link4D N → G) → ℝ} (hX : Continuous X)
    (c : ℝ) {ι : Type*} (t : Finset ι)
    (K : ι → (Link4D N → G) → ℝ) (hK : ∀ i ∈ t, Continuous (K i)) :
    ymExpect4D G s β N (fun U ↦ X U * (c * ∑ i ∈ t, K i U)) =
      c * ∑ i ∈ t, ymExpect4D G s β N (fun U ↦ X U * K i U) := by
  have h1 : (fun U : Link4D N → G ↦ X U * (c * ∑ i ∈ t, K i U)) =
      fun U ↦ c * ∑ i ∈ t, X U * K i U := by
    funext U
    rw [← Finset.mul_sum t (fun i ↦ K i U) (X U)]
    ring
  rw [h1]
  exact expect_const_mul_sum hs β N c t (fun i U ↦ X U * K i U)
    (fun i hi ↦ hX.mul (hK i hi))

/-- The covariance with a constant times a finite sum in the second place. -/
theorem wCov_const_mul_sum_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (c : ℝ) {ι : Type*} (t : Finset ι)
    (K : ι → (Link4D N → G) → ℝ) (hK : ∀ i ∈ t, Continuous (K i)) :
    wCov s β N F (fun U ↦ c * ∑ i ∈ t, K i U) = c * ∑ i ∈ t, wCov s β N F (K i) := by
  have e1 : ymExpect4D G s β N (fun U ↦ F U * (c * ∑ i ∈ t, K i U)) =
      c * ∑ i ∈ t, ymExpect4D G s β N (fun U ↦ F U * K i U) :=
    expect_mul_const_mul_sum hs β N hF c t K hK
  have e2 := expect_const_mul_sum hs β N c t K hK
  change ymExpect4D G s β N (fun U ↦ F U * (c * ∑ i ∈ t, K i U)) -
      ymExpect4D G s β N F * ymExpect4D G s β N (fun U ↦ c * ∑ i ∈ t, K i U) =
    c * ∑ i ∈ t, (ymExpect4D G s β N (fun U ↦ F U * K i U) -
      ymExpect4D G s β N F * ymExpect4D G s β N (K i))
  rw [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The third cumulant with a constant times a finite sum in the third place. -/
theorem wCum3_const_mul_sum_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (c : ℝ) {ι : Type*} (t : Finset ι)
    (K : ι → (Link4D N → G) → ℝ) (hK : ∀ i ∈ t, Continuous (K i)) :
    wCum3 s β N F H (fun U ↦ c * ∑ i ∈ t, K i U) =
      c * ∑ i ∈ t, wCum3 s β N F H (K i) := by
  have e1 : ymExpect4D G s β N (fun U ↦ F U * H U * (c * ∑ i ∈ t, K i U)) =
      c * ∑ i ∈ t, ymExpect4D G s β N (fun U ↦ F U * H U * K i U) :=
    expect_mul_const_mul_sum hs β N (hF.mul hH) c t K hK
  have e2 := expect_const_mul_sum hs β N c t K hK
  have e3 : ymExpect4D G s β N (fun U ↦ F U * (c * ∑ i ∈ t, K i U)) =
      c * ∑ i ∈ t, ymExpect4D G s β N (fun U ↦ F U * K i U) :=
    expect_mul_const_mul_sum hs β N hF c t K hK
  have e4 : ymExpect4D G s β N (fun U ↦ H U * (c * ∑ i ∈ t, K i U)) =
      c * ∑ i ∈ t, ymExpect4D G s β N (fun U ↦ H U * K i U) :=
    expect_mul_const_mul_sum hs β N hH c t K hK
  change ymExpect4D G s β N (fun U ↦ F U * H U * (c * ∑ i ∈ t, K i U)) -
      ymExpect4D G s β N (fun U ↦ F U * H U) *
        ymExpect4D G s β N (fun U ↦ c * ∑ i ∈ t, K i U) -
      ymExpect4D G s β N (fun U ↦ F U * (c * ∑ i ∈ t, K i U)) * ymExpect4D G s β N H -
      ymExpect4D G s β N (fun U ↦ H U * (c * ∑ i ∈ t, K i U)) * ymExpect4D G s β N F +
      2 * ymExpect4D G s β N F * ymExpect4D G s β N H *
        ymExpect4D G s β N (fun U ↦ c * ∑ i ∈ t, K i U) =
    c * ∑ i ∈ t, (ymExpect4D G s β N (fun U ↦ F U * H U * K i U) -
      ymExpect4D G s β N (fun U ↦ F U * H U) * ymExpect4D G s β N (K i) -
      ymExpect4D G s β N (fun U ↦ F U * K i U) * ymExpect4D G s β N H -
      ymExpect4D G s β N (fun U ↦ H U * K i U) * ymExpect4D G s β N F +
      2 * ymExpect4D G s β N F * ymExpect4D G s β N H * ymExpect4D G s β N (K i))
  rw [e1, e2, e3, e4, sum_cum_combo]
  ring

/-! ## Section 4. The action as a sum of the cube field, and the two identities with it -/

/-- Where `s 1 ≠ 0`, the action is `6 s 1` times the sum of the cube field over the sites. -/
theorem plaqSum_eq_const_mul_sum_cube {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (hs1 : s 1 ≠ 0)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    plaqSum s U = 6 * s 1 * ∑ x : Site4D N, plaqCubeCellField s x U := by
  have h6 : (6 : ℝ) * s 1 ≠ 0 := mul_ne_zero (by norm_num) hs1
  rw [sum_plaqCubeCellField s U, mul_div_assoc', mul_div_cancel_left₀ _ h6]

/-- The covariance with the action is `6 s 1` times the sum over the sites of the covariances
    with the cube field. -/
theorem wCov_action_eq_cube {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (hs1 : s 1 ≠ 0)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) :
    wCov s β N F (plaqSum s) =
      6 * s 1 * ∑ x : Site4D N, wCov s β N F (plaqCubeCellField s x) := by
  have hS : (plaqSum s : (Link4D N → G) → ℝ) =
      fun U ↦ 6 * s 1 * ∑ x : Site4D N, plaqCubeCellField s x U :=
    funext fun U ↦ plaqSum_eq_const_mul_sum_cube s hs1 U
  rw [hS]
  exact wCov_const_mul_sum_right hs β N hF (6 * s 1) Finset.univ
    (fun x ↦ plaqCubeCellField s x) (fun x _ ↦ continuous_plaqCubeCellField hs x)

/-- The third cumulant with the action is `6 s 1` times the sum over the sites of the third
    cumulants with the cube field. -/
theorem wCum3_action_eq_cube {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (hs1 : s 1 ≠ 0)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) :
    wCum3 s β N F H (plaqSum s) =
      6 * s 1 * ∑ x : Site4D N, wCum3 s β N F H (plaqCubeCellField s x) := by
  have hS : (plaqSum s : (Link4D N → G) → ℝ) =
      fun U ↦ 6 * s 1 * ∑ x : Site4D N, plaqCubeCellField s x U :=
    funext fun U ↦ plaqSum_eq_const_mul_sum_cube s hs1 U
  rw [hS]
  exact wCum3_const_mul_sum_right hs β N hF hH (6 * s 1) Finset.univ
    (fun x ↦ plaqCubeCellField s x) (fun x _ ↦ continuous_plaqCubeCellField hs x)

/-- The derivative of a mean in the coupling is `6 s 1` times the sum over the sites of the
    covariances with the cube field. -/
theorem hasDerivAt_ymExpect4D_cube {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (hs1 : s 1 ≠ 0)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) :
    HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N F)
      (6 * s 1 * ∑ x : Site4D N, wCov s β N F (plaqCubeCellField s x)) β :=
  (hasDerivAt_ymExpect4D hs β N hF).congr_deriv (wCov_action_eq_cube hs hs1 β N hF)

/-- The derivative of a covariance in the coupling is `6 s 1` times the sum over the sites of
    the third cumulants with the cube field. -/
theorem hasDerivAt_wCov_cube {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (hs1 : s 1 ≠ 0)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) :
    HasDerivAt (fun b : ℝ ↦ wCov s b N F H)
      (6 * s 1 * ∑ x : Site4D N, wCum3 s β N F H (plaqCubeCellField s x)) β :=
  (hasDerivAt_wCov hs β N hF hH).congr_deriv (wCum3_action_eq_cube hs hs1 β N hF hH)

/-- **The dial identity of the two-point function of the cube field.** The covariance of the
    cube field at two sites has, in the coupling, the derivative `6 s 1` times the sum over
    the third site of the third cumulant of the cube field at the three sites. -/
theorem hasDerivAt_cubeCov {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (hs1 : s 1 ≠ 0)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (y z : Site4D N) :
    HasDerivAt
      (fun b : ℝ ↦ wCov s b N (plaqCubeCellField s y) (plaqCubeCellField s z))
      (6 * s 1 * ∑ x : Site4D N,
        wCum3 s β N (plaqCubeCellField s y) (plaqCubeCellField s z)
          (plaqCubeCellField s x)) β :=
  hasDerivAt_wCov_cube hs hs1 β N (continuous_plaqCubeCellField hs y)
    (continuous_plaqCubeCellField hs z)

end

end Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
