/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentAverage4D

/-!
# The conditional second moment is a sum over single shells
  (`Aperanton.ConditionalVarianceShellDecomposition4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 23
(commit `1609a40155`), rows `S0` to `S4`.

Write `κ r = ballCondExpect r Φ` for Wilson's conditional expectation of `Φ` over the ball of
radius `r`, and `d i = κ i - κ (i + 1)` for its increment when the shell of links between the
radii `i` and `i + 1` is added to the ball.

## What this file proves

- `S0` (`torusInfDist_le_side`): `torusInfDist M x y ≤ M`.
- `S1` (`ballCondExpect_eq_ymExpect4D_of_cover`, `ballCondExpect_eq_ymExpect4D_of_side_le`): if
  every link is in the ball of radius `r`, in particular when `M ≤ r`, then for continuous `Φ`
  the conditional expectation over that ball is the Wilson expectation of `Φ`, at every
  configuration.
- `S2` (`ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments`): for every `R`, `n` and
  constant `c`, `E (κ R - c) ^ 2 = E (κ (R + n) - c) ^ 2 + ∑ i < n, E (d (R + i)) ^ 2`.
- `S3` (`ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments`): for `M ≤ R + n`,
  `E (κ R - E Φ) ^ 2 = ∑ i < n, E (d (R + i)) ^ 2`.
- `S4` (`ymExpect4D_sq_annulusCondCentred_eq_weighted_shells`): for `1 ≤ R` and
  `M ≤ R + R + n`, the second moment of the annulus mean at the centre `0` is
  `∑ i < R, ((i + 1) / R) ^ 2 * E (d (R + i)) ^ 2 + ∑ i < n, E (d (R + R + i)) ^ 2`.

## What this file does not prove

No bound of a shell term `E (d i) ^ 2` is proved: every statement here is an identity. The decay
of the conditional second moment in the radius is not proved, and no exponential moment is
bounded. `ColdPairSpanningCutSetMGFHyp` and `CubeChartMGFIdentityHyp` are not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ConditionalVarianceShellDecomposition4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D

noncomputable section

/-! ## Section 1 (`S0`, `S1`). A ball that holds every link -/

/-- **`S0` (`torusInfDist_le_side`).** The periodic distance on the torus of side `M` is at most
    `M`. -/
theorem torusInfDist_le_side {M : ℕ} [NeZero M] (x y : Site4D (cube4 M)) :
    torusInfDist M x y ≤ M := by
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  unfold torusCoordDist
  have hlt := ZMod.val_lt (x μ - y μ)
  exact (min_le_left _ _).trans (le_of_lt hlt)

/-- **`S1` (`ballCondExpect_eq_ymExpect4D_of_cover`).** If every link is in the ball, the
    conditional expectation of a continuous function over the ball is its Wilson expectation,
    at every configuration. -/
theorem ballCondExpect_eq_ymExpect4D_of_cover
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (hcov : ∀ e : Link4D (cube4 M), ballLinkPred M r z e)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ := by
  have hconst : ∀ W₁ W₂ : Link4D (cube4 M) → G,
      ballCondExpect G s β M r z Φ W₁ = ballCondExpect G s β M r z Φ W₂ := fun W₁ W₂ ↦
    ballCondExpect_congr_exterior G s β z Φ (fun e he ↦ absurd (hcov e) he)
  have hmean := ymExpect4D_ballCondExpect_eq G hs β (r := r) z hΦ
  have hfun : (fun _ : Link4D (cube4 M) → G ↦ ballCondExpect G s β M r z Φ W) =
      ballCondExpect G s β M r z Φ := by
    funext W'
    exact hconst W W'
  calc ballCondExpect G s β M r z Φ W
      = ymExpect4D G s β (cube4 M) (fun _ ↦ ballCondExpect G s β M r z Φ W) :=
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) _).symm
    _ = ymExpect4D G s β (cube4 M) (ballCondExpect G s β M r z Φ) := by rw [hfun]
    _ = ymExpect4D G s β (cube4 M) Φ := hmean

/-- **`S1`, at a radius of at least the side (`ballCondExpect_eq_ymExpect4D_of_side_le`).** -/
theorem ballCondExpect_eq_ymExpect4D_of_side_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hMr : M ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_cover G hs β z
    (fun e ↦ (torusInfDist_le_side z e.1).trans hMr) hΦ W

/-! ## Section 2 (`S2`, `S3`). The conditional second moment telescopes over the shells -/

/-- **`S2` (`ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments`).** The second moment
    about a constant of the conditional expectation over the ball of radius `R` is the one at
    the radius `R + n` plus the second moments of the `n` shell increments between them. -/
theorem ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) (R n : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M (R + n) z Φ U - c) ^ 2) +
        ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + (i + 1)) z Φ U) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ,
      ymExpect4D_sq_ballCondExpect_sub_const G hs β (r := R + n) (R := R + (n + 1))
        (by omega) z hΦ c]
    ring

/-- **`S3` (`ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments`).** When the ball of
    radius `R + n` holds every link, the second moment about the mean of the conditional
    expectation over the ball of radius `R` is the sum of the second moments of the `n` shell
    increments beyond `R`. -/
theorem ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (R n : ℕ) (hcov : M ≤ R + n) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R z Φ U - ymExpect4D G s β (cube4 M) Φ) ^ 2) =
      ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M (R + i) z Φ U -
          ballCondExpect G s β M (R + (i + 1)) z Φ U) ^ 2) := by
  have hzero : ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + n) z Φ U - ymExpect4D G s β (cube4 M) Φ) ^ 2) =
      0 := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        (ballCondExpect G s β M (R + n) z Φ U - ymExpect4D G s β (cube4 M) Φ) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      funext U
      rw [ballCondExpect_eq_ymExpect4D_of_side_le G hs β hcov z hΦ U]
      ring
    rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M)]
  rw [ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments G hs β z hΦ
    (ymExpect4D G s β (cube4 M) Φ) R n, hzero, zero_add]

/-! ## Section 3 (`S4`). The annulus mean as a weighted sum over shells -/

/-- **`S4` (`ymExpect4D_sq_annulusCondCentred_eq_weighted_shells`).** At the centre `0`, when the
    ball of radius `R + R + n` holds every link, the second moment of the annulus mean is the
    sum of the second moments of the shell increments, with the weights `((i + 1) / R) ^ 2` on
    the `R` shells of the annulus and `1` on the `n` shells beyond. -/
theorem ymExpect4D_sq_annulusCondCentred_eq_weighted_shells
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) (n : ℕ)
    (hcov : M ≤ R + R + n) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2) =
      ∑ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 *
          ymExpect4D G s β (cube4 M)
            (fun U ↦ (ballCondExpect G s β M (R + i) 0 (ψ 0) U -
              ballCondExpect G s β M (R + (i + 1)) 0 (ψ 0) U) ^ 2) +
        ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + R + i) 0 (ψ 0) U -
            ballCondExpect G s β M (R + R + (i + 1)) 0 (ψ 0) U) ^ 2) := by
  have hm : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ 0) := rfl
  rw [ymExpect4D_sq_annulusCondCentred G hs β hR 0 hψ, hm,
    ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments G hs β 0 hψ (R + R) n hcov,
    add_comm]

end

end Aperanton.ConditionalVarianceShellDecomposition4D
