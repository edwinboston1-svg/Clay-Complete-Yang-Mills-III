/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallConditionalTowerLaw4D

/-!
# The increments of Wilson's conditional expectations are orthogonal, and the conditional second
  moment falls with the radius (`Aperanton.NestedBallIncrementOrthogonality4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 11
(commit `e0e88f03d2`), rows `X1` to `X4`. They serve the item `E4` ("the variance sum") of the
claim map's second plan of 2026-11-26.

## What this file proves

- `X1` (`ymExpect4D_mul_increment_eq_zero`): for `r ≤ R`, a continuous `Φ` and a continuous
  `G_ext` that reads the exterior of the ball of radius `R` only, the Wilson expectation of
  `G_ext * (ballCondExpect r Φ - ballCondExpect R Φ)` is `0`.
- `X2` (`ymExpect4D_increment_orthogonal`): for `r₁ ≤ R₁ ≤ r₂ ≤ R₂`, one centre and two
  continuous functions, the increment of the first over `[r₁, R₁]` and the increment of the
  second over `[r₂, R₂]` are orthogonal under Wilson's measure.
- `X3` (`ymExpect4D_sq_ballCondExpect_sub_const`): for `r ≤ R` and every constant `c`,
  `E (ballCondExpect r Φ - c) ^ 2 = E (ballCondExpect R Φ - c) ^ 2 +
  E (ballCondExpect r Φ - ballCondExpect R Φ) ^ 2`.
- `X4` (`ymExpect4D_sq_ballCondExpect_sub_const_anti`): the second moment about any constant
  falls as the ball grows.

## What this file does not prove

No bound of the second moment of an increment is proved here, and no exponential moment. `X3`
is an identity between three second moments and says nothing of their size; the size of
`E (ballCondExpect r Φ - ballCondExpect R Φ) ^ 2` at the radii of the annulus is part of the
moment hypothesis `hmgf` and stays open. `ColdPairSpanningCutSetMGFHyp` and
`CubeChartMGFIdentityHyp` are not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NestedBallIncrementOrthogonality4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

/-- **`X1` (`ymExpect4D_mul_increment_eq_zero`).** An increment of the conditional expectations
    is orthogonal to every continuous function of the exterior of the larger ball. -/
theorem ymExpect4D_mul_increment_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {G_ext : (Link4D (cube4 M) → G) → ℝ} (hG : Continuous G_ext)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ G_ext U *
        (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U)) = 0 := by
  have ha : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hb : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hinc : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) := ha.sub hb
  rw [ymExpect4D_mul_ballCondExpect_eq G hs β (r := R) z hG hinc hG_ext]
  have hzero : (fun U : Link4D (cube4 M) → G ↦ G_ext U *
      ballCondExpect G s β M R z
        (fun U ↦ ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) U) =
      fun _ ↦ 0 := by
    funext U
    rw [ballCondExpect_increment_condMean_zero G hs β hrR z hΦ U, mul_zero]
  rw [hzero]
  unfold ymExpect4D
  simp

/-- **`X2` (`ymExpect4D_increment_orthogonal`).** Increments over disjoint radius ranges are
    orthogonal under Wilson's measure. -/
theorem ymExpect4D_increment_orthogonal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ R₁ r₂ R₂ : ℕ} [NeZero M]
    (h1 : r₁ ≤ R₁) (h12 : R₁ ≤ r₂) (h2 : r₂ ≤ R₂)
    (z : Site4D (cube4 M)) {Φ Ψ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M r₂ z Ψ U - ballCondExpect G s β M R₂ z Ψ U) *
        (ballCondExpect G s β M r₁ z Φ U - ballCondExpect G s β M R₁ z Φ U)) = 0 := by
  have ha : Continuous (ballCondExpect G s β M r₂ z Ψ) :=
    (continuous_ballCondExpect G hs β M r₂ z hΨ).2
  have hb : Continuous (ballCondExpect G s β M R₂ z Ψ) :=
    (continuous_ballCondExpect G hs β M R₂ z hΨ).2
  have hG : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M r₂ z Ψ U - ballCondExpect G s β M R₂ z Ψ U) := ha.sub hb
  refine ymExpect4D_mul_increment_eq_zero G hs β h1 z hΦ hG ?_
  intro U₁ U₂ h
  have hr₂ : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M r₂ z e → U₁ e = U₂ e :=
    fun e he ↦ h e fun hin ↦ he (ballLinkPred_mono h12 z hin)
  have hR₂ : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M R₂ z e → U₁ e = U₂ e :=
    fun e he ↦ h e fun hin ↦ he (ballLinkPred_mono (h12.trans h2) z hin)
  change ballCondExpect G s β M r₂ z Ψ U₁ - ballCondExpect G s β M R₂ z Ψ U₁ =
    ballCondExpect G s β M r₂ z Ψ U₂ - ballCondExpect G s β M R₂ z Ψ U₂
  rw [ballCondExpect_congr_exterior G s β z Ψ hr₂, ballCondExpect_congr_exterior G s β z Ψ hR₂]

/-- **`X3` (`ymExpect4D_sq_ballCondExpect_sub_const`).** The second moment of the conditional
    expectation about a constant splits along the radius. -/
theorem ymExpect4D_sq_ballCondExpect_sub_const
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M r z Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := by
  have ha : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hb : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hbc : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M R z Φ U - c) := hb.sub continuous_const
  have hab : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) := ha.sub hb
  have hcross := ymExpect4D_mul_increment_eq_zero G hs β hrR z hΦ hbc (fun U₁ U₂ h ↦ by
    rw [ballCondExpect_congr_exterior G s β z Φ h])
  have hB2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) ^ 2) := hbc.pow 2
  have hD2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := hab.pow 2
  have hS : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) ^ 2 +
        (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := hB2.add hD2
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      2 * ((ballCondExpect G s β M R z Φ U - c) *
        (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U))) :=
    continuous_const.mul (hbc.mul hab)
  have hfun : (fun U : Link4D (cube4 M) → G ↦ (ballCondExpect G s β M r z Φ U - c) ^ 2) =
      fun U ↦ ((ballCondExpect G s β M R z Φ U - c) ^ 2 +
          (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) +
        2 * ((ballCondExpect G s β M R z Φ U - c) *
          (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U)) := by
    funext U
    ring
  rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hS hX,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hB2 hD2,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) 2
      (fun U ↦ (ballCondExpect G s β M R z Φ U - c) *
        (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U)),
    hcross, mul_zero, add_zero]

/-- **`X4` (`ymExpect4D_sq_ballCondExpect_sub_const_anti`).** The second moment of the
    conditional expectation about a constant falls as the ball grows. -/
theorem ymExpect4D_sq_ballCondExpect_sub_const_anti
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M r z Φ U - c) ^ 2) := by
  have hnn : 0 ≤ ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := by
    unfold ymExpect4D
    exact div_nonneg
      (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (sq_nonneg _))
      (wilsonPartition4D_pos G hs β (cube4 M)).le
  have h := ymExpect4D_sq_ballCondExpect_sub_const G hs β hrR z hΦ c
  linarith

end

end Aperanton.NestedBallIncrementOrthogonality4D
