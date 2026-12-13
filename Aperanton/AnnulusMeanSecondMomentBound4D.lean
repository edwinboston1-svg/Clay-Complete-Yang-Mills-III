/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanIncrementDecomposition4D

/-!
# The second moment of the annulus mean is at most the single-site variance
  (`Aperanton.AnnulusMeanSecondMomentBound4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 16
(commit `e0e74d0e85`), rows `Y1` to `Y4`.

## What this file proves

- `Y1` (`ymExpect4D_sq_sub_const_eq_ballCondExpect_split`): the law of total variance for the
  conditioning over a ball: for continuous `s` and `Φ` and every constant `c`,
  `E (Φ - c) ^ 2 = E (ballCondExpect R Φ - c) ^ 2 + E (Φ - ballCondExpect R Φ) ^ 2`.
- `Y2` (`ymExpect4D_sq_ballCondExpect_sub_const_le`):
  `E (ballCondExpect R Φ - c) ^ 2 ≤ E (Φ - c) ^ 2`.
- `Y3` (`ymExpect4D_sq_annulusCondCentred_le`): for `1 ≤ R`,
  `E (annulusCondCentred R ψ z) ^ 2 ≤ E (ballCondExpect R (ψ z) - fieldMean ψ) ^ 2`.
- `Y4` (`ymExpect4D_sq_annulusCondCentred_le_fieldVar`): at the centre `0`,
  `E (annulusCondCentred R ψ 0) ^ 2 ≤ fieldVar ψ`, at every coupling, every radius `R ≥ 1` and
  every side, with no hypothesis on Wilson's measure.

## What this file does not prove

The bound `Y4` carries no decay in the radius `R`. The moment hypothesis `hmgf` asks an
exponential moment of `R ^ 4 * |annulusCondCentred R ψ 0|`, which needs the second moment to be
of the order `R ^ (-8)` and more; nothing of that order is proved here. No bound of `fieldVar`
is proved here. `ColdPairSpanningCutSetMGFHyp` and `CubeChartMGFIdentityHyp` are not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentBound4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D

noncomputable section

/-- The Wilson expectation of a square is nonnegative. -/
private lemma ymExpect4D_sq_nonneg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F U ^ 2) := by
  unfold ymExpect4D
  exact div_nonneg
    (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (sq_nonneg _))
    (wilsonPartition4D_pos G hs β N).le

/-! ## Section 1 (`Y1`, `Y2`). The law of total variance for the ball conditioning -/

/-- **`Y1` (`ymExpect4D_sq_sub_const_eq_ballCondExpect_split`).** The second moment of a
    continuous function about a constant is the second moment of its conditional expectation
    over a ball about that constant plus the second moment of the remainder. -/
theorem ymExpect4D_sq_sub_const_eq_ballCondExpect_split
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := by
  have hb : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hbc : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M R z Φ U - c) := hb.sub continuous_const
  have hrem : Continuous (fun U : Link4D (cube4 M) → G ↦
      Φ U - ballCondExpect G s β M R z Φ U) := hΦ.sub hb
  have hext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) →
      ballCondExpect G s β M R z Φ U₁ - c = ballCondExpect G s β M R z Φ U₂ - c := by
    intro U₁ U₂ h
    rw [ballCondExpect_congr_exterior G s β z Φ h]
  have hdlr := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R) z hbc hΦ hext
  have hT1 : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) * Φ U) := hbc.mul hΦ
  have hT2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) * ballCondExpect G s β M R z Φ U) := hbc.mul hb
  have hfunx : (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) * (Φ U - ballCondExpect G s β M R z Φ U)) =
      fun U ↦ (ballCondExpect G s β M R z Φ U - c) * Φ U -
        (ballCondExpect G s β M R z Φ U - c) * ballCondExpect G s β M R z Φ U := by
    funext U
    ring
  have hcross : ymExpect4D G s β (cube4 M) (fun U ↦
      (ballCondExpect G s β M R z Φ U - c) * (Φ U - ballCondExpect G s β M R z Φ U)) = 0 := by
    rw [hfunx, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) hT1 hT2, hdlr,
      sub_self]
  have hB2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) ^ 2) := hbc.pow 2
  have hD2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      (Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := hrem.pow 2
  have hS : Continuous (fun U : Link4D (cube4 M) → G ↦
      (ballCondExpect G s β M R z Φ U - c) ^ 2 +
        (Φ U - ballCondExpect G s β M R z Φ U) ^ 2) := hB2.add hD2
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      2 * ((ballCondExpect G s β M R z Φ U - c) *
        (Φ U - ballCondExpect G s β M R z Φ U))) := continuous_const.mul (hbc.mul hrem)
  have hfun : (fun U : Link4D (cube4 M) → G ↦ (Φ U - c) ^ 2) =
      fun U ↦ ((ballCondExpect G s β M R z Φ U - c) ^ 2 +
          (Φ U - ballCondExpect G s β M R z Φ U) ^ 2) +
        2 * ((ballCondExpect G s β M R z Φ U - c) *
          (Φ U - ballCondExpect G s β M R z Φ U)) := by
    funext U
    ring
  rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hS hX,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hB2 hD2,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) 2
      (fun U ↦ (ballCondExpect G s β M R z Φ U - c) *
        (Φ U - ballCondExpect G s β M R z Φ U)),
    hcross, mul_zero, add_zero]

/-- **`Y2` (`ymExpect4D_sq_ballCondExpect_sub_const_le`).** Conditioning over a ball does not
    raise the second moment about a constant. -/
theorem ymExpect4D_sq_ballCondExpect_sub_const_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (Φ U - c) ^ 2) := by
  have h := ymExpect4D_sq_sub_const_eq_ballCondExpect_split G hs β (R := R) z hΦ c
  have hnn := ymExpect4D_sq_nonneg G hs β (cube4 M)
    (fun U ↦ Φ U - ballCondExpect G s β M R z Φ U)
  linarith

/-! ## Section 2 (`Y3`, `Y4`). The annulus mean -/

/-- A telescoping bound for an outer term plus a sum with weights of square at most one. -/
private lemma outer_add_weighted_le (e q : ℕ → ℝ) (R : ℕ) (hq : ∀ i, 0 ≤ q i)
    (hstep : ∀ i, e i = e (i + 1) + q i) (w : Fin R → ℝ) (hw : ∀ i, w i ^ 2 ≤ 1) :
    e R + ∑ i : Fin R, w i ^ 2 * q i ≤ e 0 := by
  have htel : ∑ i : Fin R, q i = e 0 - e R := by
    have hqi : ∀ i, q i = e i - e (i + 1) := fun i ↦ by linarith [hstep i]
    rw [Fin.sum_univ_eq_sum_range q R, Finset.sum_congr rfl fun i _ ↦ hqi i,
      Finset.sum_range_sub']
  have hle : ∑ i : Fin R, w i ^ 2 * q i ≤ ∑ i : Fin R, q i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hq i) (hw i)
  linarith

/-- **`Y3` (`ymExpect4D_sq_annulusCondCentred_le`).** The second moment of the annulus mean is
    at most the second moment of the conditional expectation over the inner ball, centred. -/
theorem ymExpect4D_sq_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ) ^ 2) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hw : ∀ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 ≤ 1 := fun i ↦ by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have h0 : (0 : ℝ) ≤ (((i : ℕ) : ℝ) + 1) / (R : ℝ) := by positivity
    have hle : (((i : ℕ) : ℝ) + 1) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr h1
    calc ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = 1 := one_pow 2
  rw [ymExpect4D_sq_annulusCondCentred G hs β hR z hψ]
  exact outer_add_weighted_le
    (fun k ↦ ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + k) z (ψ z) U - fieldMean s β (cube4 M) ψ) ^ 2))
    (fun k ↦ ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + k) z (ψ z) U -
        ballCondExpect G s β M (R + (k + 1)) z (ψ z) U) ^ 2))
    R
    (fun k ↦ ymExpect4D_sq_nonneg G hs β (cube4 M)
      (fun U ↦ ballCondExpect G s β M (R + k) z (ψ z) U -
        ballCondExpect G s β M (R + (k + 1)) z (ψ z) U))
    (fun k ↦ ymExpect4D_sq_ballCondExpect_sub_const G hs β (r := R + k) (R := R + (k + 1))
      (by omega) z hψ (fieldMean s β (cube4 M) ψ))
    (fun i ↦ (((i : ℕ) : ℝ) + 1) / (R : ℝ)) hw

/-- **`Y4` (`ymExpect4D_sq_annulusCondCentred_le_fieldVar`).** At the centre `0` the second
    moment of the annulus mean is at most the single-site variance of the field. -/
theorem ymExpect4D_sq_annulusCondCentred_le_fieldVar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2) ≤
      fieldVar s β (cube4 M) ψ := by
  have h1 := ymExpect4D_sq_annulusCondCentred_le G hs β hR (ψ := ψ) 0 hψ
  have h2 := ymExpect4D_sq_ballCondExpect_sub_const_le G hs β (R := R) 0 hψ
    (fieldMean s β (cube4 M) ψ)
  unfold fieldVar
  exact h1.trans h2

end

end Aperanton.AnnulusMeanSecondMomentBound4D
