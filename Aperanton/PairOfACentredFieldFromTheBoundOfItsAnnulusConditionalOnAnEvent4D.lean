/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# The pair of a centred field from the bound of its annulus conditional on an event

Namespace `Aperanton.PairFromTheAnnulusBound4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The mean `ymExpect4D` under Wilson's weight, the annulus conditional `annulusCondCentred` of a
field, and the bound of the mean of a product of centred fields at separated sites by the
moments of their annulus conditionals at the origin
(`abs_ymExpect4D_centred_prod_le_annulus_moment` of `UVCompositeOperatorLocalization4D`).

## What it proves

* `pow_le_factorial_mul_exp`: `y ^ n ≤ n! exp y` for `y ≥ 0`.
* `integrable_boltzmann_mul_indicator_one`: Wilson's weight times the indicator of a
  measurable event is integrable.
* `ymExpect4D_sq_le_of_bound_on_event`: for a continuous `F`, a measurable event `E` and a
  function `Y ≥ 0` on `E`: if `|F| ≤ A Y ^ L` on `E`, the mean of `exp Y` on `E` is at most
  `Mg`, the weight of the complement of `E` is at most `ε`, and `|F| ≤ B` everywhere, then the
  mean of `F ^ 2` is at most `A ^ 2 (2 L)! Mg + B ^ 2 ε`.
* `abs_ymExpect4D_centred_pair_le_of_annulus_bound`: for a continuous field that is covariant
  under the shifts and reads the links within `r_loc ≤ R` of its site, at two sites `4 R + 3`
  apart: under those bounds for its annulus conditional at the origin at the radius `R`, the
  size of the mean of the product of the centred field at the two sites is at most
  `A ^ 2 (2 L)! Mg + B ^ 2 ε`.
* `abs_ymExpect4D_centred_pair_le_of_annulus_bound_supNorm`: the same with `B` twice the sup
  norm of the field at the origin, which needs no hypothesis.

## Why

The tower statement bounds the annulus conditional of every channel on an event (its first
dynamical conjunct; `AnnulusBoundOfTheTowerAtScheduleHyp` of root 2571) and, in other
conjuncts, asks floors of pairs. A bound from above of a pair at two separated sites follows
from the first alone; the kernel held the identity behind it and no statement of this bound.
It is the step from the bound of the annulus conditional of a curvature channel to a bound of
the pair of the scaled field, which the reading of section 17 of
`proofplan_1219/hb/tower_1224/CLAUSES.md` uses at the desk.

## The controls

With `E` the whole space, `Y = 0`, `L = 0`, `Mg = 1`, `ε = 0` and `A = B` a bound of `|F|`, the
bound of the mean of `F ^ 2` is `B ^ 2`. The factor `(2 L)!` comes from `Y ^ (2 L) ≤ (2 L)! e^Y`
and is not `1`: at `L = 2` with `Y = 4` on the whole space, `Y ^ 4 = 256` and `e^Y < 55`. The
separation `4 R + 3` is the hypothesis of the bound of the library; at coinciding sites the
pair is a variance and the bound fails.

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems, retyped): a consequence of its first dynamical conjunct, the bound from above of
the pair of a centred field at two separated sites. It proves no conjunct of the tower
statement.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.ClaySpecLatticeVariance4D (centred)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
  (annulusCondCentred_abs_le_two_mul_supNorm)

namespace Aperanton.PairFromTheAnnulusBound4D

noncomputable section

/-! ## Section 1. The second moment of a function bounded on an event -/

/-- `y ^ n ≤ n! exp y` for `y ≥ 0`. -/
theorem pow_le_factorial_mul_exp {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    y ^ n ≤ (n.factorial : ℝ) * Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h
  rw [mul_comm]
  exact h

/-- Wilson's weight times the indicator of a measurable event is integrable. -/
theorem integrable_boltzmann_mul_indicator_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {S : Set (Link4D N → G)} (hS : MeasurableSet S) :
    Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * S.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G N) := by
  have h := (integrable_boltzmann_mul G hs β N
    (continuous_const : Continuous fun _ : Link4D N → G ↦ (1 : ℝ))).indicator hS
  refine h.congr (Eventually.of_forall fun U ↦ ?_)
  change S.indicator (fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * 1) U =
    wilsonBoltzmann4D s β U * S.indicator (fun _ ↦ (1 : ℝ)) U
  by_cases hU : U ∈ S
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
  · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]

/-- **THE SECOND MOMENT OF A FUNCTION BOUNDED ON AN EVENT.** For a continuous `F`, a measurable
event `E` and a function `Y` that is not negative on `E`: if `|F| ≤ A Y ^ L` on `E`, the mean
of `exp Y` on `E` under Wilson's weight is at most `Mg`, the weight of the complement of `E`
is at most `ε`, and `|F| ≤ B` everywhere, then the mean of `F ^ 2` is at most
`A ^ 2 (2 L)! Mg + B ^ 2 ε`. -/
theorem ymExpect4D_sq_le_of_bound_on_event
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E) {Y : (Link4D N → G) → ℝ}
    (hY : ∀ U ∈ E, 0 ≤ Y U) {A B Mg ε : ℝ} {L : ℕ}
    (hbound : ∀ U ∈ E, |F U| ≤ A * Y U ^ L)
    (hint : Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * E.indicator (fun W ↦ Real.exp (Y W)) U) (linkHaar4D G N))
    (hmgf : ymExpect4D G s β N (E.indicator fun W ↦ Real.exp (Y W)) ≤ Mg)
    (htail : ymExpect4D G s β N (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ ε)
    (hsup : ∀ U, |F U| ≤ B) :
    ymExpect4D G s β N (fun U ↦ F U ^ 2) ≤
      A ^ 2 * ((2 * L).factorial : ℝ) * Mg + B ^ 2 * ε := by
  have hZ := wilsonPartition4D_pos G hs β N
  have hI1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U ^ 2)
      (linkHaar4D G N) := integrable_boltzmann_mul G hs β N (hF.pow 2)
  have hI3 := integrable_boltzmann_mul_indicator_one hs β N hE.compl
  have hpt : ∀ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ^ 2 ≤
      A ^ 2 * ((2 * L).factorial : ℝ) *
          (wilsonBoltzmann4D s β U * E.indicator (fun W ↦ Real.exp (Y W)) U) +
        B ^ 2 * (wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := by
    intro U
    have hwU := (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · have hUc : U ∉ Eᶜ := fun h ↦ h hU
      rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hUc, mul_zero, mul_zero, add_zero]
      have h1 : F U ^ 2 ≤ (A * Y U ^ L) ^ 2 := by
        rw [← sq_abs (F U)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound U hU) 2
      have h2 : (A * Y U ^ L) ^ 2 = A ^ 2 * Y U ^ (2 * L) := by
        rw [mul_pow, ← pow_mul, mul_comm L 2]
      have h3 : Y U ^ (2 * L) ≤ ((2 * L).factorial : ℝ) * Real.exp (Y U) :=
        pow_le_factorial_mul_exp (hY U hU) (2 * L)
      have h4 : F U ^ 2 ≤ A ^ 2 * (((2 * L).factorial : ℝ) * Real.exp (Y U)) := by
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg A))
      have h5 := mul_le_mul_of_nonneg_left h4 hwU
      have e : wilsonBoltzmann4D s β U *
            (A ^ 2 * (((2 * L).factorial : ℝ) * Real.exp (Y U))) =
          A ^ 2 * ((2 * L).factorial : ℝ) * (wilsonBoltzmann4D s β U * Real.exp (Y U)) := by
        ring
      rw [e] at h5
      exact h5
    · have hUc : U ∈ Eᶜ := hU
      rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hUc, mul_zero, mul_zero, zero_add,
        mul_one]
      have h1 : F U ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (F U)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsup U) 2
      have h5 := mul_le_mul_of_nonneg_left h1 hwU
      rw [mul_comm (wilsonBoltzmann4D s β U) (B ^ 2)] at h5
      exact h5
  have hmono := integral_mono hI1
    ((hint.const_mul (A ^ 2 * ((2 * L).factorial : ℝ))).add (hI3.const_mul (B ^ 2))) hpt
  rw [integral_add' (hint.const_mul (A ^ 2 * ((2 * L).factorial : ℝ))) (hI3.const_mul (B ^ 2)),
    integral_const_mul, integral_const_mul] at hmono
  have h6 : 0 ≤ A ^ 2 * ((2 * L).factorial : ℝ) := mul_nonneg (sq_nonneg A) (Nat.cast_nonneg _)
  unfold ymExpect4D at hmgf htail ⊢
  rw [div_le_iff₀ hZ] at hmgf htail ⊢
  refine hmono.trans ((add_le_add (mul_le_mul_of_nonneg_left hmgf h6)
    (mul_le_mul_of_nonneg_left htail (sq_nonneg B))).trans (le_of_eq ?_))
  ring

/-! ## Section 2. The pair of a centred field at two separated sites -/

/-- **THE PAIR OF A CENTRED FIELD FROM THE BOUND OF ITS ANNULUS CONDITIONAL ON AN EVENT.** For a
continuous field that is covariant under the shifts and reads the links within `r_loc ≤ R` of
its site, at two sites whose distance on the torus is at least `4 R + 3`: if the annulus
conditional of the field at the origin at the radius `R` is at most `A Y ^ L` in size on a
measurable event `E` with `Y ≥ 0` on it, the mean of `exp Y` on `E` is at most `Mg`, the
weight of the complement of `E` is at most `ε`, and the annulus conditional is at most `B` in
size everywhere, then the size of the mean of the product of the centred field at the two
sites is at most `A ^ 2 (2 L)! Mg + B ^ 2 ε`. -/
theorem abs_ymExpect4D_centred_pair_le_of_annulus_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {M R r_loc : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin 2 → Site4D (cube4 M))
    (hsep : ∀ i j : Fin 2, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY : ∀ U ∈ E, 0 ≤ Y U) {A B Mg ε : ℝ} {L : ℕ}
    (hbound : ∀ U ∈ E, |annulusCondCentred G s β M R ψ 0 U| ≤ A * Y U ^ L)
    (hint : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator (fun W ↦ Real.exp (Y W)) U)
      (linkHaar4D G (cube4 M)))
    (hmgf : ymExpect4D G s β (cube4 M) (E.indicator fun W ↦ Real.exp (Y W)) ≤ Mg)
    (htail : ymExpect4D G s β (cube4 M) (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ ε)
    (hsup : ∀ U, |annulusCondCentred G s β M R ψ 0 U| ≤ B) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin 2, centred s β (cube4 M) ψ (σ i) U)| ≤
      A ^ 2 * ((2 * L).factorial : ℝ) * Mg + B ^ 2 * ε := by
  have h1 := abs_ymExpect4D_centred_prod_le_annulus_moment G hs β (k := 2) (by norm_num) hR
    hr_le σ hsep ψ hψ_cont hψ_shift hψ_loc
  have h2 := ymExpect4D_sq_le_of_bound_on_event hs β
    (continuous_annulusCondCentred G hs β (R := R) hψ_cont 0) hE hY hbound hint hmgf htail
    hsup
  have e : (fun U : Link4D (cube4 M) → G ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) =
      fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2 := funext fun U ↦ sq_abs _
  rw [e] at h1
  exact h1.trans h2

/-- **THE SAME WITH THE SUP NORM OF THE FIELD.** Under the hypotheses of
`abs_ymExpect4D_centred_pair_le_of_annulus_bound` without the bound `B`: the size of the mean
of the product of the centred field at the two sites is at most
`A ^ 2 (2 L)! Mg + (2 ‖ψ 0‖) ^ 2 ε`, with `‖ψ 0‖` the sup norm of the field at the origin. -/
theorem abs_ymExpect4D_centred_pair_le_of_annulus_bound_supNorm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {M R r_loc : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin 2 → Site4D (cube4 M))
    (hsep : ∀ i j : Fin 2, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY : ∀ U ∈ E, 0 ≤ Y U) {A Mg ε : ℝ} {L : ℕ}
    (hbound : ∀ U ∈ E, |annulusCondCentred G s β M R ψ 0 U| ≤ A * Y U ^ L)
    (hint : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator (fun W ↦ Real.exp (Y W)) U)
      (linkHaar4D G (cube4 M)))
    (hmgf : ymExpect4D G s β (cube4 M) (E.indicator fun W ↦ Real.exp (Y W)) ≤ Mg)
    (htail : ymExpect4D G s β (cube4 M) (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ ε) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin 2, centred s β (cube4 M) ψ (σ i) U)| ≤
      A ^ 2 * ((2 * L).factorial : ℝ) * Mg + (2 * siteZeroSupNorm ψ) ^ 2 * ε :=
  abs_ymExpect4D_centred_pair_le_of_annulus_bound hs β hR hr_le σ hsep ψ hψ_cont hψ_shift
    hψ_loc hE hY hbound hint hmgf htail
    (fun U ↦ annulusCondCentred_abs_le_two_mul_supNorm hs β hR ψ (hψ_cont 0) U)

end

end Aperanton.PairFromTheAnnulusBound4D
