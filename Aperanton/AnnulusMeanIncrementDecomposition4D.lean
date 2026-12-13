/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallIncrementOrthogonality4D

/-!
# The annulus mean as an outer term plus weighted increments, and its exact second moment
  (`Aperanton.AnnulusMeanIncrementDecomposition4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 14
(commit `dd7d39de97`), rows `Z0` to `Z2`. Section 14 also corrects a sentence of section 13 that
no declaration stated.

## What this file proves

- `Z0` (`ymExpect4D_sq_add_orthogonal_sum`): under Wilson's measure, for a continuous `c` and
  continuous `d i` over a finite set, with `E (c * d i) = 0` and `E (d i * d k) = 0` for
  `i ≠ k`, and any real weights `w i`:
  `E (c + ∑ i, w i * d i) ^ 2 = E c ^ 2 + ∑ i, (w i) ^ 2 * E (d i) ^ 2`.
- `Z1` (`annulusCondCentred_eq_outer_add_weighted_increments`): for `1 ≤ R`, every `ψ`, every
  centre and every configuration, `annulusCondCentred R ψ z W` is the outer term
  `ballCondExpect (R + R) (ψ z) W - fieldMean ψ` plus the sum over `i : Fin R` of
  `((i + 1) / R) * (ballCondExpect (R + i) (ψ z) W - ballCondExpect (R + (i + 1)) (ψ z) W)`.
  An identity of finite sums.
- `Z2` (`ymExpect4D_sq_annulusCondCentred`): for `1 ≤ R` and continuous `s` and `ψ z`, the
  second moment of the annulus mean under Wilson's measure is the second moment of the outer
  term plus the sum over `i : Fin R` of `((i + 1) / R) ^ 2` times the second moment of the
  `i`-th increment. At every coupling and every side, with no shift hypothesis.

## What this file does not prove

No bound of the second moment of the outer term `ballCondExpect (R + R) (ψ z) - fieldMean ψ` is
proved here and no bound of the second moment of an increment: `Z2` is an identity and says
nothing of the size of its terms. No exponential moment is proved. `fieldMean` is the mean of
the field at the origin; that it is the mean of `ψ z` at another centre is the shift
hypothesis, which this file neither uses nor proves. `ColdPairSpanningCutSetMGFHyp` and
`CubeChartMGFIdentityHyp` are not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanIncrementDecomposition4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D

noncomputable section

/-! ## Section 1 (`Z0`). The second moment of an orthogonal sum -/

/-- Linearity of the Wilson expectation on two continuous functions. -/
private lemma ymExpect4D_lin2
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H) (a b : ℝ) :
    ymExpect4D G s β N (fun U ↦ a * F U + b * H U) =
      a * ymExpect4D G s β N F + b * ymExpect4D G s β N H := by
  have haF : Continuous (fun U : Link4D N → G ↦ a * F U) := continuous_const.mul hF
  have hbH : Continuous (fun U : Link4D N → G ↦ b * H U) := continuous_const.mul hH
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N haF hbH,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a F,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N b H]

/-- **`Z0` (`ymExpect4D_sq_add_orthogonal_sum`).** The second moment of a continuous function
    plus a weighted sum of continuous functions that are orthogonal to it and to one another. -/
theorem ymExpect4D_sq_add_orthogonal_sum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {ι : Type*} (w : ι → ℝ) (d : ι → (Link4D N → G) → ℝ) (S : Finset ι) :
    (∀ i ∈ S, Continuous (d i)) →
    (∀ i ∈ S, ∀ k ∈ S, i ≠ k → ymExpect4D G s β N (fun U ↦ d i U * d k U) = 0) →
    ∀ c : (Link4D N → G) → ℝ, Continuous c →
      (∀ i ∈ S, ymExpect4D G s β N (fun U ↦ c U * d i U) = 0) →
      ymExpect4D G s β N (fun U ↦ (c U + ∑ i ∈ S, w i * d i U) ^ 2) =
        ymExpect4D G s β N (fun U ↦ c U ^ 2) +
          ∑ i ∈ S, w i ^ 2 * ymExpect4D G s β N (fun U ↦ d i U ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ c _ _
    simp
  | insert a S ha ih =>
    intro hd horth c hc hcd
    have haS : a ∈ insert a S := Finset.mem_insert_self a S
    have hda : Continuous (d a) := hd a haS
    have hdS : ∀ i ∈ S, Continuous (d i) := fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have horthS : ∀ i ∈ S, ∀ k ∈ S, i ≠ k →
        ymExpect4D G s β N (fun U ↦ d i U * d k U) = 0 :=
      fun i hi k hk hik ↦
        horth i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk) hik
    have hc' : Continuous (fun U : Link4D N → G ↦ c U + w a * d a U) :=
      hc.add (continuous_const.mul hda)
    have hc'd : ∀ i ∈ S,
        ymExpect4D G s β N (fun U ↦ (c U + w a * d a U) * d i U) = 0 := by
      intro i hi
      have hne : a ≠ i := fun h ↦ ha (by rw [h]; exact hi)
      have hfun : (fun U : Link4D N → G ↦ (c U + w a * d a U) * d i U) =
          fun U ↦ 1 * (c U * d i U) + w a * (d a U * d i U) := by
        funext U
        ring
      rw [hfun, ymExpect4D_lin2 G hs β N (F := fun U ↦ c U * d i U)
        (H := fun U ↦ d a U * d i U) (hc.mul (hdS i hi)) (hda.mul (hdS i hi)) 1 (w a),
        hcd i (Finset.mem_insert_of_mem hi), horth a haS i (Finset.mem_insert_of_mem hi) hne]
      ring
    have hIH := ih hdS horthS (fun U ↦ c U + w a * d a U) hc' hc'd
    have hfun1 : (fun U : Link4D N → G ↦ (c U + ∑ i ∈ insert a S, w i * d i U) ^ 2) =
        fun U ↦ ((c U + w a * d a U) + ∑ i ∈ S, w i * d i U) ^ 2 := by
      funext U
      rw [Finset.sum_insert ha, add_assoc]
    have hfun2 : (fun U : Link4D N → G ↦ (c U + w a * d a U) ^ 2) =
        fun U ↦ 1 * (1 * c U ^ 2 + w a ^ 2 * d a U ^ 2) + 2 * w a * (c U * d a U) := by
      funext U
      ring
    have hc2 : Continuous (fun U : Link4D N → G ↦ c U ^ 2) := hc.pow 2
    have hd2 : Continuous (fun U : Link4D N → G ↦ d a U ^ 2) := hda.pow 2
    have hsum2 : Continuous (fun U : Link4D N → G ↦ 1 * c U ^ 2 + w a ^ 2 * d a U ^ 2) :=
      (continuous_const.mul hc2).add (continuous_const.mul hd2)
    have hcda : Continuous (fun U : Link4D N → G ↦ c U * d a U) := hc.mul hda
    rw [hfun1, hIH, hfun2,
      ymExpect4D_lin2 G hs β N (F := fun U ↦ 1 * c U ^ 2 + w a ^ 2 * d a U ^ 2)
        (H := fun U ↦ c U * d a U) hsum2 hcda 1 (2 * w a),
      ymExpect4D_lin2 G hs β N (F := fun U ↦ c U ^ 2) (H := fun U ↦ d a U ^ 2) hc2 hd2 1
        (w a ^ 2),
      hcd a haS, Finset.sum_insert ha]
    ring

/-! ## Section 2 (`Z1`). The annulus mean as an outer term plus weighted increments -/

/-- Abel summation for the average of a centred sequence. -/
private lemma avg_centred_eq_outer_add_weighted (a : ℕ → ℝ) (m : ℝ) {R : ℕ} (hR : 1 ≤ R) :
    (1 / (R : ℝ)) * ∑ j : Fin R, (a j.1 - m) =
      (a R - m) +
        ∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) * (a i.1 - a (i.1 + 1)) := by
  have habel : ∀ n : ℕ, ∑ j ∈ Finset.range n, a j =
      (n : ℝ) * a n + ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (a i - a (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have h1 : ∑ j : Fin R, (a j.1 - m) = ∑ j ∈ Finset.range R, a j - (R : ℝ) * m := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ a k - m) R, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) * (a i.1 - a (i.1 + 1)) =
      (1 / (R : ℝ)) * ∑ i ∈ Finset.range R, ((i : ℝ) + 1) * (a i - a (i + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1) / (R : ℝ) * (a k - a (k + 1))) R,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2, habel R]
  field_simp
  ring

/-- **`Z1` (`annulusCondCentred_eq_outer_add_weighted_increments`).** The annulus mean is the
    outer term plus a weighted sum of the increments over the consecutive radii of `[R, 2R]`. -/
theorem annulusCondCentred_eq_outer_add_weighted_increments
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M R ψ z W =
      (ballCondExpect G s β M (R + R) z (ψ z) W - fieldMean s β (cube4 M) ψ) +
        ∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) *
          (ballCondExpect G s β M (R + i) z (ψ z) W -
            ballCondExpect G s β M (R + (i + 1)) z (ψ z) W) := by
  unfold annulusCondCentred
  exact avg_centred_eq_outer_add_weighted
    (fun k ↦ ballCondExpect G s β M (R + k) z (ψ z) W) (fieldMean s β (cube4 M) ψ) hR

/-! ## Section 3 (`Z2`). The exact second moment of the annulus mean -/

/-- **`Z2` (`ymExpect4D_sq_annulusCondCentred`).** Under Wilson's measure the second moment of
    the annulus mean is the second moment of the outer term plus the weighted sum of the second
    moments of the increments. -/
theorem ymExpect4D_sq_annulusCondCentred
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) =
      ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + R) z (ψ z) U -
            fieldMean s β (cube4 M) ψ) ^ 2) +
        ∑ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 *
          ymExpect4D G s β (cube4 M)
            (fun U ↦ (ballCondExpect G s β M (R + i) z (ψ z) U -
              ballCondExpect G s β M (R + (i + 1)) z (ψ z) U) ^ 2) := by
  have hcont : ∀ r : ℕ, Continuous (ballCondExpect G s β M r z (ψ z)) := fun r ↦
    (continuous_ballCondExpect G hs β M r z hψ).2
  have hc : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M (R + R) z (ψ z) U - fieldMean s β (cube4 M) ψ) :=
    (hcont (R + R)).sub continuous_const
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin R)), Continuous
      (fun U : Link4D (cube4 M) → G ↦ ballCondExpect G s β M (R + i) z (ψ z) U -
        ballCondExpect G s β M (R + (i + 1)) z (ψ z) U) := fun i _ ↦
    (hcont (R + i)).sub (hcont (R + (i + 1)))
  have horth : ∀ i ∈ (Finset.univ : Finset (Fin R)), ∀ k ∈ (Finset.univ : Finset (Fin R)),
      i ≠ k → ymExpect4D G s β (cube4 M) (fun U ↦
        (ballCondExpect G s β M (R + i) z (ψ z) U -
          ballCondExpect G s β M (R + (i + 1)) z (ψ z) U) *
        (ballCondExpect G s β M (R + k) z (ψ z) U -
          ballCondExpect G s β M (R + (k + 1)) z (ψ z) U)) = 0 := by
    intro i _ k _ hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · have hval : (i : ℕ) < (k : ℕ) := hlt
      have h := ymExpect4D_increment_orthogonal G hs β (r₁ := R + i) (R₁ := R + (i + 1))
        (r₂ := R + k) (R₂ := R + (k + 1)) (by omega) (by omega) (by omega) z hψ hψ
      have hcomm : (fun U : Link4D (cube4 M) → G ↦
          (ballCondExpect G s β M (R + i) z (ψ z) U -
            ballCondExpect G s β M (R + (i + 1)) z (ψ z) U) *
          (ballCondExpect G s β M (R + k) z (ψ z) U -
            ballCondExpect G s β M (R + (k + 1)) z (ψ z) U)) =
          fun U ↦ (ballCondExpect G s β M (R + k) z (ψ z) U -
              ballCondExpect G s β M (R + (k + 1)) z (ψ z) U) *
            (ballCondExpect G s β M (R + i) z (ψ z) U -
              ballCondExpect G s β M (R + (i + 1)) z (ψ z) U) := by
        funext U
        ring
      rw [hcomm]
      exact h
    · have hval : (k : ℕ) < (i : ℕ) := hgt
      exact ymExpect4D_increment_orthogonal G hs β (r₁ := R + k) (R₁ := R + (k + 1))
        (r₂ := R + i) (R₂ := R + (i + 1)) (by omega) (by omega) (by omega) z hψ hψ
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin R)),
      ymExpect4D G s β (cube4 M) (fun U ↦
        (ballCondExpect G s β M (R + R) z (ψ z) U - fieldMean s β (cube4 M) ψ) *
        (ballCondExpect G s β M (R + i) z (ψ z) U -
          ballCondExpect G s β M (R + (i + 1)) z (ψ z) U)) = 0 := by
    intro i _
    have hi : (i : ℕ) < R := i.isLt
    refine ymExpect4D_mul_increment_eq_zero G hs β (r := R + i) (R := R + (i + 1))
      (by omega) z hψ hc ?_
    intro U₁ U₂ h
    have hR2 : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + R) z e → U₁ e = U₂ e :=
      fun e he ↦ h e fun hin ↦ he (ballLinkPred_mono (by omega) z hin)
    rw [ballCondExpect_congr_exterior G s β z (ψ z) hR2]
  have hfun : (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ z U ^ 2) =
      fun U ↦ ((ballCondExpect G s β M (R + R) z (ψ z) U - fieldMean s β (cube4 M) ψ) +
        ∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) *
          (ballCondExpect G s β M (R + i) z (ψ z) U -
            ballCondExpect G s β M (R + (i + 1)) z (ψ z) U)) ^ 2 := by
    funext U
    rw [annulusCondCentred_eq_outer_add_weighted_increments G s β hR ψ z U]
  rw [hfun]
  exact ymExpect4D_sq_add_orthogonal_sum G hs β (cube4 M)
    (fun i : Fin R ↦ (((i : ℕ) : ℝ) + 1) / (R : ℝ))
    (fun (i : Fin R) (U : Link4D (cube4 M) → G) ↦
      ballCondExpect G s β M (R + i) z (ψ z) U -
        ballCondExpect G s β M (R + (i + 1)) z (ψ z) U)
    Finset.univ hd horth
    (fun U ↦ ballCondExpect G s β M (R + R) z (ψ z) U - fieldMean s β (cube4 M) ψ) hc hcd

end

end Aperanton.AnnulusMeanIncrementDecomposition4D
