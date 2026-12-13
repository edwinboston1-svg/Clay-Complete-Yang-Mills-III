/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# The nested tower law of Wilson's conditional expectations over two concentric balls
  (`Aperanton.NestedBallConditionalTowerLaw4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 10
(commit `688339b9ad`), rows `W1` to `W5`. They are the first lemmas of the item `E3` ("the tower
from real conditional expectations") of the claim map's second plan of 2026-11-26.

## What this file proves

- `W1` (`ballCondExpect_congr_exterior`): two configurations that agree on every link outside
  the ball have the same conditional expectation over the ball, for every function.
- `W2` (`eq_zero_of_ymExpect4D_sq_eq_zero`): a continuous function whose square has Wilson
  expectation `0` is `0` at every configuration. The Boltzmann weight is positive and the
  product Haar measure charges every open set.
- `W3` (`ballCondExpect_tower`): for `r ≤ R`, one centre and continuous `s` and `Φ`,
  `ballCondExpect R (ballCondExpect r Φ) W = ballCondExpect R Φ W` at EVERY configuration `W`.
  The product measure of the larger ball is not split. The difference of the two sides reads
  the exterior of the larger ball only (`W1`) and is continuous; the single-ball law of the
  library (`ymExpect4D_mul_ballCondExpect_eq`), used at the radius `R` on `ballCondExpect r Φ`,
  at the radius `r` on `Φ` and at the radius `R` on `Φ`, makes the Wilson expectation of its
  square `0`; `W2` ends it.
- `W4` (`ballCondExpect_sub`, `ballCondExpect_increment_condMean_zero`): the conditional
  expectation of a difference of continuous functions is the difference; for `r ≤ R` the
  increment `ballCondExpect r Φ - ballCondExpect R Φ` has conditional expectation `0` over the
  ball of radius `R`, at every configuration.
- `W5` (`ymExpect4D_ballCondExpect_eq`): the conditional expectation has the unconditional mean
  of `Φ`.

## What this file does not prove

No bound of an increment `ballCondExpect r Φ - ballCondExpect R Φ` is proved here: its size is
the content of the moment hypothesis `hmgf`, and this file says nothing of it. The chart
identity `CubeChartMGFIdentityHyp` is not proved for any nonempty set.
`ColdPairSpanningCutSetMGFHyp` is not proved. What this file gives is that the conditional
expectations of Wilson's measure over growing concentric balls form a reverse martingale whose
increments have conditional mean zero, at every configuration and every coupling.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NestedBallConditionalTowerLaw4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D

noncomputable section

/-! ## Section 1 (`W1`). The conditional expectation reads the exterior only -/

/-- A link of the smaller ball is a link of the larger one. -/
theorem ballLinkPred_mono {M r R : ℕ} (hrR : r ≤ R) (z : Site4D (cube4 M))
    {e : Link4D (cube4 M)} (h : ballLinkPred M r z e) : ballLinkPred M R z e := by
  unfold ballLinkPred at h ⊢
  exact le_trans h hrR

/-- **`W1` (`ballCondExpect_congr_exterior`).** Two configurations that agree on every link
    outside the ball have the same conditional expectation over the ball. -/
theorem ballCondExpect_congr_exterior
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → W₁ e = W₂ e) :
    ballCondExpect G s β M r z Φ W₁ = ballCondExpect G s β M r z Φ W₂ := by
  have hpatch : ∀ u_in : Subtype (ballLinkPred M r z) → G,
      patchBallLinks M r z u_in W₁ = patchBallLinks M r z u_in W₂ := by
    intro u_in
    funext e
    unfold patchBallLinks
    by_cases he : ballLinkPred M r z e
    · simp only [he, ↓reduceDIte]
    · simp only [he, ↓reduceDIte]
      exact hW e he
  unfold ballCondExpect ballCondPartition
  simp_rw [hpatch]

/-! ## Section 2 (`W2`). A continuous function with a null square vanishes everywhere -/

/-- **`W2` (`eq_zero_of_ymExpect4D_sq_eq_zero`).** If the square of a continuous function has
    Wilson expectation `0`, the function is `0` at every configuration. -/
theorem eq_zero_of_ymExpect4D_sq_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {D : (Link4D N → G) → ℝ} (hD : Continuous D)
    (h0 : ymExpect4D G s β N (fun U ↦ D U * D U) = 0) (U : Link4D N → G) : D U = 0 := by
  have hopen : (linkHaar4D G N).IsOpenPosMeasure := by
    unfold linkHaar4D
    infer_instance
  have hwB := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hZ := wilsonPartition4D_pos G hs β N
  have hf_cont : Continuous
      (fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * (D V * D V)) :=
    hwB.mul (hD.mul hD)
  have hf_nn : 0 ≤ fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * (D V * D V) :=
    fun V ↦ mul_nonneg (wilsonBoltzmann4D_pos s β V).le (mul_self_nonneg (D V))
  have hf_int : Integrable
      (fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * (D V * D V)) (linkHaar4D G N) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum : ∫ V, wilsonBoltzmann4D s β V * (D V * D V) ∂(linkHaar4D G N) = 0 := by
    unfold ymExpect4D at h0
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hZ.ne'
  have hae := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hnum
  have hzero := (hf_cont.ae_eq_iff_eq (linkHaar4D G N) continuous_zero).mp hae
  have hU : wilsonBoltzmann4D s β U * (D U * D U) = 0 := congrFun hzero U
  have hpos := wilsonBoltzmann4D_pos s β U
  have hDD : D U * D U = 0 := by
    rcases mul_eq_zero.mp hU with h | h
    · exact absurd h hpos.ne'
    · exact h
  exact mul_self_eq_zero.mp hDD

/-! ## Section 3 (`W3`). The nested tower law -/

/-- The difference of the two sides of the nested tower law. -/
private def towerDefect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (U : Link4D (cube4 M) → G) : ℝ :=
  ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) U -
    ballCondExpect G s β M R z Φ U

/-- **`W3` (`ballCondExpect_tower`).** The nested tower law of Wilson's conditional
    expectations: for `r ≤ R` and one centre, conditioning over the smaller ball and then over
    the larger one is conditioning over the larger one, at every configuration. -/
theorem ballCondExpect_tower
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) W =
      ballCondExpect G s β M R z Φ W := by
  have hΨ : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hA : Continuous (ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ)) :=
    (continuous_ballCondExpect G hs β M R z hΨ).2
  have hB : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hD : Continuous (towerDefect G s β M r R z Φ) :=
    show Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) U -
        ballCondExpect G s β M R z Φ U) from hA.sub hB
  have hD_R : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) →
      towerDefect G s β M r R z Φ U₁ = towerDefect G s β M r R z Φ U₂ := by
    intro U₁ U₂ h
    unfold towerDefect
    rw [ballCondExpect_congr_exterior G s β z (ballCondExpect G s β M r z Φ) h,
      ballCondExpect_congr_exterior G s β z Φ h]
  have hD_r : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) →
      towerDefect G s β M r R z Φ U₁ = towerDefect G s β M r R z Φ U₂ := by
    intro U₁ U₂ h
    exact hD_R U₁ U₂ fun e he ↦ h e fun her ↦ he (ballLinkPred_mono hrR z her)
  have h1 := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R) z hD hΨ hD_R
  have h2 := ymExpect4D_mul_ballCondExpect_eq G hs β (r := r) z hD hΦ hD_r
  have h3 := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R) z hD hΦ hD_R
  have hsq : ymExpect4D G s β (cube4 M)
      (fun U ↦ towerDefect G s β M r R z Φ U * towerDefect G s β M r R z Φ U) = 0 := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        towerDefect G s β M r R z Φ U * towerDefect G s β M r R z Φ U) =
        fun U ↦ towerDefect G s β M r R z Φ U *
            ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) U -
          towerDefect G s β M r R z Φ U * ballCondExpect G s β M R z Φ U := by
      funext U
      unfold towerDefect
      ring
    have hTA : Continuous (fun U : Link4D (cube4 M) → G ↦
        towerDefect G s β M r R z Φ U *
          ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) U) := hD.mul hA
    have hTB : Continuous (fun U : Link4D (cube4 M) → G ↦
        towerDefect G s β M r R z Φ U * ballCondExpect G s β M R z Φ U) := hD.mul hB
    rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) hTA hTB,
      ← h1, ← h3, h2, sub_self]
  have h0 := eq_zero_of_ymExpect4D_sq_eq_zero G hs β (cube4 M) hD hsq W
  unfold towerDefect at h0
  linarith

/-! ## Section 4 (`W4`, `W5`). Linearity on differences, the increments, the mean -/

/-- **`W4`, first part (`ballCondExpect_sub`).** The conditional expectation of a difference of
    continuous functions is the difference of the conditional expectations. -/
theorem ballCondExpect_sub
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ₁ Φ₂ : (Link4D (cube4 M) → G) → ℝ} (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z (fun U ↦ Φ₁ U - Φ₂ U) W =
      ballCondExpect G s β M r z Φ₁ W - ballCondExpect G s β M r z Φ₂ W := by
  have hprob : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar
    infer_instance
  have hpatch : Continuous
      (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M r z e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  have hw : Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) :=
    (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp hpatch
  have hint : ∀ {Φ : (Link4D (cube4 M) → G) → ℝ}, Continuous Φ →
      Integrable (fun u_in : Subtype (ballLinkPred M r z) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          Φ (patchBallLinks M r z u_in W)) (ballLinkHaar G M r z) :=
    fun hΦ ↦ (hw.mul (hΦ.comp hpatch)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold ballCondExpect
  rw [← sub_div]
  congr 1
  rw [← integral_sub (hint h₁) (hint h₂)]
  refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
  change wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
      (Φ₁ (patchBallLinks M r z u_in W) - Φ₂ (patchBallLinks M r z u_in W)) =
    wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) * Φ₁ (patchBallLinks M r z u_in W) -
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) * Φ₂ (patchBallLinks M r z u_in W)
  ring

/-- **`W4`, second part (`ballCondExpect_increment_condMean_zero`).** For `r ≤ R` the increment
    `ballCondExpect r Φ - ballCondExpect R Φ` has conditional expectation `0` over the ball of
    radius `R`, at every configuration. -/
theorem ballCondExpect_increment_condMean_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M R z
      (fun U ↦ ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) W = 0 := by
  have hΨr : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hΨR : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  rw [ballCondExpect_sub G hs β z hΨr hΨR W, ballCondExpect_tower G hs β hrR z hΦ W,
    ballCondExpect_tower G hs β (le_refl R) z hΦ W, sub_self]

/-- **`W5` (`ymExpect4D_ballCondExpect_eq`).** The conditional expectation over a ball has the
    unconditional mean of `Φ`. -/
theorem ymExpect4D_ballCondExpect_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    ymExpect4D G s β (cube4 M) (ballCondExpect G s β M r z Φ) =
      ymExpect4D G s β (cube4 M) Φ := by
  have h := ymExpect4D_mul_ballCondExpect_eq G hs β (r := r) z
    (G_ext := fun _ ↦ (1 : ℝ)) continuous_const hΦ (fun _ _ _ ↦ rfl)
  simp only [one_mul] at h
  exact h.symm

end

end Aperanton.NestedBallConditionalTowerLaw4D
