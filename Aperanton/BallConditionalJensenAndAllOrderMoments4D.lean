/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

/-!
# A Jensen inequality for Wilson's conditional expectation over a ball, and the moments of the
  annulus mean at every order (`Aperanton.BallConditionalJensenAndAllOrderMoments4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 22
(commit `b4a728a048`), rows `J0` to `J4`.

## What this file proves

- `J0` (`ballCondExpect_affine`, `ballCondExpect_mono`,
  `abs_ballCondExpect_le_ballCondExpect_abs`): for continuous functions the conditional
  expectation over a ball is affine, monotone, and `|ballCondExpect h| ≤ ballCondExpect |h|`,
  at every configuration.
- `J1` (`abs_ballCondExpect_pow_le`): Jensen for the absolute powers: for continuous `f` and
  every `k`, `|ballCondExpect f W| ^ k ≤ ballCondExpect (|f| ^ k) W`.
- `J2` (`ymExpect4D_abs_pow_ballCondExpect_sub_const_le`,
  `ymExpect4D_abs_pow_ballCondExpect_sub_const_anti`): under Wilson's measure, for every `k` and
  every constant `c`, `E |ballCondExpect R Φ - c| ^ k ≤ E |Φ - c| ^ k`, and for `r ≤ R`,
  `E |ballCondExpect R Φ - c| ^ k ≤ E |ballCondExpect r Φ - c| ^ k`.
- `J3` (`ymExpect4D_abs_pow_annulusCondCentred_le`): for `1 ≤ R` and every `k`,
  `E |annulusCondCentred R ψ z| ^ k ≤ E |ballCondExpect R (ψ z) - fieldMean ψ| ^ k`.
- `J4` (`faithful_annulusMoments_of_ballCondExpect_moments`,
  `faithful_hoffB_linear_factorial_of_ballCondExpect_moments`): the hypothesis `hann_uv` of
  `faithful_rescaled_hoffB_linear_factorial_of_simple`, at every order, from the same bounds
  asked of the centred conditional expectation of the cube field over the ball of radius `R`;
  and the conclusion of that theorem from those bounds.

## What this file does not prove

No moment bound of `ballCondExpect R (ψ 0) - fieldMean ψ` is proved: the hypothesis `hκ` of
`J4` is not proved for Wilson's measure at any order, and both statements of `J4` are
conditional on it. At the order two it is the decay of the conditional second moment of
`Aperanton.TwoPointTruncatedBoundByConditionalVariance4D`. `hrot`, `hLat_af` and the four-point
lower bound are not touched. `ColdPairSpanningCutSetMGFHyp` and `CubeChartMGFIdentityHyp` are
not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.BallConditionalJensenAndAllOrderMoments4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

/-! ## Section 0. A tangent line, and two integrability facts -/

/-- The tangent line of `t ↦ t ^ (n + 1)` at `b` lies below it on the nonnegative reals. -/
private lemma pow_succ_tangent_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    b ^ (n + 1) + ((n : ℝ) + 1) * b ^ n * (a - b) ≤ a ^ (n + 1) := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have h0 : (0 : ℝ) ^ n = 0 := zero_pow hn.ne'
      have h1 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
      rw [h0, h1, mul_zero, zero_mul, add_zero]
      exact pow_nonneg ha (n + 1)
  · have hbne : b ≠ 0 := hbpos.ne'
    have hx : -2 ≤ a / b - 1 := by
      have hdiv := div_nonneg ha hbpos.le
      linarith
    have hB := one_add_mul_le_pow hx (n + 1)
    have h1 : (1 : ℝ) + (a / b - 1) = a / b := by ring
    rw [h1, div_pow] at hB
    have hbn : 0 < b ^ (n + 1) := pow_pos hbpos _
    have h2 := mul_le_mul_of_nonneg_right hB hbn.le
    rw [div_mul_cancel₀ _ hbn.ne'] at h2
    have hexp : (1 + ((n + 1 : ℕ) : ℝ) * (a / b - 1)) * b ^ (n + 1) =
        b ^ (n + 1) + ((n : ℝ) + 1) * b ^ n * (a - b) := by
      push_cast
      field_simp
      ring
    rw [hexp] at h2
    exact h2

/-- Patching the links of a ball into a fixed exterior is continuous in the ball's links. -/
private lemma continuous_patchBall (G : Type*) [TopologicalSpace G] {M : ℕ} (r : ℕ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- The Boltzmann weight of the patched configuration is integrable over the ball's links. -/
private lemma integrable_ballWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Integrable (fun u_in : Subtype (ballLinkPred M r z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) (ballLinkHaar G M r z) := by
  have hprob : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar
    infer_instance
  have hw : Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) :=
    (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp (continuous_patchBall G r z W)
  exact hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Boltzmann weight times a continuous function is integrable over the ball's links. -/
private lemma integrable_ballWeight_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Integrable (fun u_in : Subtype (ballLinkPred M r z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        Φ (patchBallLinks M r z u_in W)) (ballLinkHaar G M r z) := by
  have hprob : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar
    infer_instance
  have hpatch := continuous_patchBall G r z W
  have hw : Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) :=
    (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp hpatch
  exact (hw.mul (hΦ.comp hpatch)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ## Section 1 (`J0`). The conditional expectation is affine and monotone -/

/-- **`J0`, first part (`ballCondExpect_affine`).** The conditional expectation over a ball of
    `A + B * h`, for continuous `h`, is `A + B *` the conditional expectation of `h`. -/
theorem ballCondExpect_affine
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {h : (Link4D (cube4 M) → G) → ℝ} (hh : Continuous h) (A B : ℝ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z (fun U ↦ A + B * h U) W =
      A + B * ballCondExpect G s β M r z h W := by
  have hZ := ballCondPartition_pos G hs β M r z W
  have hint_w := integrable_ballWeight G hs β r z W
  have hint_h := integrable_ballWeight_mul G hs β r z W hh
  have key : (∫ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          (A + B * h (patchBallLinks M r z u_in W)) ∂(ballLinkHaar G M r z)) =
      A * ballCondPartition G s β M r z W +
        B * ∫ u_in : Subtype (ballLinkPred M r z) → G,
          wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
            h (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z) := by
    have e1 := integral_add (hint_w.const_mul A) (hint_h.const_mul B)
    rw [integral_const_mul, integral_const_mul] at e1
    have e0 : (∫ u_in : Subtype (ballLinkPred M r z) → G,
          wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
            (A + B * h (patchBallLinks M r z u_in W)) ∂(ballLinkHaar G M r z)) =
        ∫ u_in : Subtype (ballLinkPred M r z) → G,
          (A * wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) +
            B * (wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
              h (patchBallLinks M r z u_in W))) ∂(ballLinkHaar G M r z) := by
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      change wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          (A + B * h (patchBallLinks M r z u_in W)) =
        A * wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) +
          B * (wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
            h (patchBallLinks M r z u_in W))
      ring
    exact e0.trans e1
  have hdef : ballCondExpect G s β M r z (fun U ↦ A + B * h U) W =
      (∫ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          (A + B * h (patchBallLinks M r z u_in W)) ∂(ballLinkHaar G M r z)) /
        ballCondPartition G s β M r z W := rfl
  have hdef2 : ballCondExpect G s β M r z h W =
      (∫ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          h (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z)) /
        ballCondPartition G s β M r z W := rfl
  rw [hdef, hdef2, key, add_div, mul_div_assoc, mul_div_assoc, div_self hZ.ne', mul_one]

/-- **`J0`, second part (`ballCondExpect_mono`).** A pointwise inequality between continuous
    functions passes to their conditional expectations over a ball. -/
theorem ballCondExpect_mono
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {h₁ h₂ : (Link4D (cube4 M) → G) → ℝ} (hc₁ : Continuous h₁) (hc₂ : Continuous h₂)
    (hle : ∀ U, h₁ U ≤ h₂ U) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z h₁ W ≤ ballCondExpect G s β M r z h₂ W := by
  have hZ := ballCondPartition_pos G hs β M r z W
  unfold ballCondExpect
  exact div_le_div_of_nonneg_right
    (integral_mono (integrable_ballWeight_mul G hs β r z W hc₁)
      (integrable_ballWeight_mul G hs β r z W hc₂)
      (fun u_in ↦ mul_le_mul_of_nonneg_left (hle _) (wilsonBoltzmann4D_pos s β _).le)) hZ.le

/-- **`J0`, third part (`abs_ballCondExpect_le_ballCondExpect_abs`).** The absolute value of a
    conditional expectation over a ball is at most the conditional expectation of the absolute
    value. -/
theorem abs_ballCondExpect_le_ballCondExpect_abs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {h : (Link4D (cube4 M) → G) → ℝ} (hh : Continuous h) (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M r z h W| ≤ ballCondExpect G s β M r z (fun U ↦ |h U|) W := by
  have habs : Continuous (fun U : Link4D (cube4 M) → G ↦ |h U|) := hh.abs
  have hneg : Continuous (fun U : Link4D (cube4 M) → G ↦ 0 + (-1) * |h U|) :=
    continuous_const.add (continuous_const.mul habs)
  have hup := ballCondExpect_mono G hs β (r := r) z hh habs (fun U ↦ le_abs_self (h U)) W
  have hlo := ballCondExpect_mono G hs β (r := r) z hneg hh
    (fun U ↦ by
      have hna := neg_abs_le (h U)
      linarith) W
  rw [ballCondExpect_affine G hs β z habs 0 (-1) W] at hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

/-! ## Section 2 (`J1`). Jensen for the absolute powers -/

/-- **`J1` (`abs_ballCondExpect_pow_le`).** For a continuous function and every `k`, the `k`-th
    power of the absolute value of its conditional expectation over a ball is at most the
    conditional expectation of the `k`-th power of its absolute value. -/
theorem abs_ballCondExpect_pow_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {f : (Link4D (cube4 M) → G) → ℝ} (hf : Continuous f) (k : ℕ)
    (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M r z f W| ^ k ≤
      ballCondExpect G s β M r z (fun U ↦ |f U| ^ k) W := by
  have habs : Continuous (fun U : Link4D (cube4 M) → G ↦ |f U|) := hf.abs
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hfun : (fun U : Link4D (cube4 M) → G ↦ |f U| ^ 0) = fun U ↦ 1 + 0 * f U := by
      funext U
      simp
    rw [hfun, ballCondExpect_affine G hs β z hf 1 0 W]
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ballCondExpect G s β M r z (fun U ↦ |f U|) W := ⟨_, rfl⟩
    have hab : |ballCondExpect G s β M r z f W| ≤ b := by
      rw [hb]
      exact abs_ballCondExpect_le_ballCondExpect_abs G hs β z hf W
    have hb0 : 0 ≤ b := (abs_nonneg _).trans hab
    have hlin : Continuous (fun U : Link4D (cube4 M) → G ↦
        (b ^ (n + 1) - ((n : ℝ) + 1) * b ^ n * b) + (((n : ℝ) + 1) * b ^ n) * |f U|) :=
      continuous_const.add (continuous_const.mul habs)
    have hpow : Continuous (fun U : Link4D (cube4 M) → G ↦ |f U| ^ (n + 1)) :=
      habs.pow (n + 1)
    have hpt : ∀ U : Link4D (cube4 M) → G,
        (b ^ (n + 1) - ((n : ℝ) + 1) * b ^ n * b) + (((n : ℝ) + 1) * b ^ n) * |f U| ≤
          |f U| ^ (n + 1) := by
      intro U
      have ht := pow_succ_tangent_le (abs_nonneg (f U)) hb0 n
      have he : (b ^ (n + 1) - ((n : ℝ) + 1) * b ^ n * b) + (((n : ℝ) + 1) * b ^ n) * |f U| =
          b ^ (n + 1) + ((n : ℝ) + 1) * b ^ n * (|f U| - b) := by ring
      rw [he]
      exact ht
    have hm := ballCondExpect_mono G hs β (r := r) z hlin hpow hpt W
    rw [ballCondExpect_affine G hs β z habs (b ^ (n + 1) - ((n : ℝ) + 1) * b ^ n * b)
      (((n : ℝ) + 1) * b ^ n) W, ← hb] at hm
    have hbb : (b ^ (n + 1) - ((n : ℝ) + 1) * b ^ n * b) + (((n : ℝ) + 1) * b ^ n) * b =
        b ^ (n + 1) := by ring
    rw [hbb] at hm
    exact (pow_le_pow_left₀ (abs_nonneg _) hab (n + 1)).trans hm

/-! ## Section 3 (`J2`). The absolute moments do not increase under conditioning -/

/-- **`J2`, first part (`ymExpect4D_abs_pow_ballCondExpect_sub_const_le`).** Under Wilson's
    measure, conditioning over a ball does not raise the `k`-th absolute moment about a
    constant. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_const_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) (k : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M R z Φ U - c| ^ k) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ |Φ U - c| ^ k) := by
  have hsub : Continuous (fun U : Link4D (cube4 M) → G ↦ Φ U - c) := hΦ.sub continuous_const
  have hpow : Continuous (fun U : Link4D (cube4 M) → G ↦ |Φ U - c| ^ k) := hsub.abs.pow k
  have hκ : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hκc : Continuous (fun U : Link4D (cube4 M) → G ↦ ballCondExpect G s β M R z Φ U - c) :=
    hκ.sub continuous_const
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      |ballCondExpect G s β M R z Φ U - c| ^ k) := hκc.abs.pow k
  have hRc : Continuous (ballCondExpect G s β M R z (fun U ↦ |Φ U - c| ^ k)) :=
    (continuous_ballCondExpect G hs β M R z hpow).2
  have hval : ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M R z (fun U ↦ Φ U - c) W =
        ballCondExpect G s β M R z Φ W - c := by
    intro W
    have hfun : (fun U : Link4D (cube4 M) → G ↦ Φ U - c) = fun U ↦ -c + 1 * Φ U := by
      funext U
      ring
    rw [hfun, ballCondExpect_affine G hs β z hΦ (-c) 1 W]
    ring
  have hpt : ∀ W : Link4D (cube4 M) → G,
      |ballCondExpect G s β M R z Φ W - c| ^ k ≤
        ballCondExpect G s β M R z (fun U ↦ |Φ U - c| ^ k) W := by
    intro W
    have hJ := abs_ballCondExpect_pow_le G hs β (r := R) z hsub k W
    rw [hval W] at hJ
    exact hJ
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hRc hpt
  rw [ymExpect4D_ballCondExpect_eq G hs β z hpow] at hmono
  exact hmono

/-- **`J2`, second part (`ymExpect4D_abs_pow_ballCondExpect_sub_const_anti`).** Under Wilson's
    measure the `k`-th absolute moment, about a constant, of the conditional expectation over a
    ball does not increase with the radius. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_const_anti
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    (k : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M R z Φ U - c| ^ k) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M r z Φ U - c| ^ k) := by
  have hκr : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hle := ymExpect4D_abs_pow_ballCondExpect_sub_const_le G hs β (R := R) z hκr c k
  have hfun : (fun U : Link4D (cube4 M) → G ↦
      |ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) U - c| ^ k) =
      fun U ↦ |ballCondExpect G s β M R z Φ U - c| ^ k := by
    funext U
    rw [ballCondExpect_tower G hs β hrR z hΦ U]
  rw [hfun] at hle
  exact hle

/-! ## Section 4 (`J3`). The annulus mean -/

/-- **`J3` (`ymExpect4D_abs_pow_annulusCondCentred_le`).** Under Wilson's measure, at every
    order `k`, the `k`-th absolute moment of the annulus mean is at most the `k`-th absolute
    moment of the centred conditional expectation over the inner ball. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) (k : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |annulusCondCentred G s β M R ψ z U| ^ k) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ^ k) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hw0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hsum1 : ∑ _j : Fin R, 1 / (R : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hRne
  have hd : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ) := fun j ↦
    (continuous_ballCondExpect G hs β M (R + j.1) z hψ).2.sub continuous_const
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ z U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hd j)
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      |annulusCondCentred G s β M R ψ z U| ^ k) := hX.abs.pow k
  have hterm : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      1 / (R : ℝ) * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ| ^ k) := fun j ↦
    continuous_const.mul ((hd j).abs.pow k)
  have hS : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ j : Fin R, 1 / (R : ℝ) * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ| ^ k) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  have hpt : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R ψ z U| ^ k ≤
        ∑ j : Fin R, 1 / (R : ℝ) * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ| ^ k := by
    intro U
    have habs : |annulusCondCentred G s β M R ψ z U| ≤
        ∑ j : Fin R, 1 / (R : ℝ) * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ| := by
      unfold annulusCondCentred
      rw [abs_mul, abs_of_nonneg hw0, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw0
    have hmean := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
      (fun _ : Fin R ↦ 1 / (R : ℝ))
      (fun j : Fin R ↦ |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)
      (fun _ _ ↦ hw0) hsum1 (fun _ _ ↦ abs_nonneg _) k
    exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans hmean
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hS hpt
  have hsum := Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
    (fun (j : Fin R) (U : Link4D (cube4 M) → G) ↦
      1 / (R : ℝ) * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ| ^ k)
    (fun j _ ↦ hterm j)
  rw [hsum] at hmono
  have hj : ∀ j : Fin R,
      ymExpect4D G s β (cube4 M) (fun U ↦ 1 / (R : ℝ) *
        |ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ| ^ k) ≤
      1 / (R : ℝ) * ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ^ k) := by
    intro j
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (1 / (R : ℝ))
      (fun U ↦ |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ| ^ k)]
    exact mul_le_mul_of_nonneg_left
      (ymExpect4D_abs_pow_ballCondExpect_sub_const_anti G hs β (r := R) (R := R + j.1)
        (by omega) z hψ (fieldMean s β (cube4 M) ψ) k) hw0
  refine hmono.trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hRne, one_mul]

/-! ## Section 5 (`J4`). The library's hypothesis at every order, and its conclusion -/

/-- **`J4`, first part (`faithful_annulusMoments_of_ballCondExpect_moments`).** For a faithful
    carrier along the two-loop sides and spacings: the hypothesis `hann_uv` of
    `faithful_rescaled_hoffB_linear_factorial_of_simple`, at every order, from the same bounds
    asked of the centred conditional expectation of the cube field over the ball of radius
    `R`. -/
theorem faithful_annulusMoments_of_ballCondExpect_moments
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hκ : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (plaqCubeCellField F.wilsonPlaq)| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  intro k hk
  obtain ⟨C_span, hC⟩ := hκ k hk
  refine ⟨C_span, ?_⟩
  filter_upwards [hC] with m hm R hR1 hRa
  exact (ymExpect4D_abs_pow_annulusCondCentred_le G hs (β_lat m) hR1
    (ψ := plaqCubeCellField F.wilsonPlaq) 0 (continuous_plaqCubeCellField hs 0) k).trans
    (hm R hR1 hRa)

/-- **`J4`, second part (`faithful_hoffB_linear_factorial_of_ballCondExpect_moments`).** The
    conclusion of `faithful_rescaled_hoffB_linear_factorial_of_simple`, at every order `k` and
    every `δ`, from the moment bounds of the centred conditional expectation of the cube field
    over the ball of radius `R`. -/
theorem faithful_hoffB_linear_factorial_of_ballCondExpect_moments
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hκ : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (plaqCubeCellField F.wilsonPlaq)| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hC_ann huv_pos huv_le1 hK_top β_lat
    (faithful_annulusMoments_of_ballCondExpect_moments F K β_lat hκ)

end

end Aperanton.BallConditionalJensenAndAllOrderMoments4D
