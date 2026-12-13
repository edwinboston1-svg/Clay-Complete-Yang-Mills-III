/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D
import Aperanton.DobrushinMeasure

/-!
# The mixed second difference of the ladder's coarsest weight and Dobrushin's interdependence
(`Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D`, `IMD1` to `IMD6`)

The route to statement S2 of the operator's plan of 2026-12-10 (Stage 1, its second bridge):
root 1039's identities of one block step over Wilson's weight are lifted to the coarsest
weight of the ladder at every depth, and welded to Dobrushin's interdependence over a
probability measure (`Aperanton.Measure.Interdep`, the hypothesis of the comparison theorem and
of the covariance bounds on file).

## What it binds

`Aperanton.Measure.Weight`, `Measure.cond`, `Measure.zsite`, `Measure.tv`, `Measure.Interdep`
and `Measure.tv_le_of_pointwise`; the block kernel `stapledBlockKer`, the ratio `linkKerRatio`
of root 1039, the one-step weight `stepStapledWeight`, the iterated weight `iterStapledWeight`
and the coarsest weight of the ladder `iterStapledBoltzmann4D`.

## What it proves

1. **`IMD1` (`cond_le_mul_cond_of_mixedRatio`, `interdep_of_mixedRatio`,
   `interdep_of_mixedRatio_add`).** For any weight on a finite product over a probability space:
   FROM `W(ω[s↦g][t↦h]) W(ω) ≤ ρ W(ω[s↦g]) W(ω[t↦h])` at every base `ω` and every pair of
   values, the one-site conditional at `s` moves by at most the factor `ρ` under a change of the
   site `t`, and `Interdep μ W (1 - 1/ρ)`. The bound is asked on ONE side: the lower side at a
   base is the upper side at another base. With `ρ = 1 + c`: `Interdep μ W c`.
2. **`IMD2` (`stepFibreMean`, `stepStapledWeight_update`, `stepStapledWeight_update_update`,
   `stepStapledWeight_mixed_identity`).** One block step over ANY continuous positive fine
   weight `ω`: a change of one coarse link multiplies the coarse weight by the fibre mean of
   the kernel ratio `r`, a change of two distinct links by the fibre mean of `r r'`, and
   `W₁₂ W (m₁ m₂) = W₁ W₂ m₁₂` (root 1039's identity of the mixed second difference, with no
   logarithm).
3. **`IMD3` (`stepStapledWeight_mixedRatio_of_fibreMean_le`,
   `interdep_stepStapledWeight_of_fibreMean_le`).** FROM `E_V[r r'] ≤ ρ E_V[r] E_V[r']` at
   every coarse field and every pair of values: `Interdep (probHaar G) (the coarse weight)
   (1 - 1/ρ)`.
4. **`IMD4` (`linkKerRatio_ge`, `stepFibreMean_ge_of_ge`,
   `interdep_stepStapledWeight_of_fibreCov_le`).** For `|s| ≤ b`: the kernel ratio is at least
   `exp (-(2 |a| b))`; FROM the fibre covariance `E_V[r r'] - E_V[r] E_V[r'] ≤ ε ℓ ℓ'`:
   `Interdep (probHaar G) (the coarse weight) (exp (4 |a| b) ε)`.
5. **`IMD5` (`iterUpperWeight`, `ladderUpperWeight`, `iterStapledWeight_succ_eq_stepStapledWeight`,
   `iterStapledBoltzmann4D_succ_eq_stepStapledWeight`).** THE BOTTOM RUNG PEELED: the coarsest
   weight of the ladder of depth `r + 1` IS one block step of the sharpness `aSeq 0` over the
   weight of the rungs above it, a continuous positive function of the field of the level 1.
6. **`IMD6` (`interdep_iterStapledBoltzmann4D_of_fibreMean_le`,
   `interdep_iterStapledBoltzmann4D_of_fibreCov_le`).** Items 3 and 4 for the coarsest weight
   of the ladder at every depth: its interdependence matrix is at most `exp (4 |aSeq 0| b)`
   times the covariance, under the law of the level 1 given the coarsest field, of the two
   kernel ratios of the bottom rung.

## Its strength

Items 1, 2, 5 take no hypothesis beyond continuity and positivity. Items 3, 4, 6 hold
`Interdep` FROM a bound of the fibre covariance of the kernel ratios, the statement the second
route to S2 asks beside the stiffness; no decay of that covariance is proved here.

## The domain of the theorems

Item 1: every finite index set, every probability space, every weight in the sense of
`Measure.Weight`. Items 2 to 6: every compact second countable Hausdorff group, every
continuous plaquette function, every pair of boxes with nonzero sides, every sharpness, every
continuous positive fine weight, every depth of the ladder and every bare coupling.

## The control

The interdependence claimed with `1 - ρ` in the place of `1 - 1/ρ` (false: the constant weight
obeys the hypothesis with `ρ = 2` and its total variation `0` is not at most `-1`), rejected at
the claim.
-/

set_option autoImplicit false

namespace Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D

noncomputable section

/-! ## Section 1 (`IMD1`). From the mixed ratio of a weight to Dobrushin's interdependence -/

/-- **`IMD1` (`one_sub_one_div_one_add_le`).** `1 - 1/(1 + x) ≤ x` for `0 ≤ x`. -/
theorem one_sub_one_div_one_add_le (x : ℝ) (hx : 0 ≤ x) : 1 - 1 / (1 + x) ≤ x := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : 1 - x ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ h1]
    nlinarith [sq_nonneg x]
  linarith

/-- **`IMD1` (`weight_of_continuous_pos`).** A continuous positive function on a finite product
    of a compact second countable space is a weight. -/
theorem weight_of_continuous_pos {S : Type*} [Finite S] {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Nonempty G] {W : (S → G) → ℝ} (hWc : Continuous W) (hpos : ∀ ω, 0 < W ω) :
    ∃ m M : ℝ, Aperanton.Measure.Weight W m M := by
  obtain ⟨ω₁, -, hmin⟩ := (isCompact_univ : IsCompact (Set.univ : Set (S → G))).exists_isMinOn
    Set.univ_nonempty hWc.continuousOn
  obtain ⟨ω₂, -, hmax⟩ := (isCompact_univ : IsCompact (Set.univ : Set (S → G))).exists_isMaxOn
    Set.univ_nonempty hWc.continuousOn
  exact ⟨W ω₁, W ω₂, hWc.measurable, hpos ω₁,
    fun ω ↦ isMinOn_iff.mp hmin ω (Set.mem_univ ω),
    fun ω ↦ isMaxOn_iff.mp hmax ω (Set.mem_univ ω)⟩

section General

variable {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]

/-- **`IMD1` (`cond_le_mul_cond_of_mixedRatio`).** THE ONE-SITE CONDITIONAL UNDER A CHANGE OF
    ANOTHER SITE. FROM `W(ω[s↦g][t↦h]) W(ω) ≤ ρ W(ω[s↦g]) W(ω[t↦h])` at every base `ω` and
    every pair of values: the conditional density at `s` is at most `ρ` times the conditional
    density at `s` after a change of the site `t`. -/
theorem cond_le_mul_cond_of_mixedRatio {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W m M) {s t : S} (hst : s ≠ t) {ρ : ℝ}
    (hmix : ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω s g) t h) * W ω ≤
        ρ * (W (Function.update ω s g) * W (Function.update ω t h)))
    (ω : S → G) (h g : G) :
    Aperanton.Measure.cond μ W s ω g ≤
      ρ * Aperanton.Measure.cond μ W s (Function.update ω t h) g := by
  have : Fintype S := Fintype.ofFinite S
  have hZ : 0 < Aperanton.Measure.zsite μ W s ω := Aperanton.Measure.zsite_pos hW s ω
  have hZ' : 0 < Aperanton.Measure.zsite μ W s (Function.update ω t h) :=
    Aperanton.Measure.zsite_pos hW s _
  have hint : W (Function.update ω s g) *
        Aperanton.Measure.zsite μ W s (Function.update ω t h) ≤
      ρ * (W (Function.update (Function.update ω t h) s g) *
        Aperanton.Measure.zsite μ W s ω) := by
    have hL : W (Function.update ω s g) *
          Aperanton.Measure.zsite μ W s (Function.update ω t h) =
        ∫ g', W (Function.update ω s g) *
          W (Function.update (Function.update ω t h) s g') ∂μ := by
      unfold Aperanton.Measure.zsite
      rw [integral_const_mul]
    have hR : ρ * (W (Function.update (Function.update ω t h) s g) *
          Aperanton.Measure.zsite μ W s ω) =
        ∫ g', ρ * (W (Function.update (Function.update ω t h) s g) *
          W (Function.update ω s g')) ∂μ := by
      unfold Aperanton.Measure.zsite
      rw [integral_const_mul, integral_const_mul]
    rw [hL, hR]
    refine integral_mono ((Aperanton.Measure.integrable_W_update hW s _).const_mul _)
      (((Aperanton.Measure.integrable_W_update hW s ω).const_mul _).const_mul _) fun g' ↦ ?_
    dsimp only
    have hb := hmix (Function.update ω s g) g' h
    rw [Function.update_idem, Function.update_comm hst g' h ω,
      Function.update_comm hst g h ω] at hb
    calc W (Function.update ω s g) * W (Function.update (Function.update ω t h) s g')
        = W (Function.update (Function.update ω t h) s g') * W (Function.update ω s g) :=
          mul_comm _ _
      _ ≤ ρ * (W (Function.update ω s g') *
            W (Function.update (Function.update ω t h) s g)) := hb
      _ = ρ * (W (Function.update (Function.update ω t h) s g) *
            W (Function.update ω s g')) := by ring
  unfold Aperanton.Measure.cond
  rw [div_le_iff₀ hZ]
  have h2 : W (Function.update ω s g) ≤
      ρ * (W (Function.update (Function.update ω t h) s g) *
        Aperanton.Measure.zsite μ W s ω) /
        Aperanton.Measure.zsite μ W s (Function.update ω t h) := by
    rw [le_div_iff₀ hZ']
    exact hint
  refine h2.trans (le_of_eq ?_)
  ring

/-- **`IMD1` (`interdep_of_mixedRatio`).** DOBRUSHIN'S INTERDEPENDENCE FROM THE MIXED RATIO OF
    THE WEIGHT: FROM `W(ω[s↦g][t↦h]) W(ω) ≤ ρ s t · W(ω[s↦g]) W(ω[t↦h])` at every base and
    every pair of values, with `1 ≤ ρ s t`: the total variation of the conditional at `s` under
    a change of the site `t` is at most `1 - 1 / ρ s t`. -/
theorem interdep_of_mixedRatio {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W m M) (ρ : S → S → ℝ) (hρ : ∀ s t, 1 ≤ ρ s t)
    (hmix : ∀ s t, s ≠ t → ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω s g) t h) * W ω ≤
        ρ s t * (W (Function.update ω s g) * W (Function.update ω t h))) :
    Aperanton.Measure.Interdep μ W (fun s t ↦ 1 - 1 / ρ s t) := by
  have : Fintype S := Fintype.ofFinite S
  intro s t hst ω h
  exact Aperanton.Measure.tv_le_of_pointwise μ (Aperanton.Measure.cond μ W s ω)
    (Aperanton.Measure.cond μ W s (Function.update ω t h))
    (Aperanton.Measure.cond_nonneg hW s ω) (Aperanton.Measure.cond_integrable hW s ω)
    (Aperanton.Measure.cond_integrable hW s _) (Aperanton.Measure.cond_integral hW s ω)
    (Aperanton.Measure.cond_integral hW s _) (ρ s t) (hρ s t)
    (fun g ↦ cond_le_mul_cond_of_mixedRatio μ hW hst (hmix s t hst) ω h g)

/-- **`IMD1` (`interdep_of_mixedRatio_add`).** The same with `ρ = 1 + c`, `0 ≤ c`: the
    interdependence matrix is at most `c`. -/
theorem interdep_of_mixedRatio_add {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W m M) (c : S → S → ℝ) (hc : ∀ s t, 0 ≤ c s t)
    (hmix : ∀ s t, s ≠ t → ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω s g) t h) * W ω ≤
        (1 + c s t) * (W (Function.update ω s g) * W (Function.update ω t h))) :
    Aperanton.Measure.Interdep μ W c := by
  have hI := interdep_of_mixedRatio μ hW (fun s t ↦ 1 + c s t)
    (fun s t ↦ by linarith [hc s t]) hmix
  intro s t hst ω h
  exact (hI s t hst ω h).trans (one_sub_one_div_one_add_le (c s t) (hc s t))

end General

/-! ## Section 2 (`IMD2`). One block step over any continuous positive fine weight -/

/-- **`IMD2` (`stepFibreMean`).** THE FIBRE MEAN OF ONE BLOCK STEP OVER THE FINE WEIGHT `ω` at
    the coarse field `V`: the mean of `F` under the law of the fine field with the density
    `stapledBlockKer(·, V) ω` against the Haar measure. -/
def stepFibreMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (ω : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) (F : (Link4D Nf → G) → ℝ) : ℝ :=
  (∫ U : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U * F U
      ∂(linkHaar4D G Nf)) /
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V

/-- **`IMD2` (`stepStapledWeight_update`).** A change of one coarse link multiplies the coarse
    weight by the fibre mean of the kernel ratio of that link. -/
theorem stepStapledWeight_update (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω (Function.update V ℓ g) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V *
        stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  unfold stepFibreMean
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne']
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [stapledBlockKer_update G hs a U V ℓ g]
  ring

/-- **`IMD2` (`stepStapledWeight_update_update`).** A change of two distinct coarse links
    multiplies the coarse weight by the fibre mean of the product of the two kernel ratios. -/
theorem stepStapledWeight_update_update (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc} (hne : ℓ' ≠ ℓ) (g h : G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω
        (Function.update (Function.update V ℓ g) ℓ' h) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V *
        stepFibreMean G s a ω V
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  unfold stepFibreMean
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne']
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [stapledBlockKer_update_update G hs a U V hne g h]
  ring

/-- **`IMD2` (`stepStapledWeight_mixed_identity`).** THE MIXED SECOND DIFFERENCE, WITH NO
    LOGARITHM: `W₁₂ W (m₁ m₂) = W₁ W₂ m₁₂`, `m₁`, `m₂`, `m₁₂` the fibre means at `V` of the two
    kernel ratios and of their product. -/
theorem stepStapledWeight_mixed_identity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc} (hne : ℓ' ≠ ℓ) (g h : G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω
          (Function.update (Function.update V ℓ g) ℓ' h) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V *
        (stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U)) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω (Function.update V ℓ g) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω (Function.update V ℓ' h) *
        stepFibreMean G s a ω V
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) := by
  rw [stepStapledWeight_update_update G hs a hω hωpos V hne g h,
    stepStapledWeight_update G hs a hω hωpos V ℓ g,
    stepStapledWeight_update G hs a hω hωpos V ℓ' h]
  ring

/-! ## Section 3 (`IMD3`). The interdependence of the coarse weight from the fibre means -/

/-- **`IMD3` (`stepStapledWeight_mixedRatio_of_fibreMean_le`).** FROM `m₁₂ ≤ ρ m₁ m₂` at the
    coarse field `V`: `W₁₂ W ≤ ρ W₁ W₂`. -/
theorem stepStapledWeight_mixedRatio_of_fibreMean_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc} (hne : ℓ' ≠ ℓ) (g h : G) {ρ : ℝ}
    (hcov : stepFibreMean G s a ω V
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) ≤
        ρ * (stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U))) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω
          (Function.update (Function.update V ℓ g) ℓ' h) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V ≤
      ρ * (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω (Function.update V ℓ g) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω (Function.update V ℓ' h)) := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  have hmul := mul_le_mul_of_nonneg_left hcov (mul_pos hW hW).le
  rw [stepStapledWeight_update_update G hs a hω hωpos V hne g h,
    stepStapledWeight_update G hs a hω hωpos V ℓ g,
    stepStapledWeight_update G hs a hω hωpos V ℓ' h]
  nlinarith [hmul]

/-- **`IMD3` (`interdep_stepStapledWeight_of_fibreMean_le`).** THE INTERDEPENDENCE OF THE COARSE
    WEIGHT OF ONE BLOCK STEP. FROM `E_V[r r'] ≤ ρ ℓ ℓ' · E_V[r] E_V[r']` for the kernel ratios
    of two distinct coarse links, at every coarse field and every pair of values, with
    `1 ≤ ρ ℓ ℓ'`: `Interdep (probHaar G) (the coarse weight) (1 - 1 / ρ)`. -/
theorem interdep_stepStapledWeight_of_fibreMean_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ρ : Link4D Nc → Link4D Nc → ℝ) (hρ : ∀ ℓ ℓ', 1 ≤ ρ ℓ ℓ')
    (hcov : ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
      stepFibreMean G s a ω V
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) ≤
        ρ ℓ ℓ' * (stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U))) :
    Aperanton.Measure.Interdep (probHaar G)
      (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω) (fun ℓ ℓ' ↦ 1 - 1 / ρ ℓ ℓ') := by
  have hWc : Continuous (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω) :=
    continuous_stepStapledWeight G hs a hω
  have hWpos : ∀ V, 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    fun V ↦ stepStapledWeight_pos G hs a hω hωpos V
  obtain ⟨m, M, hWt⟩ := weight_of_continuous_pos hWc hWpos
  exact interdep_of_mixedRatio (probHaar G) hWt ρ hρ fun ℓ ℓ' hne V g h ↦
    stepStapledWeight_mixedRatio_of_fibreMean_le G hs a hω hωpos V hne.symm g h
      (hcov ℓ ℓ' hne V g h)

/-! ## Section 4 (`IMD4`). The same from the fibre covariance of the two kernel ratios -/

/-- **`IMD4` (`linkKerRatio_ge`).** For `|s| ≤ b` the ratio of two values of a link kernel is at
    least `exp (-(2 |a| b))`. -/
theorem linkKerRatio_ge (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ) (ℓ : Link4D Nc) (v g : G)
    (U : Link4D Nf → G) :
    Real.exp (-(2 * (|a| * b))) ≤ linkKerRatio G s a ℓ v g U := by
  have hN : 0 < stapledLinkNorm G s a U ℓ := stapledLinkNorm_pos G hs a U ℓ
  have hg := abs_le.mp (abs_stapledLinkAct_le hb a U ℓ g)
  have hv := abs_le.mp (abs_stapledLinkAct_le hb a U ℓ v)
  unfold linkKerRatio stapledLinkKer
  rw [div_div_div_cancel_right₀ hN.ne', ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith [hg.1, hv.2])

/-- **`IMD4` (`stepFibreMean_ge_of_ge`).** The fibre mean of a continuous function that is at
    least `c` is at least `c`. -/
theorem stepFibreMean_ge_of_ge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) {c : ℝ}
    (hc : ∀ U, c ≤ F U) :
    c ≤ stepFibreMean G s a ω V F := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
    (continuous_stapledBlockKer_left G hs a V).mul hω
  unfold stepFibreMean
  rw [le_div_iff₀ hW]
  unfold stepStapledWeight
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_linkHaar4D G (continuous_const.mul hκ))
    (integrable_continuous_linkHaar4D G (hκ.mul hF)) fun U ↦ ?_
  dsimp only
  have hpos : 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
    (mul_pos (stapledBlockKer_pos G hs a U V) (hωpos U)).le
  nlinarith [mul_le_mul_of_nonneg_left (hc U) hpos]

/-- **`IMD4` (`interdep_stepStapledWeight_of_fibreCov_le`).** THE INTERDEPENDENCE FROM THE FIBRE
    COVARIANCE OF THE KERNEL RATIOS. For `|s| ≤ b`: FROM
    `E_V[r r'] - E_V[r] E_V[r'] ≤ ε ℓ ℓ'` at every coarse field and every pair of values, with
    `0 ≤ ε ℓ ℓ'`: `Interdep (probHaar G) (the coarse weight) (exp (4 |a| b) ε)`. -/
theorem interdep_stepStapledWeight_of_fibreCov_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (a : ℝ) {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ε : Link4D Nc → Link4D Nc → ℝ) (hε : ∀ ℓ ℓ', 0 ≤ ε ℓ ℓ')
    (hcov : ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
      stepFibreMean G s a ω V
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) -
        stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U) ≤ ε ℓ ℓ') :
    Aperanton.Measure.Interdep (probHaar G)
      (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω)
      (fun ℓ ℓ' ↦ Real.exp (4 * (|a| * b)) * ε ℓ ℓ') := by
  have hx : ∀ ℓ ℓ' : Link4D Nc, 0 ≤ Real.exp (4 * (|a| * b)) * ε ℓ ℓ' :=
    fun ℓ ℓ' ↦ mul_nonneg (Real.exp_pos _).le (hε ℓ ℓ')
  have hcov' : ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
      stepFibreMean G s a ω V
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') h U) ≤
        (1 + Real.exp (4 * (|a| * b)) * ε ℓ ℓ') *
          (stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
            stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U)) := by
    intro ℓ ℓ' hne V g h
    have h1 := stepFibreMean_ge_of_ge G hs a hω hωpos V
      (continuous_linkKerRatio G hs a ℓ (V ℓ) g)
      (fun U ↦ linkKerRatio_ge G hs hb a ℓ (V ℓ) g U)
    have h2 := stepFibreMean_ge_of_ge G hs a hω hωpos V
      (continuous_linkKerRatio G hs a ℓ' (V ℓ') h)
      (fun U ↦ linkKerRatio_ge G hs hb a ℓ' (V ℓ') h U)
    have hc := hcov ℓ ℓ' hne V g h
    have he : 0 < Real.exp (-(2 * (|a| * b))) := Real.exp_pos _
    have hprod : Real.exp (-(2 * (|a| * b))) * Real.exp (-(2 * (|a| * b))) ≤
        stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U) :=
      mul_le_mul h1 h2 he.le (he.le.trans h1)
    have hexp : Real.exp (4 * (|a| * b)) *
        (Real.exp (-(2 * (|a| * b))) * Real.exp (-(2 * (|a| * b)))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : 4 * (|a| * b) + (-(2 * (|a| * b)) + -(2 * (|a| * b))) = 0 := by ring
      rw [h0, Real.exp_zero]
    have h1le : 1 ≤ Real.exp (4 * (|a| * b)) *
        (stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          stepFibreMean G s a ω V (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') h U)) := by
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    have hεm := mul_le_mul_of_nonneg_left h1le (hε ℓ ℓ')
    nlinarith [hc, hεm]
  have hI := interdep_stepStapledWeight_of_fibreMean_le G hs a hω hωpos
    (fun ℓ ℓ' ↦ 1 + Real.exp (4 * (|a| * b)) * ε ℓ ℓ')
    (fun ℓ ℓ' ↦ by linarith [hx ℓ ℓ']) hcov'
  intro ℓ ℓ' hne V h'
  exact (hI ℓ ℓ' hne V h').trans (one_sub_one_div_one_add_le _ (hx ℓ ℓ'))

/-! ## Section 5 (`IMD5`). The bottom rung of the ladder peeled -/

/-- **`IMD5` (`iterUpperWeight`).** THE WEIGHT OF THE RUNGS ABOVE THE BOTTOM RUNG: the iterated
    push of a weight of the level `r + 1` down to the level `1`, by the block steps of the
    sharpness `aSeq r`, ..., `aSeq 1`. -/
def iterUpperWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ), ((Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ) →
      ((Link4D (scaleBox4D 1 Nc) → G) → ℝ)
  | 0, W => W
  | r + 1, W =>
    iterUpperWeight G s aSeq Nc r
      (stepStapledWeight G (Nf := scaleBox4D (r + 1 + 1) Nc) (Nc := scaleBox4D (r + 1) Nc)
        s (aSeq (r + 1)) W)

/-- **`IMD5` (`continuous_iterUpperWeight`).** The weight of the upper rungs is continuous. -/
theorem continuous_iterUpperWeight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}, Continuous W →
      Continuous (iterUpperWeight G s aSeq Nc r W)
  | 0, _, hW => hW
  | r + 1, _, hW =>
    continuous_iterUpperWeight G hs aSeq Nc r
      (continuous_stepStapledWeight G hs (aSeq (r + 1)) hW)

/-- **`IMD5` (`iterUpperWeight_pos`).** The weight of the upper rungs is positive. -/
theorem iterUpperWeight_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}, Continuous W →
      (∀ U, 0 < W U) → ∀ U, 0 < iterUpperWeight G s aSeq Nc r W U
  | 0, _, _, hpos, U => hpos U
  | r + 1, _, hW, hpos, U =>
    iterUpperWeight_pos G hs aSeq Nc r
      (continuous_stepStapledWeight G hs (aSeq (r + 1)) hW)
      (fun V ↦ stepStapledWeight_pos G hs (aSeq (r + 1)) hW hpos V) U

/-- **`IMD5` (`iterStapledWeight_succ_eq_stepStapledWeight`).** THE BOTTOM RUNG PEELED: the
    iterated weight of depth `r + 1` is one block step of the sharpness `aSeq 0` over the weight
    of the rungs above it. -/
theorem iterStapledWeight_succ_eq_stepStapledWeight (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) (W : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ),
      iterStapledWeight G s aSeq Nc (r + 1) W =
        stepStapledWeight G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0)
          (iterUpperWeight G s aSeq Nc r W)
  | 0, _ => rfl
  | r + 1, W =>
    iterStapledWeight_succ_eq_stepStapledWeight G s aSeq Nc r
      (stepStapledWeight G (Nf := scaleBox4D (r + 1 + 1) Nc) (Nc := scaleBox4D (r + 1) Nc)
        s (aSeq (r + 1)) W)

/-- **`IMD5` (`ladderUpperWeight`).** The weight of the field of the level `1` of the ladder of
    depth `r + 1` over Wilson's weight at the bare coupling `β₀`. -/
def ladderUpperWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    (Link4D (scaleBox4D 1 Nc) → G) → ℝ :=
  iterUpperWeight G s aSeq Nc r (wilsonBoltzmann4D s β₀)

/-- **`IMD5` (`continuous_ladderUpperWeight`).** -/
theorem continuous_ladderUpperWeight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (ladderUpperWeight G s aSeq β₀ Nc r) :=
  continuous_iterUpperWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)

/-- **`IMD5` (`ladderUpperWeight_pos`).** -/
theorem ladderUpperWeight_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (U : Link4D (scaleBox4D 1 Nc) → G) :
    0 < ladderUpperWeight G s aSeq β₀ Nc r U :=
  iterUpperWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
    (fun U' ↦ wilsonBoltzmann4D_pos s β₀ U') U

/-- **`IMD5` (`iterStapledBoltzmann4D_succ_eq_stepStapledWeight`).** THE COARSEST WEIGHT OF THE
    LADDER of depth `r + 1` is one block step of the sharpness `aSeq 0` over the weight of the
    level `1`. -/
theorem iterStapledBoltzmann4D_succ_eq_stepStapledWeight (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) =
      stepStapledWeight G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0)
        (ladderUpperWeight G s aSeq β₀ Nc r) :=
  iterStapledWeight_succ_eq_stepStapledWeight G s aSeq Nc r (wilsonBoltzmann4D s β₀)

/-! ## Section 6 (`IMD6`). The interdependence of the coarsest weight of the ladder -/

/-- **`IMD6` (`interdep_iterStapledBoltzmann4D_of_fibreMean_le`).** THE COARSEST WEIGHT OF THE
    LADDER AT EVERY DEPTH. FROM `E_V[r r'] ≤ ρ ℓ ℓ' · E_V[r] E_V[r']` under the law of the level
    `1` given the coarsest field `V`, for the kernel ratios of the bottom rung at two distinct
    coarse links: `Interdep (probHaar G) (iterStapledBoltzmann4D … (r + 1)) (1 - 1 / ρ)`. -/
theorem interdep_iterStapledBoltzmann4D_of_fibreMean_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (ρ : Link4D Nc → Link4D Nc → ℝ) (hρ : ∀ ℓ ℓ', 1 ≤ ρ ℓ ℓ')
    (hcov : ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U *
            linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) ≤
        ρ ℓ ℓ' *
          (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
              (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) *
            stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
              (fun U ↦ linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U))) :
    Aperanton.Measure.Interdep (probHaar G) (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1))
      (fun ℓ ℓ' ↦ 1 - 1 / ρ ℓ ℓ') := by
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
  exact interdep_stepStapledWeight_of_fibreMean_le G hs (aSeq 0)
    (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
    (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) ρ hρ hcov

/-- **`IMD6` (`interdep_iterStapledBoltzmann4D_of_fibreCov_le`).** The same from the covariance:
    for `|s| ≤ b`, FROM `E_V[r r'] - E_V[r] E_V[r'] ≤ ε ℓ ℓ'` under the law of the level `1`
    given the coarsest field, with `0 ≤ ε ℓ ℓ'`: the interdependence matrix of the coarsest
    weight of the ladder of depth `r + 1` is at most `exp (4 |aSeq 0| b) ε`. -/
theorem interdep_iterStapledBoltzmann4D_of_fibreCov_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (ε : Link4D Nc → Link4D Nc → ℝ) (hε : ∀ ℓ ℓ', 0 ≤ ε ℓ ℓ')
    (hcov : ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U *
            linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) -
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
            (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) *
          stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
            (fun U ↦ linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) ≤ ε ℓ ℓ') :
    Aperanton.Measure.Interdep (probHaar G) (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1))
      (fun ℓ ℓ' ↦ Real.exp (4 * (|aSeq 0| * b)) * ε ℓ ℓ') := by
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
  exact interdep_stepStapledWeight_of_fibreCov_le G hs hb (aSeq 0)
    (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
    (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) ε hε hcov

end

end Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
