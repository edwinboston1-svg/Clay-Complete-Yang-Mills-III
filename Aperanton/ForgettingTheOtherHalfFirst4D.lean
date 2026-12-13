/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D

/-!
# Forgetting the other half first: the slope on the links of one half at a time
(`Aperanton.ForgettingTheOtherHalfFirst4D`, `FOH1` to `FOH5`)

Root 1104 writes the difference of two Gibbs means as one term for each site of a list. A site
the observable does not depend on gives no term if it is forgotten before the others. For the
ladder, the half box's pinned block read on one half does not depend on the links of the other
half; so each of the two forgetting sums of the slope has one term for each link of ONE half,
and its two weights are the marginals, on the links of that half, of the full box's coarsest
weight and of the split weight.

## What it binds

Root 1104's `SiteIndep`, `forgetW`, `forgetObs`, `forgetSum`, `weight_zsite`,
`gibbs_sub_gibbs_eq_forgetSum`, `gibbs_ladder_half_sub_full_eq_forgetSum` and its twin;
`condExp`, `cond_integral`; `splitLinkEquiv`, `halfProj0_update_embed1`,
`halfProj1_update_embed0`; root 1094's `defectSlope_eq_brackets_add_mismatch`.

## What it proves

1. **`FOH1` (`condExp_of_siteIndep`).** The one-site conditional mean, under any weight, of an
   observable that does not depend on the site is the observable.
2. **`FOH2` (`forgetW_append`, `forgetObs_append`, `forgetSum_append`).** Forgetting a list and
   then a second list.
3. **`FOH3` (`forget_of_siteIndep`, `forgetSum_append_of_siteIndep`).** Along a list of sites the
   observable does not depend on: the observable is unchanged and the sum of the steps is `0`.
   So `forgetSum (l₁ ++ l₂) W W' g = forgetSum l₂ (forgetW l₁ W) (forgetW l₁ W') g`.
4. **`FOH4` (`halfLinks0`, `halfLinks1`, the two comparisons of the ladder).** The half box's
   mean of `g₀` minus the full box's mean of `g₀` read on the first half is the forgetting sum
   along the links of the first half, of the two weights with the links of the second half
   forgotten; and the twin.
5. **`FOH5` (`defectSlope_eq_forgetSum_halves_add_mismatch`).** THE SLOPE ON THE LINKS OF ONE
   HALF AT A TIME, AN IDENTITY: the slope on the side `2 ^ (r + 1) L_c` is the forgetting sum
   along the links of the first half (the second half forgotten in both weights) of the pinned
   block read on the first half, plus the same with the halves exchanged, plus the mismatch.

## Its strength

Every statement holds with no hypothesis beyond continuity. Each forgetting sum of `FOH5` has
as many terms as the half base box has links, and compares the marginal of the full box's
coarsest law on one half with the marginal of the split law on that half. The count read from
root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section FOHSites

variable {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`FOH1` (`condExp_of_siteIndep`).** The one-site conditional mean of an observable that
    does not depend on the site is the observable. -/
theorem condExp_of_siteIndep {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) {s : S}
    {f : (S → G) → ℝ} (hf : SiteIndep s f) (ω : S → G) : condExp μ W s f ω = f ω := by
  have : Fintype S := Fintype.ofFinite S
  unfold condExp
  have e : (fun g ↦ cond μ W s ω g * f (Function.update ω s g)) =
      fun g ↦ cond μ W s ω g * f ω := funext fun g ↦ by rw [hf ω g]
  rw [e, integral_mul_const, cond_integral hW s ω, one_mul]

omit [Finite S] [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`FOH2` (`forgetW_append`).** -/
theorem forgetW_append (l₁ l₂ : List S) (W : (S → G) → ℝ) :
    forgetW μ (l₁ ++ l₂) W = forgetW μ l₂ (forgetW μ l₁ W) := by
  induction l₁ generalizing W with
  | nil => rfl
  | cons s l ih => exact ih (zsite μ W s)

omit [Finite S] [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`FOH2` (`forgetObs_append`).** -/
theorem forgetObs_append (l₁ l₂ : List S) (W' g : (S → G) → ℝ) :
    forgetObs μ (l₁ ++ l₂) W' g =
      forgetObs μ l₂ (forgetW μ l₁ W') (forgetObs μ l₁ W' g) := by
  induction l₁ generalizing W' g with
  | nil => rfl
  | cons s l ih => exact ih (zsite μ W' s) (condExp μ W' s g)

end FOHSites

section FOHGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`FOH2` (`forgetSum_append`).** The sum of the steps along two lists. -/
theorem forgetSum_append (l₁ l₂ : List S) (W W' g : (S → G) → ℝ) :
    forgetSum μ (l₁ ++ l₂) W W' g =
      forgetSum μ l₁ W W' g +
        forgetSum μ l₂ (forgetW μ l₁ W) (forgetW μ l₁ W') (forgetObs μ l₁ W' g) := by
  induction l₁ generalizing W W' g with
  | nil =>
    have h0 : forgetSum μ ([] : List S) W W' g = 0 := rfl
    rw [h0, zero_add]
    rfl
  | cons s l ih =>
    have h := ih (zsite μ W s) (zsite μ W' s) (condExp μ W' s g)
    have e1 : forgetSum μ ((s :: l) ++ l₂) W W' g =
        gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) +
          forgetSum μ (l ++ l₂) (zsite μ W s) (zsite μ W' s) (condExp μ W' s g) := rfl
    have e2 : forgetSum μ (s :: l) W W' g =
        gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) +
          forgetSum μ l (zsite μ W s) (zsite μ W' s) (condExp μ W' s g) := rfl
    have e3 : forgetSum μ l₂ (forgetW μ (s :: l) W) (forgetW μ (s :: l) W')
          (forgetObs μ (s :: l) W' g) =
        forgetSum μ l₂ (forgetW μ l (zsite μ W s)) (forgetW μ l (zsite μ W' s))
          (forgetObs μ l (zsite μ W' s) (condExp μ W' s g)) := rfl
    rw [e1, e2, e3, h]
    ring

/-- **`FOH3` (`forget_of_siteIndep`).** Along a list of sites the observable does not depend
    on: the observable is unchanged and the sum of the steps is `0`. -/
theorem forget_of_siteIndep {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') {g : (S → G) → ℝ} {l : List S} (hg : ∀ s ∈ l, SiteIndep s g) :
    forgetObs μ l W' g = g ∧ forgetSum μ l W W' g = 0 := by
  induction l generalizing W W' with
  | nil => exact ⟨rfl, rfl⟩
  | cons s l ih =>
    have hs : SiteIndep s g := hg s (List.mem_cons.mpr (Or.inl rfl))
    have hl : ∀ t ∈ l, SiteIndep t g := fun t ht ↦ hg t (List.mem_cons.mpr (Or.inr ht))
    have e : condExp μ W' s g = g := funext fun ω ↦ condExp_of_siteIndep hW' hs ω
    have e' : condExp μ W s g = g := funext fun ω ↦ condExp_of_siteIndep hW hs ω
    obtain ⟨h1, h2⟩ := ih (weight_zsite (μ := μ) hW s) (weight_zsite (μ := μ) hW' s) hl
    refine ⟨?_, ?_⟩
    · have e3 : forgetObs μ (s :: l) W' g =
          forgetObs μ l (zsite μ W' s) (condExp μ W' s g) := rfl
      rw [e3, e, h1]
    · have e4 : forgetSum μ (s :: l) W W' g =
          gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) +
            forgetSum μ l (zsite μ W s) (zsite μ W' s) (condExp μ W' s g) := rfl
      have e5 : (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) = fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ by rw [congrFun e ω, congrFun e' ω, sub_self]
      rw [e4, e5, gibbs_const_sbr (μ := μ) hW 0, e, h2, add_zero]

/-- **`FOH3` (`forgetSum_append_of_siteIndep`).** Sites the observable does not depend on give
    no term if they are forgotten first. -/
theorem forgetSum_append_of_siteIndep {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {g : (S → G) → ℝ} {l₁ : List S}
    (hg : ∀ s ∈ l₁, SiteIndep s g) (l₂ : List S) :
    forgetSum μ (l₁ ++ l₂) W W' g =
      forgetSum μ l₂ (forgetW μ l₁ W) (forgetW μ l₁ W') g := by
  obtain ⟨h1, h2⟩ := forget_of_siteIndep (μ := μ) hW hW' hg
  rw [forgetSum_append, h1, h2, zero_add]

end FOHGeneral

end

end Aperanton.Measure

namespace Aperanton.ForgettingTheOtherHalfFirst4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
open Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D

noncomputable section

/-! ## Section 4 (`FOH4`). The links of the two halves -/

/-- **`FOH4` (`halfLinks0`).** The links of the first half of the full base box, as a list. -/
def halfLinks0 (L_c : ℕ) [NeZero L_c] : List (Link4D (boxFull4D L_c)) :=
  (Finset.univ : Finset (Link4D (boxHalf4D L_c))).toList.map
    (fun e ↦ (embedSite0 L_c e.1, e.2))

/-- **`FOH4` (`halfLinks1`).** The links of the second half, as a list. -/
def halfLinks1 (L_c : ℕ) [NeZero L_c] : List (Link4D (boxFull4D L_c)) :=
  (Finset.univ : Finset (Link4D (boxHalf4D L_c))).toList.map
    (fun e ↦ (embedSite1 L_c e.1, e.2))

theorem mem_halfLinks0 (L_c : ℕ) [NeZero L_c] (e : Link4D (boxHalf4D L_c)) :
    (embedSite0 L_c e.1, e.2) ∈ halfLinks0 L_c :=
  List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩

theorem mem_halfLinks1 (L_c : ℕ) [NeZero L_c] (e : Link4D (boxHalf4D L_c)) :
    (embedSite1 L_c e.1, e.2) ∈ halfLinks1 L_c :=
  List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩

/-- Every link of the full base box is in the second half's list or in the first half's. -/
theorem mem_halfLinks1_append_halfLinks0 (L_c : ℕ) [NeZero L_c]
    (ℓ : Link4D (boxFull4D L_c)) : ℓ ∈ halfLinks1 L_c ++ halfLinks0 L_c := by
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective ℓ
  rcases x with e | e
  · rw [splitLinkEquiv_inl]
    exact List.mem_append.mpr (Or.inr (mem_halfLinks0 L_c e))
  · rw [splitLinkEquiv_inr]
    exact List.mem_append.mpr (Or.inl (mem_halfLinks1 L_c e))

/-- Every link of the full base box is in the first half's list or in the second half's. -/
theorem mem_halfLinks0_append_halfLinks1 (L_c : ℕ) [NeZero L_c]
    (ℓ : Link4D (boxFull4D L_c)) : ℓ ∈ halfLinks0 L_c ++ halfLinks1 L_c := by
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective ℓ
  rcases x with e | e
  · rw [splitLinkEquiv_inl]
    exact List.mem_append.mpr (Or.inl (mem_halfLinks0 L_c e))
  · rw [splitLinkEquiv_inr]
    exact List.mem_append.mpr (Or.inr (mem_halfLinks1 L_c e))

/-- The reading of a half-box observable on the first half does not depend on a link of the
    second half. -/
theorem siteIndep_comp_halfProj0_of_mem_halfLinks1 (G : Type*) [MeasurableSpace G] (L_c : ℕ)
    [NeZero L_c] (g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ) {ℓ : Link4D (boxFull4D L_c)}
    (hℓ : ℓ ∈ halfLinks1 L_c) :
    Aperanton.Measure.SiteIndep ℓ (fun V : Link4D (boxFull4D L_c) → G ↦
      g₀ (halfProj0 G L_c V)) := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hℓ
  intro V g
  change g₀ (halfProj0 G L_c (Function.update V (embedSite1 L_c e.1, e.2) g)) =
    g₀ (halfProj0 G L_c V)
  rw [halfProj0_update_embed1]

/-- The reading on the second half does not depend on a link of the first half. -/
theorem siteIndep_comp_halfProj1_of_mem_halfLinks0 (G : Type*) [MeasurableSpace G] (L_c : ℕ)
    [NeZero L_c] (g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ) {ℓ : Link4D (boxFull4D L_c)}
    (hℓ : ℓ ∈ halfLinks0 L_c) :
    Aperanton.Measure.SiteIndep ℓ (fun V : Link4D (boxFull4D L_c) → G ↦
      g₀ (halfProj1 G L_c V)) := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hℓ
  intro V g
  change g₀ (halfProj1 G L_c (Function.update V (embedSite0 L_c e.1, e.2) g)) =
    g₀ (halfProj1 G L_c V)
  rw [halfProj1_update_embed0]

/-- **`FOH4` (`gibbs_ladder_half_sub_full_eq_forgetSum_halfLinks0`).** The half box's mean of
    `g₀` minus the full box's mean of `g₀` read on the first half IS the forgetting sum along
    the links of the first half, of the full box's coarsest weight and the split weight with
    the links of the second half forgotten. -/
theorem gibbs_ladder_half_sub_full_eq_forgetSum_halfLinks0 (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V)) =
      Aperanton.Measure.forgetSum (probHaar G) (halfLinks0 L_c)
        (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)))
        (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))))
        (fun V ↦ g₀ (halfProj0 G L_c V)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  rw [gibbs_ladder_half_sub_full_eq_forgetSum G hs aSeq β₀ L_c r hg₀
    (l := halfLinks1 L_c ++ halfLinks0 L_c) (mem_halfLinks1_append_halfLinks0 L_c)]
  exact Aperanton.Measure.forgetSum_append_of_siteIndep (μ := probHaar G) hWf hWs
    (fun ℓ hℓ ↦ siteIndep_comp_halfProj0_of_mem_halfLinks1 G L_c g₀ hℓ) (halfLinks0 L_c)

/-- **`FOH4` (`gibbs_ladder_half_sub_full_eq_forgetSum_halfLinks1`).** The twin: read on the
    second half, along the links of the second half, the first half forgotten. -/
theorem gibbs_ladder_half_sub_full_eq_forgetSum_halfLinks1 (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj1 G L_c V)) =
      Aperanton.Measure.forgetSum (probHaar G) (halfLinks1 L_c)
        (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)))
        (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))))
        (fun V ↦ g₀ (halfProj1 G L_c V)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  rw [gibbs_ladder_half_sub_full_eq_forgetSum_snd G hs aSeq β₀ L_c r hg₀
    (l := halfLinks0 L_c ++ halfLinks1 L_c) (mem_halfLinks0_append_halfLinks1 L_c)]
  exact Aperanton.Measure.forgetSum_append_of_siteIndep (μ := probHaar G) hWf hWs
    (fun ℓ hℓ ↦ siteIndep_comp_halfProj1_of_mem_halfLinks0 G L_c g₀ hℓ) (halfLinks1 L_c)

/-! ## Section 5 (`FOH5`). The slope on the links of one half at a time -/

/-- **`FOH5` (`defectSlope_eq_forgetSum_halves_add_mismatch`).** THE SLOPE ON THE LINKS OF ONE
    HALF AT A TIME, AN IDENTITY WITH NO HYPOTHESIS. On the side `2 ^ (r + 1) L_c`: the slope of
    the swap defect is the forgetting sum along the links of the first half, of the full box's
    coarsest weight and the split weight with the links of the second half forgotten, of the
    half box's pinned block of the plaquette sum read on the first half; plus the same with the
    two halves exchanged; plus the mismatch of the pinned blocks under the full box's coarsest
    law. -/
theorem defectSlope_eq_forgetSum_halves_add_mismatch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    defectSlope s β₀ (2 ^ (r + 1) * L_c) =
      Aperanton.Measure.forgetSum (probHaar G) (halfLinks0 L_c)
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)))
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
            (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.forgetSum (probHaar G) (halfLinks1 L_c)
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)))
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
            (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) +
        (Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj0 G L_c V)) +
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj1 G L_c V)) -
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))) := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  rw [defectSlope_eq_brackets_add_mismatch G hs aSeq β₀ L_c r,
    gibbs_ladder_half_sub_full_eq_forgetSum_halfLinks0 G hs aSeq β₀ L_c r hK,
    gibbs_ladder_half_sub_full_eq_forgetSum_halfLinks1 G hs aSeq β₀ L_c r hK]

end

end Aperanton.ForgettingTheOtherHalfFirst4D
