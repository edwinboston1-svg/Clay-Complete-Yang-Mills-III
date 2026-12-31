/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
import Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D

/-!
# The screens of the weight of a step from the screens of its fine weight along a chain of regions

Namespace `Aperanton.ScreensAlongAChainOfRegions4D`.

## What it proves

THE SCREENS OF A LEVEL REPRODUCE THEMSELVES. `Z` is the weight of one stapled block step of a
continuous positive weight `W` of the fine field, `Λ 0 ⊆ Λ 1 ⊆ … ⊆ Λ c` a chain of regions of
coarse blocks, one event in each step. A weight below the top reads links at every distance, so
the mean over the links of one region is a function of all links outside; its dependence is
summed over the shells of the chain. The fine weight changes by at most `M θ^n` under an
exchange across `n` good steps, `θ + q ≤ 2 λ²`, `q` the cost of a step whose event fails; the
weight of the step changes by at most `M λ^c` under an exchange across the chain: one step of
coarse blocks holds twice the fine distance, which gives `λ²` where `λ` is asked, and the
constant `M` returns unchanged. The mixing across one to four steps is the base of the recursion.

1. `chain_relative_oscillation`: for a tower of conditional means whose level `i + 1` maps a
   nonnegative function of the region `i` into an interval `[μ, (1 + D) μ]`, with a dependence on
   the values off the region `l` of at most `μ h_{i,l}`, the mean of the level `c` of a
   nonnegative function of the region `c - n` lies in `[ν, (1 + m n) ν]` for every sequence with
   these bounds at `n ≤ 4` and `D m(n-2) + Σ_{1 ≤ k < n-2} α k m(n-2-k) + 2 α (n-2) ≤ m n` from
   `n = 5` on.
2. `chain_numbers`: with `D ≤ λ²/4`, `α k = 4 M ρ^k`, `ρ ≤ 2 λ²`, the sequence `m n = M λ^n`
   obeys the recursion as soon as `λ ≤ 1/512`, `M ≤ λ/128`.
3. `regionField`, `RegionChain`, with `RegionChain.mono`, `RegionChain.mono_le`,
   `RegionChain.regionField_min`: the field of a region in the tree gauge; a chain of regions
   with a measurable event in each step.
4. `goodCount`, with `measurable_goodCount`, `RegionChain.goodCount_congr`: the number of the
   good steps.
5. `FineScreens`: the screens of a fine weight along the chain.
6. `stapledBlockKer_exchange_of_regions`: the kernel of a block step splits exactly across a
   neighbourhood of a region.
7. `stepSetCondExpectW_le_of_outsides`: the means of a nonnegative function of a region at two
   outsides that agree on a neighbourhood of the region are within the factor `exp ι` when an
   exchange of the two outsides costs the logarithm of the fine weight at most `ι`.
8. `abs_stepSetCondExpectW_regionField_sub_le`: replacing the values off a later region of the
   chain changes the mean of one step by at most `μ · 4 M θ^n`.
9. `stepSetCondExpectW_pow_goodCount_le`: the mean of `θ^n` over the last region is at most
   `(θ + q)^|J|`.
10. `relativeW_of_chain`: THE RELATIVE MIXING ACROSS THE CHAIN, the predicate `RelativeW` of root
    2624 with `δ = M λ^(c - i) / 2` for every function of the region `Λ i`; with statement 5 of
    root 2624 it bounds every covariance across the chain.
11. `abs_log_stepStapledWeight_fourPoint_le_of_chain`: THE SCREENS OF THE WEIGHT OF THE STEP: for a
    change of the coarse links in `Λ 0` and any change of the coarse links off `Λ c`,
    `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ M λ^c`.

## The row in the library

Root 1704 multiplies the relative mixing of concentric annuli at Wilson's weight, whose mean over
a region reads a neighbourhood of the region. Root 2616 has the mixed difference of `log Z` across
one clean annulus at any fine weight, root 2621 the product across several with a factor 8 for
each, root 2624 the predicate `RelativeW` and the covariances it gives, root 2604 the tower of the
means over sets of links at any fine weight and the passage from a two-sided mean to the mixed
difference of `log Z`. Here the fine weight reads every distance, the constant of the chain is
that of the fine weight, and the steps whose event fails are counted, not excluded.

## The constants at the values the hypotheses force

For a level of sharpness `κ` with annuli of a thickness `T ≥ A log κ` (cut into pieces below
`2 A log κ`): `λ = exp (-θ₁ T)` lies between `κ^(-2 θ₁ A)` and `κ^(-θ₁ A)`, `M = κ^(-a)` with
`a > 2 θ₁ A`, so `M ≤ λ/128` for large `κ`; the fine annulus inside a step has the thickness
`2 T - 2 g`, `θ = exp (-θ₁ (2 T - 2 g)) ≤ (3/2) λ²` for `θ₁ g ≤ log (3/2) / 2`, and the cost
`q ≤ λ²/2` of a fine annulus with a rough plaquette; the mixing across `n` steps holds the direct
coupling of the fine weight across them, about `4 M θ^n ≤ 4 M (3/2)^n λ^(2 n)`, against the `M λ^n`
of the base cases, and across one step `D ≤ min (λ²/4, 4 M)`. AGAINST THE QUANTITY THEY STAND
BESIDE: `M λ^c` against `λ^c`.

## The controls

`W = 1`: the logarithm of the fine weight is zero, `M θ^n` may be taken with `M = 0`, and the
statement reads that the mean across the chain is exact when the mean across each step is.
`c = 1`: the statement is the base case of one step. A chain with no good step: every
`goodCount` is zero, the fine screens are not asked, and `q ≥ 1` contradicts `θ + q ≤ 2 λ²`.

## The field it works towards

The member (d) of the class of a level (the screens; the plan page of the wall, section 24.77,
item 4) for every level below the top: a bound of the mixed difference of `log Z` with the decay in
the number of clean annuli and no floor free of the distance. The class of a level carries the
moments and the arrangements of the cube field from the top to the level zero: the hypothesis on
one periodic arrangement of points at each scale for the first statement on the correlators of
root 2718 (`CorrelatorProductBound`) and the first clause of `CoverAnnulusOrdersLayer2AHyp` (root
2371).

## Domain of the theorems

Statements 1, 2: every tower, every sequence of numbers as named. Statements 3 to 11: every compact
second countable Hausdorff group, every doubled lattice, every continuous class function `s`, every
sharpness, every continuous positive fine weight invariant under the gauge changes inside the
blocks.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

namespace Aperanton.ScreensAlongAChainOfRegions4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
  (treeGaugeFixedNonTree treeGaugeFixedNonTree_props)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (NonTreeIn4D NonTreeOut4D patchNonTree fineBlock4D nonTreeInHaar4D)
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
  (stapledLinkKer_congr_pair)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect patchLinks)
open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral stepSetPartition_pos
  stepSetCondExpect_eq_div)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet regOutProj)
open Aperanton.RegionalFourPointInnerSideStep4D (regTreeGaugeIntegral
  stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral continuous_extendTreeOne_field)
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D (integrable_regTreeGauge_of_measurable)
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
  (treeGaugeFixedNonTree_patchLinks_of_notMem patchNonTree_apply_notMem patchNonTree_apply_mem
  extendTreeOne_nonTree extendTreeOne_tree)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div)
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D (ClassCondExpectTower)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_pull_out_off_set stepSetCondExpect_zero_weight_pos
  stepSetCondExpectW_mono stepSetCondExpectW_const stepSetCondExpectW_add
  stepSetCondExpectW_const_mul abs_stepSetCondExpectW_le measurable_stepSetCondExpectW
  stepSetCondExpectW_tower stepSetClassTowerW stapledBlockKer_mul_eq_of_exchange
  abs_log_stepStapledWeight_fourPoint_le)
open Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
  (kerQuot_readsTreeGaugeOn readsTreeGaugeOn_patchLinks_regNonTree)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)

/-! ## Section 1. A mean whose dependence on the outside is summed over the shells -/

/-- The mean of a function bounded by `ψ` in absolute value is bounded by the mean of `ψ`. -/
private lemma abs_E_le_of_abs_le {Ω : Type*} (T : ClassCondExpectTower Ω) (c : ℕ)
    {φ ψ : Ω → ℝ} (hφ : T.Adm φ) (hψ : T.Adm ψ) (hle : ∀ x, |φ x| ≤ ψ x) (x : Ω) :
    |T.E c φ x| ≤ T.E c ψ x := by
  rw [abs_le]
  constructor
  · have h1 := T.E_mono c (T.adm_smul (-1) hψ) hφ
      (fun y ↦ by linarith [(abs_le.mp (hle y)).1]) x
    rw [T.E_smul c (-1) hψ x] at h1
    linarith
  · exact T.E_mono c hφ hψ (fun y ↦ (abs_le.mp (hle y)).2) x

/-- THE OSCILLATION OF THE MEAN OF A SIGNED FUNCTION OF A REGION: if every nonnegative function
    that is read through `L` has a mean within the factor `1 + κ` of a number, then the mean of
    a signed function read through `L` and bounded by `ψ` oscillates by at most `κ` times a
    bound of the mean of `ψ`. -/
private lemma osc_E_le_of_reading {Ω : Type*} (T : ClassCondExpectTower Ω)
    (habs : ∀ {f : Ω → ℝ}, T.Adm f → T.Adm (fun x ↦ |f x|)) (c : ℕ) (L : Ω → Ω)
    {κ w : ℝ} (hκ : 0 ≤ κ)
    (hread : ∀ F : Ω → ℝ, T.Adm F → (∀ z, 0 ≤ F z) → (∀ z, F (L z) = F z) →
      ∃ ν : ℝ, 0 ≤ ν ∧ ∀ z, ν ≤ T.E c F z ∧ T.E c F z ≤ (1 + κ) * ν)
    {φ ψ : Ω → ℝ} (hφ : T.Adm φ) (hψ : T.Adm ψ) (hle : ∀ x, |φ x| ≤ ψ x)
    (hL : ∀ z, φ (L z) = φ z) (hw : ∀ x, T.E c ψ x ≤ w) (x y : Ω) :
    T.E c φ x - T.E c φ y ≤ κ * w := by
  have ha := habs hφ
  have hp : T.Adm (fun z ↦ 1 / 2 * (|φ z| + φ z)) := T.adm_smul (1 / 2) (T.adm_add ha hφ)
  have hn : T.Adm (fun z ↦ 1 / 2 * (|φ z| - φ z)) := T.adm_smul (1 / 2) (T.adm_sub ha hφ)
  obtain ⟨ν₁, _, h₁⟩ := hread (fun z ↦ 1 / 2 * (|φ z| + φ z)) hp
    (fun z ↦ by
      linarith [neg_abs_le (φ z)])
    (fun z ↦ by
      rw [hL z])
  obtain ⟨ν₂, _, h₂⟩ := hread (fun z ↦ 1 / 2 * (|φ z| - φ z)) hn
    (fun z ↦ by
      linarith [le_abs_self (φ z)])
    (fun z ↦ by
      rw [hL z])
  have hfun : φ = fun z ↦ 1 / 2 * (|φ z| + φ z) - 1 / 2 * (|φ z| - φ z) := by
    funext z
    ring
  have hsplit : ∀ z, T.E c φ z = T.E c (fun z ↦ 1 / 2 * (|φ z| + φ z)) z -
      T.E c (fun z ↦ 1 / 2 * (|φ z| - φ z)) z := fun z ↦
    (congrArg (fun F : Ω → ℝ ↦ T.E c F z) hfun).trans (T.E_sub c hp hn z)
  have hsum : T.E c (fun z ↦ 1 / 2 * (|φ z| + φ z)) x +
      T.E c (fun z ↦ 1 / 2 * (|φ z| - φ z)) x ≤ w := by
    rw [← T.E_add c hp hn x]
    refine le_trans (T.E_mono c (T.adm_add hp hn) hψ (fun z ↦ ?_) x) (hw x)
    have e : 1 / 2 * (|φ z| + φ z) + 1 / 2 * (|φ z| - φ z) = |φ z| := by ring
    exact e.le.trans (hle z)
  have e1 := h₁ x
  have e2 := h₁ y
  have e3 := h₂ x
  have e4 := h₂ y
  have h5 : κ * (ν₁ + ν₂) ≤ κ * w :=
    mul_le_mul_of_nonneg_left (by linarith [e1.1, e3.1]) hκ
  have s1 := hsplit x
  have s2 := hsplit y
  linarith [e1.2, e2.1, e3.1, e4.2]

/-- **(1) `chain_relative_oscillation`.** THE RELATIVE OSCILLATION OF A MEAN ALONG A CHAIN OF
    REGIONS WHOSE STEPS READ THE OUTSIDE AT EVERY DISTANCE. `T` is a tower of conditional means,
    `loc l` replaces the values off the region `l`. Suppose
    (one step) the mean of the level `i + 1` of a nonnegative function of the region `i` lies
    between `μ` and `(1 + D) μ`;
    (shells) replacing the values off the region `l ≥ i + 2` changes that mean by at most
    `μ h_{i,l}`, a function of the region `l` whose mean of the level `c` is at most
    `α (l - i - 1)`.
    Let `m ≥ 0` be a sequence such that for `1 ≤ n ≤ 4` the mean of the level `c` of a
    nonnegative function of the region `c - n` lies between a number `ν` and `(1 + m n) ν` (the
    base cases), and `D m(n-2) + Σ_{1 ≤ k < n-2} α k m(n-2-k) + 2 α (n-2) ≤ m n` for `n ≥ 5`.
    Then the same holds for every `n` from `1` to `c`. -/
theorem chain_relative_oscillation {Ω : Type*} [Nonempty Ω] (T : ClassCondExpectTower Ω)
    (habs : ∀ {f : Ω → ℝ}, T.Adm f → T.Adm (fun x ↦ |f x|))
    (loc : ℕ → Ω → Ω)
    (hcomp : ∀ (l : ℕ) {f : Ω → ℝ}, T.Adm f → T.Adm (fun x ↦ f (loc l x)))
    (hloc : ∀ i l x, loc i (loc l x) = loc (min i l) x)
    {c : ℕ} {D : ℝ}
    (hone : ∀ i, i < c → ∀ f : Ω → ℝ, T.Adm f → (∀ x, 0 ≤ f x) → (∀ x, f (loc i x) = f x) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x, μ ≤ T.E (i + 1) f x ∧ T.E (i + 1) f x ≤ (1 + D) * μ)
    (h : ℕ → ℕ → Ω → ℝ) (hh_adm : ∀ i l, T.Adm (h i l))
    (hh_loc : ∀ i l x, h i l (loc l x) = h i l x)
    (hinf : ∀ i l, i + 2 ≤ l → l < c → ∀ f : Ω → ℝ, T.Adm f → (∀ x, 0 ≤ f x) →
      (∀ x, f (loc i x) = f x) → ∀ μ : ℝ, 0 ≤ μ →
      (∀ x, μ ≤ T.E (i + 1) f x ∧ T.E (i + 1) f x ≤ (1 + D) * μ) →
      ∀ x, |T.E (i + 1) f (loc l x) - T.E (i + 1) f x| ≤ μ * h i l x)
    (α : ℕ → ℝ)
    (hα : ∀ i l, i + 2 ≤ l → l < c → ∀ x, T.E c (h i l) x ≤ α (l - i - 1))
    (m : ℕ → ℝ) (hm0 : ∀ n, 0 ≤ m n)
    (hbase : ∀ n, 1 ≤ n → n ≤ 4 → n ≤ c → ∀ f : Ω → ℝ, T.Adm f → (∀ x, 0 ≤ f x) →
      (∀ x, f (loc (c - n) x) = f x) →
      ∃ ν : ℝ, 0 ≤ ν ∧ ∀ x, ν ≤ T.E c f x ∧ T.E c f x ≤ (1 + m n) * ν)
    (hrec : ∀ n, 5 ≤ n → D * m (n - 2) +
      ∑ k ∈ Finset.Ico 1 (n - 2), α k * m (n - 2 - k) + 2 * α (n - 2) ≤ m n) :
    ∀ n, 1 ≤ n → n ≤ c → ∀ f : Ω → ℝ, T.Adm f → (∀ x, 0 ≤ f x) →
      (∀ x, f (loc (c - n) x) = f x) →
      ∃ ν : ℝ, 0 ≤ ν ∧ ∀ x, ν ≤ T.E c f x ∧ T.E c f x ≤ (1 + m n) * ν := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hnc f hf hf0 hfr
    rcases Nat.lt_or_ge n 5 with h5 | h5
    · exact hbase n hn1 (by omega) hnc f hf hf0 hfr
    obtain ⟨i, hi⟩ : ∃ i, i = c - n := ⟨_, rfl⟩
    have hci : c = i + n := by omega
    rw [← hi] at hfr
    obtain ⟨μ, hμ0, hμ⟩ := hone i (by omega) f hf hf0 hfr
    have hE : T.Adm (T.E (i + 1) f) := T.adm_E _ hf
    have hic : i + 1 ≤ c := by omega
    have htow : ∀ x, T.E c f x = T.E c (T.E (i + 1) f) x := fun x ↦
      (T.E_tower hic hf x).symm
    have hlow : ∀ x, μ ≤ T.E c f x := fun x ↦ by
      have h1 := T.E_mono c (T.adm_const μ) hE (fun y ↦ (hμ y).1) x
      rw [T.E_const c μ x] at h1
      rw [htow x]
      exact h1
    -- five regions or more: the dependence of the first mean is summed over the shells
    have hG : ∀ l, T.Adm (fun x ↦ T.E (i + 1) f (loc l x) - μ) := fun l ↦
      hcomp l (T.adm_sub hE (T.adm_const μ))
    have hloc2 : ∀ l x, loc l (loc l x) = loc l x := fun l x ↦ by rw [hloc, min_self]
    have hosc : ∀ l, i + 2 ≤ l → l < c → ∀ x y,
        T.E c (fun z ↦ T.E (i + 1) f (loc l z) - μ) x -
          T.E c (fun z ↦ T.E (i + 1) f (loc l z) - μ) y ≤
        μ * (D * m (n - 2) +
          ∑ k ∈ Finset.Ico 1 (l - i - 1), α k * m (n - 2 - k)) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base =>
        intro _ x y
        obtain ⟨ν, _, hν⟩ := ih (n - 2) (by omega) (by omega) (by omega)
          (fun z ↦ T.E (i + 1) f (loc (i + 2) z) - μ) (hG (i + 2))
          (fun z ↦ by
            linarith [(hμ (loc (i + 2) z)).1])
          (fun z ↦ by
            have e : c - (n - 2) = i + 2 := by omega
            change T.E (i + 1) f (loc (i + 2) (loc (c - (n - 2)) z)) - μ =
              T.E (i + 1) f (loc (i + 2) z) - μ
            rw [e, hloc2])
        have hνD : ν ≤ D * μ := by
          refine (hν y).1.trans ?_
          have h1 := T.E_mono c (hG (i + 2)) (T.adm_const (D * μ))
            (fun z ↦ by
              linarith [(hμ (loc (i + 2) z)).2]) y
          rwa [T.E_const c (D * μ) y] at h1
        have h2 : m (n - 2) * ν ≤ m (n - 2) * (D * μ) :=
          mul_le_mul_of_nonneg_left hνD (hm0 _)
        have h3 : ∑ k ∈ Finset.Ico 1 (i + 2 - i - 1), α k * m (n - 2 - k) = 0 := by
          have e : i + 2 - i - 1 = 1 := by omega
          rw [e, Finset.Ico_self, Finset.sum_empty]
        rw [h3]
        linarith [(hν x).2, (hν y).1]
      | succ l hl ihl =>
        intro hlc x y
        have hlc' : l < c := by omega
        have hmin : min l (l + 1) = l := by omega
        have hh' : ∀ z, h i l (loc (l + 1) z) = h i l z := fun z ↦ by
          rw [← hh_loc i l (loc (l + 1) z), hloc, hmin, hh_loc]
        have hφA : T.Adm (fun z ↦ T.E (i + 1) f (loc (l + 1) z) - T.E (i + 1) f (loc l z)) :=
          T.adm_sub (hcomp (l + 1) hE) (hcomp l hE)
        have hψA : T.Adm (fun z ↦ μ * h i l z) := T.adm_smul μ (hh_adm i l)
        have hφle : ∀ z, |T.E (i + 1) f (loc (l + 1) z) - T.E (i + 1) f (loc l z)| ≤
            μ * h i l z := fun z ↦ by
          have h1 := hinf i l hl hlc' f hf hf0 hfr μ hμ0 hμ (loc (l + 1) z)
          rw [hloc, hmin, hh'] at h1
          rwa [abs_sub_comm] at h1
        have hφr : ∀ z, T.E (i + 1) f (loc (l + 1) (loc (l + 1) z)) -
            T.E (i + 1) f (loc l (loc (l + 1) z)) =
            T.E (i + 1) f (loc (l + 1) z) - T.E (i + 1) f (loc l z) := fun z ↦ by
          rw [hloc2, hloc, hmin]
        have hw : ∀ z, T.E c (fun z ↦ μ * h i l z) z ≤ μ * α (l - i - 1) := fun z ↦ by
          rw [T.E_smul c μ (hh_adm i l) z]
          exact mul_le_mul_of_nonneg_left (hα i l hl hlc' z) hμ0
        have hread : ∀ F : Ω → ℝ, T.Adm F → (∀ z, 0 ≤ F z) →
            (∀ z, F (loc (l + 1) z) = F z) →
            ∃ ν : ℝ, 0 ≤ ν ∧ ∀ z, ν ≤ T.E c F z ∧
              T.E c F z ≤ (1 + m (n - 2 - (l - i - 1))) * ν := by
          intro F hF hF0 hFr
          have e1 : c - (c - (l + 1)) = l + 1 := by omega
          have e2 : c - (l + 1) = n - 2 - (l - i - 1) := by omega
          obtain ⟨ν, hν0, hν⟩ := ih (c - (l + 1)) (by omega) (by omega) (by omega) F hF hF0
            (fun z ↦ by rw [e1, hFr])
          rw [e2] at hν
          exact ⟨ν, hν0, hν⟩
        have h4 := osc_E_le_of_reading T habs c (loc (l + 1))
          (hm0 (n - 2 - (l - i - 1))) hread hφA hψA hφle hφr hw x y
        have hfun : (fun z ↦ T.E (i + 1) f (loc (l + 1) z) - μ) =
            fun z ↦ (T.E (i + 1) f (loc l z) - μ) +
              (T.E (i + 1) f (loc (l + 1) z) - T.E (i + 1) f (loc l z)) := by
          funext z
          ring
        have hadd : ∀ z, T.E c (fun z ↦ T.E (i + 1) f (loc (l + 1) z) - μ) z =
            T.E c (fun z ↦ T.E (i + 1) f (loc l z) - μ) z +
              T.E c (fun z ↦ T.E (i + 1) f (loc (l + 1) z) - T.E (i + 1) f (loc l z)) z :=
          fun z ↦ (congrArg (fun F : Ω → ℝ ↦ T.E c F z) hfun).trans
            (T.E_add c (hG l) hφA z)
        have hS : ∑ k ∈ Finset.Ico 1 (l + 1 - i - 1), α k * m (n - 2 - k) =
            ∑ k ∈ Finset.Ico 1 (l - i - 1), α k * m (n - 2 - k) +
              α (l - i - 1) * m (n - 2 - (l - i - 1)) := by
          have e : l + 1 - i - 1 = (l - i - 1) + 1 := by omega
          rw [e, Finset.sum_Ico_succ_top (by omega)]
        have h6 := ihl hlc' x y
        rw [hS, hadd x, hadd y]
        linarith
    have hlast := hosc (c - 1) (by omega) (by omega)
    have hk : c - 1 - i - 1 = n - 2 := by omega
    rw [hk] at hlast
    -- the values off the last region
    have hφA : T.Adm (fun z ↦ T.E (i + 1) f z - T.E (i + 1) f (loc (c - 1) z)) :=
      T.adm_sub hE (hcomp (c - 1) hE)
    have hψA : T.Adm (fun z ↦ μ * h i (c - 1) z) := T.adm_smul μ (hh_adm i (c - 1))
    have hφle : ∀ z, |T.E (i + 1) f z - T.E (i + 1) f (loc (c - 1) z)| ≤
        μ * h i (c - 1) z := fun z ↦ by
      rw [abs_sub_comm]
      exact hinf i (c - 1) (by omega) (by omega) f hf hf0 hfr μ hμ0 hμ z
    have hw : ∀ z, T.E c (fun z ↦ μ * h i (c - 1) z) z ≤ μ * α (n - 2) := fun z ↦ by
      have h1 := hα i (c - 1) (by omega) (by omega) z
      rw [hk] at h1
      rw [T.E_smul c μ (hh_adm i (c - 1)) z]
      exact mul_le_mul_of_nonneg_left h1 hμ0
    have hlastterm : ∀ z,
        |T.E c (fun z ↦ T.E (i + 1) f z - T.E (i + 1) f (loc (c - 1) z)) z| ≤ μ * α (n - 2) :=
      fun z ↦ (abs_E_le_of_abs_le T c hφA hψA hφle z).trans (hw z)
    have hfun : T.E (i + 1) f = fun z ↦ (μ + (T.E (i + 1) f (loc (c - 1) z) - μ)) +
        (T.E (i + 1) f z - T.E (i + 1) f (loc (c - 1) z)) := by
      funext z
      ring
    have hadd : ∀ z, T.E c f z = μ + T.E c (fun z ↦ T.E (i + 1) f (loc (c - 1) z) - μ) z +
        T.E c (fun z ↦ T.E (i + 1) f z - T.E (i + 1) f (loc (c - 1) z)) z := fun z ↦ by
      have e1 : T.E c (T.E (i + 1) f) z =
          T.E c (fun z ↦ μ + (T.E (i + 1) f (loc (c - 1) z) - μ)) z +
            T.E c (fun z ↦ T.E (i + 1) f z - T.E (i + 1) f (loc (c - 1) z)) z :=
        (congrArg (fun F : Ω → ℝ ↦ T.E c F z) hfun).trans
          (T.E_add c (T.adm_add (T.adm_const μ) (hG (c - 1))) hφA z)
      have e2 : T.E c (fun z ↦ μ + (T.E (i + 1) f (loc (c - 1) z) - μ)) z =
          μ + T.E c (fun z ↦ T.E (i + 1) f (loc (c - 1) z) - μ) z :=
        (T.E_add c (T.adm_const μ) (hG (c - 1)) z).trans (by rw [T.E_const c μ z])
      rw [htow z, e1, e2]
    have hfin : ∀ x y, T.E c f x - T.E c f y ≤ μ * m n := fun x y ↦ by
      have h1 := hlast x y
      have h2 := abs_le.mp (hlastterm x)
      have h3 := abs_le.mp (hlastterm y)
      have h4 := mul_le_mul_of_nonneg_left (hrec n h5) hμ0
      have a1 := hadd x
      have a2 := hadd y
      linarith [h2.2, h3.1]
    have hbdd : BddBelow (Set.range fun x ↦ T.E c f x) := ⟨μ, by
      rintro _ ⟨x, rfl⟩
      exact hlow x⟩
    refine ⟨⨅ x, T.E c f x, hμ0.trans (le_ciInf hlow), fun x ↦ ⟨ciInf_le hbdd x, ?_⟩⟩
    have h1 : T.E c f x - μ * m n ≤ ⨅ y, T.E c f y :=
      le_ciInf fun y ↦ by linarith [hfin x y]
    have h2 : μ * m n ≤ (⨅ y, T.E c f y) * m n :=
      mul_le_mul_of_nonneg_right (le_ciInf hlow) (hm0 n)
    linarith

/-! ## Section 2. The numbers of a chain -/

/-- The sum of the powers of a number at most one half is at most twice the number. -/
private lemma sum_pow_Ico_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 (p + 1), x ^ k ≤ 2 * x - 2 * x ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h1 : 0 ≤ x ^ (p + 1) := pow_nonneg hx0 _
    have h2 : x ^ (p + 1 + 1) = x ^ (p + 1) * x := pow_succ _ _
    have h3 := mul_le_mul_of_nonneg_left hx h1
    rw [h2]
    linarith

/-- **(2) `chain_numbers`.** THE NUMBERS OF A CHAIN REPRODUCE THEMSELVES: with one step of a
    size `D ≤ λ²/4`, shells of the size `4 M ρ^k` and `ρ ≤ 2 λ²`, the sequence `m n = M λ^n`
    obeys the recursion of statement (1) as soon as `λ ≤ 1/512` and `M ≤ λ/128`: the constant
    `M` and the factor `λ` of the conclusion are those of the hypothesis. -/
theorem chain_numbers {lam M ρ D : ℝ} (hl0 : 0 < lam) (hl : lam ≤ 1 / 512) (hM0 : 0 ≤ M)
    (hM : M ≤ lam / 128) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2 * lam ^ 2) (hD : D ≤ lam ^ 2 / 4) (n : ℕ)
    (hn : 5 ≤ n) :
    D * (M * lam ^ (n - 2)) +
        ∑ k ∈ Finset.Ico 1 (n - 2), 4 * M * ρ ^ k * (M * lam ^ (n - 2 - k)) +
        2 * (4 * M * ρ ^ (n - 2)) ≤ M * lam ^ n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 5 := ⟨n - 5, by omega⟩
  have e1 : q + 5 - 2 = q + 3 := by omega
  rw [e1]
  have hMl : 0 ≤ M * lam ^ (q + 5) := by positivity
  have h1 : D * (M * lam ^ (q + 3)) ≤ 1 / 4 * (M * lam ^ (q + 5)) := by
    have e : 1 / 4 * (M * lam ^ (q + 5)) = lam ^ 2 / 4 * (M * lam ^ (q + 3)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have h2 : ∑ k ∈ Finset.Ico 1 (q + 3), 4 * M * ρ ^ k * (M * lam ^ (q + 3 - k)) ≤
      1 / 8 * (M * lam ^ (q + 5)) := by
    have hterm : ∀ k ∈ Finset.Ico 1 (q + 3), 4 * M * ρ ^ k * (M * lam ^ (q + 3 - k)) ≤
        4 * M ^ 2 * lam ^ (q + 3) * (2 * lam) ^ k := fun k hk ↦ by
      have hk' : k ≤ q + 3 := (Finset.mem_Ico.mp hk).2.le
      have h3 : ρ ^ k ≤ (2 * lam) ^ k * lam ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hρ0 (hρ.trans (le_of_eq (by ring))) k
      have h4 : lam ^ k * lam ^ (q + 3 - k) = lam ^ (q + 3) := by
        rw [← pow_add, Nat.add_sub_cancel' hk']
      calc 4 * M * ρ ^ k * (M * lam ^ (q + 3 - k))
          = 4 * M ^ 2 * lam ^ (q + 3 - k) * ρ ^ k := by ring
        _ ≤ 4 * M ^ 2 * lam ^ (q + 3 - k) * ((2 * lam) ^ k * lam ^ k) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 * M ^ 2 * (lam ^ k * lam ^ (q + 3 - k)) * (2 * lam) ^ k := by ring
        _ = 4 * M ^ 2 * lam ^ (q + 3) * (2 * lam) ^ k := by rw [h4]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have h5 : ∑ k ∈ Finset.Ico 1 (q + 3), (2 * lam) ^ k ≤
        2 * (2 * lam) - 2 * (2 * lam) ^ (q + 3) :=
      sum_pow_Ico_le (by positivity) (by linarith) (q + 2)
    have h6 : 0 ≤ (2 * lam) ^ (q + 3) := by positivity
    have h7 : ∑ k ∈ Finset.Ico 1 (q + 3), (2 * lam) ^ k ≤ 2 * (2 * lam) := by linarith
    calc 4 * M ^ 2 * lam ^ (q + 3) * ∑ k ∈ Finset.Ico 1 (q + 3), (2 * lam) ^ k
        ≤ 4 * M ^ 2 * lam ^ (q + 3) * (2 * (2 * lam)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 16 * (M * lam ^ (q + 4)) * M := by ring
      _ ≤ 16 * (M * lam ^ (q + 4)) * (lam / 128) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 1 / 8 * (M * lam ^ (q + 5)) := by ring
  have h3 : 2 * (4 * M * ρ ^ (q + 3)) ≤ 1 / 8 * (M * lam ^ (q + 5)) := by
    have h4 : ρ ^ (q + 3) ≤ (2 * lam ^ 2) ^ (q + 3) := pow_le_pow_left₀ hρ0 hρ _
    have h5 : (2 * lam ^ 2) ^ (q + 3) = 8 * lam * (2 * lam) ^ q * lam ^ (q + 5) := by ring
    have h6 : (2 * lam) ^ q ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h7 : (2 * lam ^ 2) ^ (q + 3) ≤ 1 / 64 * lam ^ (q + 5) := by
      rw [h5]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc 8 * lam * (2 * lam) ^ q ≤ 8 * lam * 1 :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ ≤ 1 / 64 := by linarith
    calc 2 * (4 * M * ρ ^ (q + 3)) = 8 * M * ρ ^ (q + 3) := by ring
      _ ≤ 8 * M * (1 / 64 * lam ^ (q + 5)) :=
          mul_le_mul_of_nonneg_left (h4.trans h7) (by positivity)
      _ = 1 / 8 * (M * lam ^ (q + 5)) := by ring
  linarith

/-! ## Section 3. The field of a region and a chain of regions with its events -/

/-- THE FIELD OF A REGION: on the non-tree links based in the blocks of `Λ` the values of the
    tree gauge of `U`, the value one on every other link. -/
def regionField {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (U : Link4D Nf → G) : Link4D Nf → G :=
  extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦
    if fineBlock4D hNf w.1.1 ∈ Λ then treeGaugeFixedNonTree hNf U w else 1)

/-- The tree gauge of the field of a region. -/
theorem treeGaugeFixedNonTree_regionField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (U : Link4D Nf → G)
    (w : NonTreeLink4D Nc Nf) :
    treeGaugeFixedNonTree hNf (regionField hNf Λ U) w =
      if fineBlock4D hNf w.1.1 ∈ Λ then treeGaugeFixedNonTree hNf U w else 1 :=
  congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 (fun w : NonTreeLink4D Nc Nf ↦
    if fineBlock4D hNf w.1.1 ∈ Λ then treeGaugeFixedNonTree hNf U w else 1)) w

/-- The field of a region of the field of a region is the field of the intersection. -/
theorem regionField_regionField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ Λ' : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    regionField hNf Λ (regionField hNf Λ' U) = regionField hNf (Λ ∩ Λ') U := by
  refine congrArg extendTreeOne (funext fun w ↦ ?_)
  rw [treeGaugeFixedNonTree_regionField G hNf Λ' U w]
  by_cases h1 : fineBlock4D hNf w.1.1 ∈ Λ <;> by_cases h2 : fineBlock4D hNf w.1.1 ∈ Λ' <;>
    simp [h1, h2]

/-- The field of a region is measurable in the field. -/
theorem measurable_regionField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Measurable (fun U : Link4D Nf → G ↦ regionField hNf Λ U) := by
  have hin : Continuous (fun U : Link4D Nf → G ↦ fun w : NonTreeLink4D Nc Nf ↦
      if fineBlock4D hNf w.1.1 ∈ Λ then treeGaugeFixedNonTree hNf U w else 1) := by
    refine continuous_pi fun w ↦ ?_
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · simp only [hw, ↓reduceIte]
      exact (continuous_apply w).comp (treeGaugeFixedNonTree_props G hNf).1
    · simp only [hw, ↓reduceIte]
      exact continuous_const
  have hc : Continuous (fun U : Link4D Nf → G ↦ regionField hNf Λ U) :=
    (continuous_extendTreeOne_field G).comp hin
  exact hc.measurable

/-- A function that reads the tree gauge on a region has the same value at the field of the
    region. -/
theorem eq_regionField_of_readsTreeGaugeOn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {f : (Link4D Nf → G) → ℝ} (hf : ReadsTreeGaugeOn hNf Λ f) (U : Link4D Nf → G) :
    f (regionField hNf Λ U) = f U :=
  hf _ _ fun w hw ↦ by rw [treeGaugeFixedNonTree_regionField G hNf Λ U w, ite_eq_left hw]

/-- A function that has the same value at the field of a region reads the tree gauge on the
    region. -/
theorem readsTreeGaugeOn_of_regionField {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {f : (Link4D Nf → G) → ℝ} (hf : ∀ U, f (regionField hNf Λ U) = f U) :
    ReadsTreeGaugeOn hNf Λ f := by
  intro U₁ U₂ h
  have e : regionField hNf Λ U₁ = regionField hNf Λ U₂ := by
    refine congrArg extendTreeOne (funext fun w ↦ ?_)
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · rw [ite_eq_left hw, ite_eq_left hw, h w hw]
    · rw [ite_eq_right hw, ite_eq_right hw]
  calc f U₁ = f (regionField hNf Λ U₁) := (hf U₁).symm
    _ = f (regionField hNf Λ U₂) := congrArg f e
    _ = f U₂ := hf U₂

/-- **(3) `RegionChain`.** A CHAIN OF REGIONS OF COARSE BLOCKS WITH ONE EVENT IN EACH STEP: every
    coarse link with an end in `Λ j` has both ends in `Λ (j + 1)`; the event `Good j` is
    measurable and reads the tree gauge on a set `Γ j` of blocks of the step from `Λ j` to
    `Λ (j + 1)`; `Δ j` is a region of `Λ c` that meets the set of no other step. -/
structure RegionChain {G : Type*} [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (c : ℕ) (Λ Γ Δ : ℕ → Finset (Site4D Nc))
    (Good : ℕ → Set (Link4D Nf → G)) : Prop where
  /-- Both ends of a coarse link that touches a region lie in the next region. -/
  nb : ∀ (j : ℕ) (ℓ : Link4D Nc), (ℓ.1 ∈ Λ j ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ j) →
    ℓ.1 ∈ Λ (j + 1) ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ (j + 1)
  /-- The set of the event of a step lies in the next region. -/
  ring_sub : ∀ j, Γ j ⊆ Λ (j + 1)
  /-- The set of the event of a step lies off its region. -/
  ring_off : ∀ j, Disjoint (Γ j) (Λ j)
  /-- The region over which the cost of an event is read lies in the last region. -/
  env_sub : ∀ j, j < c → Δ j ⊆ Λ c
  /-- That region meets the set of no other event. -/
  env_off : ∀ j j', j' ≠ j → Disjoint (Γ j') (Δ j)
  /-- The events are measurable. -/
  good_meas : ∀ j, MeasurableSet (Good j)
  /-- The event of a step reads the tree gauge on its set of blocks. -/
  good_reads : ∀ (j : ℕ) (U₁ U₂ : Link4D Nf → G),
    (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Γ j →
      treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
    (U₁ ∈ Good j ↔ U₂ ∈ Good j)

/-- The regions of a chain increase. -/
theorem RegionChain.mono {G : Type*} [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) (j : ℕ) :
    Λ j ⊆ Λ (j + 1) := fun x hx ↦ (C.nb j (x, 0) (Or.inl hx)).1

/-- The regions of a chain increase, at two indices. -/
theorem RegionChain.mono_le {G : Type*} [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) {i j : ℕ}
    (hij : i ≤ j) : Λ i ⊆ Λ j :=
  monotone_nat_of_le_succ (f := Λ) C.mono hij

/-- The field of a region of a chain at the field of another region of the chain. -/
theorem RegionChain.regionField_min {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) (i l : ℕ)
    (U : Link4D Nf → G) :
    regionField hNf (Λ i) (regionField hNf (Λ l) U) = regionField hNf (Λ (min i l)) U := by
  rw [regionField_regionField G hNf]
  rcases le_total i l with h | h
  · rw [min_eq_left h, Finset.inter_eq_left.mpr (C.mono_le h)]
  · rw [min_eq_right h, Finset.inter_eq_right.mpr (C.mono_le h)]

/-- **(4) `goodCount`.** The number of the steps of `J` whose event holds at `U`. -/
def goodCount {Ω : Type*} (Good : ℕ → Set Ω) (J : Finset ℕ) (U : Ω) : ℕ :=
  ∑ j ∈ J, (Good j).indicator (fun _ ↦ 1) U

/-- The number of the steps whose event holds is measurable. -/
theorem measurable_goodCount {Ω : Type*} [MeasurableSpace Ω] {Good : ℕ → Set Ω}
    (hG : ∀ j, MeasurableSet (Good j)) (J : Finset ℕ) : Measurable (goodCount Good J) := by
  unfold goodCount
  exact Finset.measurable_sum J fun j _ ↦ measurable_const.indicator (hG j)

/-- Two fields with the same tree gauge on the sets of the steps of `J` have the same number of
    good steps in `J`. -/
theorem RegionChain.goodCount_congr {G : Type*} [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) {J : Finset ℕ}
    {U₁ U₂ : Link4D Nf → G}
    (h : ∀ j ∈ J, ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Γ j →
      treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) :
    goodCount Good J U₁ = goodCount Good J U₂ := by
  unfold goodCount
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h1 := C.good_reads j U₁ U₂ (h j hj)
  by_cases h2 : U₁ ∈ Good j
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h1.mp h2)]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun h3 ↦ h2 (h1.mpr h3)]

/-- **(5) `FineScreens`.** THE SCREENS OF A FINE WEIGHT ALONG A CHAIN OF REGIONS: for a change of
    the fine links based in `Λ i` (from `U00` to `U10`, any values) and a change of the fine
    links based off `Λ l` (from `U00` to `U01`, any values), `1 ≤ i < l < c`, the mixed
    difference of the logarithm of the weight is at most `M θ^n`, `n` the number of the steps
    between `Λ i` and `Λ l` whose event holds at `U00`, as soon as `n ≥ 1`. -/
def FineScreens {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : (Link4D Nf → G) → ℝ)
    (Λ : ℕ → Finset (Site4D Nc)) (Good : ℕ → Set (Link4D Nf → G)) (c : ℕ) (M θ : ℝ) : Prop :=
  ∀ i l : ℕ, 1 ≤ i → i < l → l < c → ∀ U00 U10 U01 U11 : Link4D Nf → G,
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ i → U10 e = U00 e) →
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ l → U01 e = U00 e) →
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ l → U11 e = U10 e) →
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ i → U11 e = U01 e) →
    1 ≤ goodCount Good (Finset.Ico i l) U00 →
    |Real.log (W U11) - Real.log (W U10) - Real.log (W U01) + Real.log (W U00)| ≤
      M * θ ^ goodCount Good (Finset.Ico i l) U00

/-! ## Section 4. The mean over the links of a region at two outsides -/

/-- **(6) `stapledBlockKer_exchange_of_regions`.** THE KERNEL OF A BLOCK STEP SPLITS EXACTLY ACROSS
    A NEIGHBOURHOOD OF A REGION: a change of the fine links based in `Λ_a` and a change of the
    fine links based off `Λ_b`, where `Λ_b` holds both ends of every coarse link that touches
    `Λ_a`, are exchanged with no error. -/
theorem stapledBlockKer_exchange_of_regions (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ) (V : Link4D Nc → G)
    (Λ_a Λ_b : Finset (Site4D Nc))
    (hnb : ∀ ℓ : Link4D Nc, (ℓ.1 ∈ Λ_a ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_a) →
      ℓ.1 ∈ Λ_b ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_b)
    {U00 U10 U01 U11 : Link4D Nf → G}
    (h10 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ_a → U10 e = U00 e)
    (h01 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ_b → U01 e = U00 e)
    (h11 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ_b → U11 e = U10 e)
    (h11' : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ_a → U11 e = U01 e) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U11 V *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U00 V =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U10 V *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U01 V := by
  unfold stapledBlockKer
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ.1 ∈ Λ_a ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_a
  · obtain ⟨hb1, hb2⟩ := hnb ℓ hℓ
    have hin : ∀ e : Link4D Nf,
        (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        fineBlock4D hNf e.1 ∈ Λ_b := by
      rintro e (h | h)
      · rw [h]
        exact hb1
      · rw [h]
        exact hb2
    rw [(stapledLinkKer_congr_pair G hNf s a ℓ (fun e he ↦ h11 e (hin e he)) (V ℓ)).2.2,
      (stapledLinkKer_congr_pair G hNf s a ℓ (fun e he ↦ h01 e (hin e he)) (V ℓ)).2.2]
  · have hout : ∀ e : Link4D Nf,
        (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        fineBlock4D hNf e.1 ∉ Λ_a := by
      rintro e (h | h) hmem
      · rw [h] at hmem
        exact hℓ (Or.inl hmem)
      · rw [h] at hmem
        exact hℓ (Or.inr hmem)
    rw [(stapledLinkKer_congr_pair G hNf s a ℓ (fun e he ↦ h11' e (hout e he)) (V ℓ)).2.2,
      (stapledLinkKer_congr_pair G hNf s a ℓ (fun e he ↦ h10 e (hout e he)) (V ℓ)).2.2,
      mul_comm]

/-- The integral of a continuous positive weight over the links of a set is positive. -/
private lemma stepSetIntegral_pos_sc (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V U := by
  have h := stepSetCondExpect_zero_weight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos S V U
  rw [stepSetCondExpect_eq_div] at h
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a 0 S V U
  have e1 : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V U /
          stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S V U *
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S V U :=
    (div_mul_cancel₀ _ hZ.ne').symm
  rw [e1]
  exact mul_pos h hZ

/-- The arithmetic of the integrand: exchange of the kernels, screens of the weights, one
    function of the region. -/
private lemma integrand_arith {k10 k01 k11 k00 w10 w01 w11 w00 φ E : ℝ}
    (hk : k11 * k00 = k10 * k01) (hk11 : 0 ≤ k11) (hk00 : 0 ≤ k00) (hφ : 0 ≤ φ)
    (hw : w10 * w01 ≤ E * (w11 * w00)) :
    k10 * 1 * (w10 * φ) * (k01 * 1 * w01) ≤ E * (k11 * 1 * (w11 * φ) * (k00 * 1 * w00)) := by
  have h1 : 0 ≤ k11 * k00 * φ := mul_nonneg (mul_nonneg hk11 hk00) hφ
  calc k10 * 1 * (w10 * φ) * (k01 * 1 * w01) = k10 * k01 * φ * (w10 * w01) := by ring
    _ = k11 * k00 * φ * (w10 * w01) := by rw [hk]
    _ ≤ k11 * k00 * φ * (E * (w11 * w00)) := mul_le_mul_of_nonneg_left hw h1
    _ = E * (k11 * 1 * (w11 * φ) * (k00 * 1 * w00)) := by ring

/-- **(7) `stepSetCondExpectW_le_of_outsides`.** THE MEAN OVER THE LINKS OF A REGION AT TWO OUTSIDES
    THAT AGREE ON A NEIGHBOURHOOD OF THE REGION: if the exchange of any two values of the links
    of `Λ_a` between the two outsides costs the logarithm of the fine weight at most `ι`, then
    the mean of every bounded measurable `f ≥ 0` that reads the tree gauge on `Λ_a` at the one
    outside is at most `exp ι` times its mean at the other. -/
theorem stepSetCondExpectW_le_of_outsides (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → G) (Λ_a Λ_b : Finset (Site4D Nc))
    (hnb : ∀ ℓ : Link4D Nc, (ℓ.1 ∈ Λ_a ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_a) →
      ℓ.1 ∈ Λ_b ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_b)
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (hf0 : ∀ U, 0 ≤ f U) (hf_r : ReadsTreeGaugeOn hNf Λ_a f) (U U' : Link4D Nf → G)
    (hUU' : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Λ_b →
      treeGaugeFixedNonTree hNf U' w = treeGaugeFixedNonTree hNf U w)
    {ι : ℝ}
    (hscr : ∀ x y : NonTreeIn4D Nc Nf hNf Λ_a → G,
      Real.log (W (extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U)))) +
          Real.log (W (extendTreeOne (patchNonTree hNf Λ_a y (regOutProj hNf Λ_a U')))) ≤
        ι + (Real.log (W (extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U')))) +
          Real.log (W (extendTreeOne (patchNonTree hNf Λ_a y (regOutProj hNf Λ_a U)))))) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf Λ_a) f V U ≤
      Real.exp ι *
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf Λ_a) f V U' := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_a) := by
    unfold nonTreeInHaar4D
    infer_instance
  obtain ⟨BW, hBW⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  have hW_b : ∀ U : Link4D Nf → G, |W U| ≤ BW := fun U ↦ by
    have h := hBW U (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at h
  have hf_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, f (gaugeTransform4D g U) = f U := fun g hg U ↦
    hf_r _ _ fun w _ ↦ congrFun ((treeGaugeFixedNonTree_props G hNf).2.1 g hg U) w
  have hWf_m : Measurable (fun U : Link4D Nf → G ↦ W U * f U) := hW.measurable.mul hf_m
  have hWf_b : ∀ U : Link4D Nf → G, |W U * f U| ≤ |BW| * |B| := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hW_b U).trans (le_abs_self BW)) ((hf_b U).trans (le_abs_self B))
      (abs_nonneg _) (abs_nonneg _)
  have hWf_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) * f (gaugeTransform4D g U) = W U * f U :=
    fun g hg U ↦ by rw [hW_inv g hg U, hf_inv g hg U]
  -- the two integrals in the tree gauge
  have hN : ∀ U₁ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 (regNonTreeLinkSet hNf Λ_a)
          (fun U ↦ W U * f U) V U₁ =
        regTreeGaugeIntegral G hNf Λ_a s a 0 (fun U ↦ W U * f U) V (regOutProj hNf Λ_a U₁) :=
    fun U₁ ↦ stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ_a hs hs_conj a 0
      (h := fun U ↦ W U * f U) hWf_inv V U₁
  have hZ : ∀ U₁ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 (regNonTreeLinkSet hNf Λ_a) W V U₁ =
        regTreeGaugeIntegral G hNf Λ_a s a 0 W V (regOutProj hNf Λ_a U₁) :=
    fun U₁ ↦ stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ_a hs hs_conj a 0
      (h := W) hW_inv V U₁
  have hZpos : ∀ U₁ : Link4D Nf → G,
      0 < regTreeGaugeIntegral G hNf Λ_a s a 0 W V (regOutProj hNf Λ_a U₁) := fun U₁ ↦ by
    rw [← hZ U₁]
    exact stepSetIntegral_pos_sc G hs a hW hWpos (regNonTreeLinkSet hNf Λ_a) V U₁
  -- the inequality of the products of the integrals
  have hmain : regTreeGaugeIntegral G hNf Λ_a s a 0 (fun U ↦ W U * f U) V (regOutProj hNf Λ_a U) *
        regTreeGaugeIntegral G hNf Λ_a s a 0 W V (regOutProj hNf Λ_a U') ≤
      Real.exp ι *
        (regTreeGaugeIntegral G hNf Λ_a s a 0 (fun U ↦ W U * f U) V (regOutProj hNf Λ_a U') *
          regTreeGaugeIntegral G hNf Λ_a s a 0 W V (regOutProj hNf Λ_a U)) := by
    have i1 := fun o : NonTreeOut4D Nc Nf hNf Λ_a → G ↦
      integrable_regTreeGauge_of_measurable G hNf Λ_a hs a 0 hWf_m hWf_b V o
    have i2 := fun o : NonTreeOut4D Nc Nf hNf Λ_a → G ↦
      integrable_regTreeGauge_of_measurable G hNf Λ_a hs a 0 hW.measurable hW_b V o
    unfold regTreeGaugeIntegral
    rw [← integral_prod_mul, ← integral_prod_mul, ← integral_const_mul]
    refine integral_mono ((i1 _).mul_prod (i2 _)) (((i1 _).mul_prod (i2 _)).const_mul _) ?_
    rintro ⟨x, y⟩
    -- the values of the four fields on the links
    have hval : ∀ (z : NonTreeIn4D Nc Nf hNf Λ_a → G) (U₁ : Link4D Nf → G) (e : Link4D Nf)
        (he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)),
        extendTreeOne (patchNonTree hNf Λ_a z (regOutProj hNf Λ_a U₁)) e =
          patchNonTree hNf Λ_a z (regOutProj hNf Λ_a U₁) ⟨e, he⟩ := fun z U₁ e he ↦
      extendTreeOne_nonTree (patchNonTree hNf Λ_a z (regOutProj hNf Λ_a U₁)) ⟨e, he⟩
    have hoff : ∀ (z z' : NonTreeIn4D Nc Nf hNf Λ_a → G) (U₁ : Link4D Nf → G) (e : Link4D Nf),
        fineBlock4D hNf e.1 ∉ Λ_a →
        extendTreeOne (patchNonTree hNf Λ_a z (regOutProj hNf Λ_a U₁)) e =
          extendTreeOne (patchNonTree hNf Λ_a z' (regOutProj hNf Λ_a U₁)) e := by
      intro z z' U₁ e hb
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [hval z U₁ e he, hval z' U₁ e he,
          patchNonTree_apply_notMem hNf Λ_a z _ (w := ⟨e, he⟩) hb,
          patchNonTree_apply_notMem hNf Λ_a z' _ (w := ⟨e, he⟩) hb]
      · rw [extendTreeOne_tree _ he, extendTreeOne_tree _ he]
    have hon : ∀ (z : NonTreeIn4D Nc Nf hNf Λ_a → G) (e : Link4D Nf),
        fineBlock4D hNf e.1 ∈ Λ_b →
        extendTreeOne (patchNonTree hNf Λ_a z (regOutProj hNf Λ_a U')) e =
          extendTreeOne (patchNonTree hNf Λ_a z (regOutProj hNf Λ_a U)) e := by
      intro z e hb
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [hval z U' e he, hval z U e he]
        by_cases ha : fineBlock4D hNf e.1 ∈ Λ_a
        · rw [patchNonTree_apply_mem hNf Λ_a z _ (w := ⟨e, he⟩) ha,
            patchNonTree_apply_mem hNf Λ_a z _ (w := ⟨e, he⟩) ha]
        · rw [patchNonTree_apply_notMem hNf Λ_a z _ (w := ⟨e, he⟩) ha,
            patchNonTree_apply_notMem hNf Λ_a z _ (w := ⟨e, he⟩) ha]
          exact hUU' ⟨e, he⟩ hb
      · rw [extendTreeOne_tree _ he, extendTreeOne_tree _ he]
    have hker := stapledBlockKer_exchange_of_regions G hNf s a V Λ_a Λ_b hnb
      (U00 := extendTreeOne (patchNonTree hNf Λ_a y (regOutProj hNf Λ_a U)))
      (U10 := extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U)))
      (U01 := extendTreeOne (patchNonTree hNf Λ_a y (regOutProj hNf Λ_a U')))
      (U11 := extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U')))
      (hoff x y U) (hon y) (hon x) (hoff x y U')
    have hfx : f (extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U))) =
        f (extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U'))) := by
      refine hf_r _ _ fun w hw ↦ ?_
      rw [(treeGaugeFixedNonTree_props G hNf).2.2.1,
        (treeGaugeFixedNonTree_props G hNf).2.2.1,
        patchNonTree_apply_mem hNf Λ_a x _ hw, patchNonTree_apply_mem hNf Λ_a x _ hw]
    have hWW : W (extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U))) *
          W (extendTreeOne (patchNonTree hNf Λ_a y (regOutProj hNf Λ_a U'))) ≤
        Real.exp ι * (W (extendTreeOne (patchNonTree hNf Λ_a x (regOutProj hNf Λ_a U'))) *
          W (extendTreeOne (patchNonTree hNf Λ_a y (regOutProj hNf Λ_a U)))) := by
      have h1 := Real.exp_le_exp.mpr (hscr x y)
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hWpos _),
        Real.exp_log (hWpos _), Real.exp_log (hWpos _), Real.exp_log (hWpos _)] at h1
      exact h1
    simp only [wilsonBoltzmann4D_beta_zero]
    rw [hfx]
    exact integrand_arith hker (stapledBlockKer_pos G hs a _ V).le
      (stapledBlockKer_pos G hs a _ V).le (hf0 _) hWW
  rw [stepSetCondExpectW_eq_div G hs a W _ f V U, stepSetCondExpectW_eq_div G hs a W _ f V U',
    hN U, hN U', hZ U, hZ U', ← mul_div_assoc, div_le_div_iff₀ (hZpos U) (hZpos U')]
  refine hmain.trans (le_of_eq ?_)
  ring

/-! ## Section 5. The displacement of a mean by the values off a region of the chain -/

/-- The exponential of a number between zero and one half is at most one plus twice the
    number. -/
private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp x * (1 - x) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le).trans h2.le
  have h4 : 1 ≤ (1 + 2 * x) * (1 - x) := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  exact le_of_mul_le_mul_right (h3.trans h4) (by linarith)

/-- **(8) `abs_stepSetCondExpectW_regionField_sub_le`.** THE DISPLACEMENT OF THE MEAN OF ONE STEP
    BY THE VALUES OFF A LATER REGION OF THE CHAIN: if the mean over the links of `Λ (i + 1)` of a
    bounded measurable `f ≥ 0` that reads the tree gauge on `Λ i` lies between `μ` and
    `(1 + D) μ` at every configuration, then replacing the values off `Λ l`, `i + 2 ≤ l < c`,
    changes it by at most `μ · 4 M θ^n`, `n` the number of the steps between `Λ (i + 1)` and
    `Λ l` whose event holds. -/
theorem abs_stepSetCondExpectW_regionField_sub_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → G) {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) {M θ D μ : ℝ}
    (hM0 : 0 ≤ M) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hMθ : M * θ ≤ 1 / 2) (hD1 : D ≤ 1)
    (hDM : D ≤ 4 * M) (hμ0 : 0 ≤ μ) (hscr : FineScreens hNf W Λ Good c M θ) {i l : ℕ}
    (hil : i + 2 ≤ l) (hlc : l < c) {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ}
    (hf_b : ∀ U, |f U| ≤ B) (hf0 : ∀ U, 0 ≤ f U) (hf_r : ReadsTreeGaugeOn hNf (Λ i) f)
    (hμ : ∀ U : Link4D Nf → G,
      μ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W
          (regNonTreeLinkSet hNf (Λ (i + 1))) f V U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W
          (regNonTreeLinkSet hNf (Λ (i + 1))) f V U ≤ (1 + D) * μ) (U : Link4D Nf → G) :
    |stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Λ (i + 1))) f V
          (regionField hNf (Λ l) U) -
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Λ (i + 1))) f V
          U| ≤
      μ * (4 * M * θ ^ goodCount Good (Finset.Ico (i + 1) l) U) := by
  have a1 := hμ U
  have a2 := hμ (regionField hNf (Λ l) U)
  by_cases h0 : goodCount Good (Finset.Ico (i + 1) l) U = 0
  · -- no event of the shell holds: the bound of one step
    rw [h0, pow_zero, abs_le]
    have h1 : D * μ ≤ 4 * M * μ := mul_le_mul_of_nonneg_right hDM hμ0
    constructor
    · linarith [a1.1, a1.2, a2.1, a2.2]
    · linarith [a1.1, a1.2, a2.1, a2.2]
  -- at least one event holds: the screens of the weight
  have hg1 : 1 ≤ goodCount Good (Finset.Ico (i + 1) l) U := Nat.one_le_iff_ne_zero.mpr h0
  obtain ⟨ι, hι⟩ : ∃ ι : ℝ, ι = M * θ ^ goodCount Good (Finset.Ico (i + 1) l) U := ⟨_, rfl⟩
  have hι0 : 0 ≤ ι := by
    rw [hι]
    positivity
  have hιM : ι ≤ M * θ := by
    rw [hι]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hθ0 hθ1 h0) hM0
  have hι1 : ι ≤ 1 / 2 := hιM.trans hMθ
  have hnb : ∀ ℓ : Link4D Nc, (ℓ.1 ∈ Λ (i + 1) ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ (i + 1)) →
      ℓ.1 ∈ Λ l ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ l := fun ℓ hℓ ↦ by
    have h1 := C.nb (i + 1) ℓ hℓ
    have h2 : Λ (i + 1 + 1) ⊆ Λ l := C.mono_le (by omega)
    exact ⟨h2 h1.1, h2 h1.2⟩
  have hag : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Λ l →
      treeGaugeFixedNonTree hNf (regionField hNf (Λ l) U) w =
        treeGaugeFixedNonTree hNf U w := fun w hw ↦ by
    rw [treeGaugeFixedNonTree_regionField G hNf (Λ l) U w, ite_eq_left hw]
  have hf_r' : ReadsTreeGaugeOn hNf (Λ (i + 1)) f := fun U₁ U₂ h ↦
    hf_r U₁ U₂ fun w hw ↦ h w (C.mono i hw)
  -- the four fields of an exchange and their mixed difference
  have hmix : ∀ x y : NonTreeIn4D Nc Nf hNf (Λ (i + 1)) → G,
      |Real.log (W (extendTreeOne (patchNonTree hNf (Λ (i + 1)) x
            (regOutProj hNf (Λ (i + 1)) (regionField hNf (Λ l) U))))) -
          Real.log (W (extendTreeOne (patchNonTree hNf (Λ (i + 1)) x
            (regOutProj hNf (Λ (i + 1)) U)))) -
          Real.log (W (extendTreeOne (patchNonTree hNf (Λ (i + 1)) y
            (regOutProj hNf (Λ (i + 1)) (regionField hNf (Λ l) U))))) +
          Real.log (W (extendTreeOne (patchNonTree hNf (Λ (i + 1)) y
            (regOutProj hNf (Λ (i + 1)) U))))| ≤ ι := by
    intro x y
    have hoff : ∀ (z z' : NonTreeIn4D Nc Nf hNf (Λ (i + 1)) → G) (U₁ : Link4D Nf → G)
        (e : Link4D Nf), fineBlock4D hNf e.1 ∉ Λ (i + 1) →
        extendTreeOne (patchNonTree hNf (Λ (i + 1)) z (regOutProj hNf (Λ (i + 1)) U₁)) e =
          extendTreeOne (patchNonTree hNf (Λ (i + 1)) z' (regOutProj hNf (Λ (i + 1)) U₁)) e := by
      intro z z' U₁ e hb
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have h1 := extendTreeOne_nonTree (patchNonTree hNf (Λ (i + 1)) z
          (regOutProj hNf (Λ (i + 1)) U₁)) ⟨e, he⟩
        have h2 := extendTreeOne_nonTree (patchNonTree hNf (Λ (i + 1)) z'
          (regOutProj hNf (Λ (i + 1)) U₁)) ⟨e, he⟩
        rw [patchNonTree_apply_notMem hNf (Λ (i + 1)) z _ (w := ⟨e, he⟩) hb] at h1
        rw [patchNonTree_apply_notMem hNf (Λ (i + 1)) z' _ (w := ⟨e, he⟩) hb] at h2
        exact h1.trans h2.symm
      · rw [extendTreeOne_tree _ he, extendTreeOne_tree _ he]
    have hon : ∀ (z : NonTreeIn4D Nc Nf hNf (Λ (i + 1)) → G) (e : Link4D Nf),
        fineBlock4D hNf e.1 ∈ Λ l →
        extendTreeOne (patchNonTree hNf (Λ (i + 1)) z
            (regOutProj hNf (Λ (i + 1)) (regionField hNf (Λ l) U))) e =
          extendTreeOne (patchNonTree hNf (Λ (i + 1)) z (regOutProj hNf (Λ (i + 1)) U)) e := by
      intro z e hb
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have h1 := extendTreeOne_nonTree (patchNonTree hNf (Λ (i + 1)) z
          (regOutProj hNf (Λ (i + 1)) (regionField hNf (Λ l) U))) ⟨e, he⟩
        have h2 := extendTreeOne_nonTree (patchNonTree hNf (Λ (i + 1)) z
          (regOutProj hNf (Λ (i + 1)) U)) ⟨e, he⟩
        by_cases ha : fineBlock4D hNf e.1 ∈ Λ (i + 1)
        · rw [patchNonTree_apply_mem hNf (Λ (i + 1)) z _ (w := ⟨e, he⟩) ha] at h1
          rw [patchNonTree_apply_mem hNf (Λ (i + 1)) z _ (w := ⟨e, he⟩) ha] at h2
          exact h1.trans h2.symm
        · rw [patchNonTree_apply_notMem hNf (Λ (i + 1)) z _ (w := ⟨e, he⟩) ha] at h1
          rw [patchNonTree_apply_notMem hNf (Λ (i + 1)) z _ (w := ⟨e, he⟩) ha] at h2
          exact h1.trans ((hag ⟨e, he⟩ hb).trans h2.symm)
      · rw [extendTreeOne_tree _ he, extendTreeOne_tree _ he]
    -- the number of good steps at the base field is that of `U`
    have hcount : goodCount Good (Finset.Ico (i + 1) l) (extendTreeOne (patchNonTree hNf
        (Λ (i + 1)) y (regOutProj hNf (Λ (i + 1)) U))) =
          goodCount Good (Finset.Ico (i + 1) l) U := by
      refine C.goodCount_congr fun j hj w hw ↦ ?_
      have hj1 : i + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hw1 : fineBlock4D hNf w.1.1 ∉ Λ (i + 1) := fun h ↦
        Finset.disjoint_left.mp (C.ring_off j) hw (C.mono_le hj1 h)
      rw [(treeGaugeFixedNonTree_props G hNf).2.2.1,
        patchNonTree_apply_notMem hNf (Λ (i + 1)) y _ hw1]
      rfl
    have h1 := hscr (i + 1) l (by omega) (by omega) hlc
      (extendTreeOne (patchNonTree hNf (Λ (i + 1)) y (regOutProj hNf (Λ (i + 1)) U)))
      (extendTreeOne (patchNonTree hNf (Λ (i + 1)) x (regOutProj hNf (Λ (i + 1)) U)))
      (extendTreeOne (patchNonTree hNf (Λ (i + 1)) y
        (regOutProj hNf (Λ (i + 1)) (regionField hNf (Λ l) U))))
      (extendTreeOne (patchNonTree hNf (Λ (i + 1)) x
        (regOutProj hNf (Λ (i + 1)) (regionField hNf (Λ l) U))))
      (hoff x y U) (hon y) (hon x) (hoff x y _) (by rw [hcount]; exact hg1)
    rw [hcount, ← hι] at h1
    exact h1
  -- the two means are within the factor `exp ι` of each other
  have e1 := stepSetCondExpectW_le_of_outsides G hNf hs hs_conj a hW hWpos hW_inv V (Λ (i + 1))
    (Λ l) hnb hf_m hf_b hf0 hf_r' U (regionField hNf (Λ l) U) hag (ι := ι)
    (fun x y ↦ by linarith [(abs_le.mp (hmix x y)).1])
  have e2 := stepSetCondExpectW_le_of_outsides G hNf hs hs_conj a hW hWpos hW_inv V (Λ (i + 1))
    (Λ l) hnb hf_m hf_b hf0 hf_r' (regionField hNf (Λ l) U) U (fun w hw ↦ (hag w hw).symm)
    (ι := ι) (fun x y ↦ by linarith [(abs_le.mp (hmix x y)).2])
  have h3 := exp_le_one_add_two_mul hι0 hι1
  have h4 : ∀ t : ℝ, μ ≤ t → t ≤ (1 + D) * μ → Real.exp ι * t ≤ t + 4 * ι * μ := by
    intro t ht1 ht2
    have ht0 : 0 ≤ t := hμ0.trans ht1
    have h5 : Real.exp ι * t ≤ (1 + 2 * ι) * t := mul_le_mul_of_nonneg_right h3 ht0
    have h6 : (1 + D) * μ ≤ 2 * μ := mul_le_mul_of_nonneg_right (by linarith) hμ0
    have h7 : ι * t ≤ ι * (2 * μ) := mul_le_mul_of_nonneg_left (ht2.trans h6) hι0
    linarith
  have h5 := h4 _ a1.1 a1.2
  have h6 := h4 _ a2.1 a2.2
  have h7 : μ * (4 * M * θ ^ goodCount Good (Finset.Ico (i + 1) l) U) = 4 * ι * μ := by
    rw [hι]
    ring
  rw [h7, abs_le]
  constructor
  · linarith
  · linarith

/-! ## Section 6. The mean of the factor of the good steps -/

/-- **(9) `stepSetCondExpectW_pow_goodCount_le`.** THE MEAN OF THE FACTOR OF THE GOOD STEPS: if at
    every configuration the mean over the links of `Δ j` of the indicator of the complement of
    the event of the step `j` is at most `q`, then the mean over the links of `Λ c` of `θ^n`, `n`
    the number of the steps of `J` whose event holds, is at most `(θ + q)^|J|`. -/
theorem stepSetCondExpectW_pow_goodCount_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (V : Link4D Nc → G) {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) {θ q : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq0 : 0 ≤ q)
    (hcost : ∀ j, 1 ≤ j → j < c → ∀ U : Link4D Nf → G,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j))
        ((Good j)ᶜ.indicator fun _ ↦ (1 : ℝ)) V U ≤ q)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < c) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Λ c))
      (fun U' ↦ θ ^ goodCount Good J U') V U ≤ (θ + q) ^ J.card := by
  have hmeas : ∀ J : Finset ℕ, Measurable (fun U' : Link4D Nf → G ↦ θ ^ goodCount Good J U') :=
    fun J ↦ (measurable_of_countable fun n : ℕ ↦ θ ^ n).comp (measurable_goodCount C.good_meas J)
  have hbd : ∀ (J : Finset ℕ) (U' : Link4D Nf → G), |θ ^ goodCount Good J U'| ≤ 1 := fun J U' ↦ by
    rw [abs_of_nonneg (pow_nonneg hθ0 _)]
    exact pow_le_one₀ hθ0 hθ1
  revert hJ U
  induction J using Finset.induction_on with
  | empty =>
    intro _ U
    have e : (fun U' : Link4D Nf → G ↦ θ ^ goodCount Good ∅ U') = fun _ ↦ (1 : ℝ) := by
      funext U'
      simp [goodCount]
    rw [e, stepSetCondExpectW_const G hs a hW hWpos, Finset.card_empty, pow_zero]
  | @insert j₀ J hj₀ ih =>
    intro hJ U
    have hJ' : ∀ j ∈ J, 1 ≤ j ∧ j < c := fun j hj ↦ hJ j (Finset.mem_insert_of_mem hj)
    obtain ⟨hj1, hjc⟩ := hJ j₀ (Finset.mem_insert_self j₀ J)
    have hsub : ∀ e, regNonTreeLinkSet hNf (Δ j₀) e → regNonTreeLinkSet hNf (Λ c) e :=
      fun e he ↦ ⟨he.1, C.env_sub j₀ hjc he.2⟩
    -- the factor of the step `j₀` is at most `θ` plus the indicator of the complement
    have hind_m : Measurable ((Good j₀)ᶜ.indicator fun _ : Link4D Nf → G ↦ (1 : ℝ)) :=
      measurable_const.indicator (C.good_meas j₀).compl
    have hind_b : ∀ U' : Link4D Nf → G,
        |(Good j₀)ᶜ.indicator (fun _ : Link4D Nf → G ↦ (1 : ℝ)) U'| ≤ 1 := fun U' ↦ by
      by_cases h : U' ∈ (Good j₀)ᶜ
      · rw [Set.indicator_of_mem h, abs_one]
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact zero_le_one
    have hfac : ∀ U' : Link4D Nf → G, θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U' ≤
        θ + (Good j₀)ᶜ.indicator (fun _ : Link4D Nf → G ↦ (1 : ℝ)) U' := fun U' ↦ by
      by_cases h : U' ∈ Good j₀
      · have h' : U' ∉ (Good j₀)ᶜ := fun h' ↦ h' h
        rw [Set.indicator_of_mem h, pow_one, Set.indicator_of_notMem h', add_zero]
      · rw [Set.indicator_of_notMem h, pow_zero, Set.indicator_of_mem (Set.mem_compl h)]
        linarith
    have hf_m : Measurable (fun U' : Link4D Nf → G ↦
        θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U') :=
      (measurable_of_countable fun n : ℕ ↦ θ ^ n).comp
        (measurable_const.indicator (C.good_meas j₀))
    have hf_b : ∀ U' : Link4D Nf → G, |θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U'| ≤ 1 :=
      fun U' ↦ by
        rw [abs_of_nonneg (pow_nonneg hθ0 _)]
        exact pow_le_one₀ hθ0 hθ1
    have hone : ∀ U' : Link4D Nf → G,
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j₀))
          (fun U'' ↦ θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U'') V U' ≤ θ + q := fun U' ↦ by
      have hsum_b : ∀ U'' : Link4D Nf → G,
          |θ + (Good j₀)ᶜ.indicator (fun _ : Link4D Nf → G ↦ (1 : ℝ)) U''| ≤ |θ| + 1 :=
        fun U'' ↦ (abs_add_le _ _).trans (add_le_add le_rfl (hind_b U''))
      have h1 := stepSetCondExpectW_mono G hs a hW hWpos (regNonTreeLinkSet hNf (Δ j₀)) hf_m
        (measurable_const.add hind_m) hf_b hsum_b hfac V U'
      have h2 := stepSetCondExpectW_add G hs a hW hWpos (regNonTreeLinkSet hNf (Δ j₀))
        (f := fun _ : Link4D Nf → G ↦ θ)
        (g := (Good j₀)ᶜ.indicator fun _ : Link4D Nf → G ↦ (1 : ℝ)) measurable_const hind_m
        (fun _ ↦ le_refl |θ|) hind_b V U'
      rw [stepSetCondExpectW_const G hs a hW hWpos] at h2
      have h3 := hcost j₀ hj1 hjc U'
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ θ + q := by linarith
    -- the other factors do not read the links of `Δ j₀`
    have hsplit : (fun U' : Link4D Nf → G ↦ θ ^ goodCount Good (insert j₀ J) U') =
        fun U' ↦ θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U' * θ ^ goodCount Good J U' := by
      funext U'
      rw [← pow_add]
      congr 1
      unfold goodCount
      exact Finset.sum_insert hj₀
    have hcountJ : ∀ (U' : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf (Δ j₀)) → G),
        θ ^ goodCount Good J (patchLinks (regNonTreeLinkSet hNf (Δ j₀)) u U') =
          θ ^ goodCount Good J U' := fun U' u ↦ by
      have h1 : goodCount Good J (patchLinks (regNonTreeLinkSet hNf (Δ j₀)) u U') =
          goodCount Good J U' := by
        refine C.goodCount_congr fun j hj w hw ↦ ?_
        have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
        exact treeGaugeFixedNonTree_patchLinks_of_notMem G hNf (Δ j₀) u U'
          (Finset.disjoint_left.mp (C.env_off j₀ j hne) hw)
      rw [h1]
    have hpull : ∀ U' : Link4D Nf → G,
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j₀))
          (fun U'' ↦ θ ^ goodCount Good (insert j₀ J) U'') V U' ≤
        (θ + q) * θ ^ goodCount Good J U' := fun U' ↦ by
      have h1 : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j₀))
          (fun U'' ↦ θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U'' * θ ^ goodCount Good J U'')
            V U' =
          θ ^ goodCount Good J U' *
            stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j₀))
              (fun U'' ↦ θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U'') V U' :=
        stepSetCondExpectW_pull_out_off_set G s a W (regNonTreeLinkSet hNf (Δ j₀))
          (fun U'' ↦ θ ^ (Good j₀).indicator (fun _ ↦ (1 : ℕ)) U'')
          (fun U'' ↦ θ ^ goodCount Good J U'') V U' (hcountJ U')
      rw [hsplit, h1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hone U') (pow_nonneg hθ0 _)
    have hρ0 : 0 ≤ θ + q := add_nonneg hθ0 hq0
    have hg_b : ∀ U' : Link4D Nf → G, |(θ + q) * θ ^ goodCount Good J U'| ≤ |θ + q| * 1 :=
      fun U' ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbd J U') (abs_nonneg _)
    have h1 := stepSetCondExpectW_tower G hs a hW hWpos (regNonTreeLinkSet hNf (Δ j₀))
      (regNonTreeLinkSet hNf (Λ c)) hsub (hmeas (insert j₀ J)) (hbd (insert j₀ J)) V U
    have h2 := stepSetCondExpectW_mono G hs a hW hWpos (regNonTreeLinkSet hNf (Λ c))
      (measurable_stepSetCondExpectW G hs a hW (regNonTreeLinkSet hNf (Δ j₀))
        (hmeas (insert j₀ J)) V)
      ((hmeas J).const_mul (θ + q))
      (fun U' ↦ abs_stepSetCondExpectW_le G hs a hW hWpos (regNonTreeLinkSet hNf (Δ j₀))
        (hmeas (insert j₀ J)) (hbd (insert j₀ J)) V U') hg_b hpull V U
    rw [stepSetCondExpectW_const_mul G s a W (regNonTreeLinkSet hNf (Λ c)) (θ + q)
      (fun U' ↦ θ ^ goodCount Good J U') V U] at h2
    rw [← h1, Finset.card_insert_of_notMem hj₀]
    refine h2.trans ?_
    rw [pow_succ, mul_comm ((θ + q) ^ J.card)]
    exact mul_le_mul_of_nonneg_left (ih hJ' U) hρ0

/-! ## Section 7. The screens of the weight of a step -/

/-- Bounds within the factors `exp (± δ)` of a number are bounds between a number and its product
    with `1 + D` when `exp (2 δ) ≤ 1 + D`. -/
private lemma exists_le_one_add_mul {ι : Type*} {F : ι → ℝ} {δ D : ℝ}
    (hδ : Real.exp (2 * δ) ≤ 1 + D)
    (h : ∃ μ₀ : ℝ, 0 ≤ μ₀ ∧ ∀ x, Real.exp (-δ) * μ₀ ≤ F x ∧ F x ≤ Real.exp δ * μ₀) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x, μ ≤ F x ∧ F x ≤ (1 + D) * μ := by
  obtain ⟨μ₀, hμ₀, hb⟩ := h
  have hμ1 : 0 ≤ Real.exp (-δ) * μ₀ := mul_nonneg (Real.exp_pos _).le hμ₀
  refine ⟨Real.exp (-δ) * μ₀, hμ1, fun x ↦ ⟨(hb x).1, (hb x).2.trans ?_⟩⟩
  have e : Real.exp δ * μ₀ = Real.exp (2 * δ) * (Real.exp (-δ) * μ₀) := by
    have e0 : 2 * δ + -δ = δ := by ring
    rw [← mul_assoc, ← Real.exp_add, e0]
  rw [e]
  exact mul_le_mul_of_nonneg_right hδ hμ1

/-- The tower of the means over the links of the regions of a chain, at the coarse field `V`. -/
def regionTower (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G)
    (Λ : ℕ → Finset (Site4D Nc)) (hmono : ∀ j, Λ j ⊆ Λ (j + 1)) :
    ClassCondExpectTower (Link4D Nf → G) :=
  stepSetClassTowerW G hs a hW hWpos V (fun m ↦ regNonTreeLinkSet hNf (Λ m))
    (fun m _ he ↦ ⟨he.1, hmono m he.2⟩) (fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ ↦ 1)

/-- **(10) `relativeW_of_chain`.** THE RELATIVE MIXING ACROSS A CHAIN OF REGIONS AT A FINE WEIGHT
    THAT READS EVERY DISTANCE. At the coarse field `V`: if one step of the chain mixes with
    `exp (2 δ) ≤ 1 + D`, `D ≤ λ²/4`, `D ≤ 4 M`, the last `n` steps, `1 ≤ n ≤ 4`, mix with
    `exp (2 δ_n) ≤ 1 + M λ^n` (the base cases), the fine weight has the screens `M θ^n` along the
    chain, and the complement of the event of each step has a mean at most `q` at every
    configuration, with `θ + q ≤ 2 λ²`, `λ ≤ 1/512`, `M ≤ λ/128`, then the mean over the links
    of `Λ c` of every bounded measurable `F ≥ 0` that reads the tree gauge on `Λ i` is the same
    at every configuration within the factor `exp (± M λ^(c - i) / 2)`: THE CONSTANT `M` IS
    THAT OF THE FINE WEIGHT AND THE FACTOR FOR EACH STEP IS `λ`. -/
theorem relativeW_of_chain (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → G) {c : ℕ} {Λ Γ Δ : ℕ → Finset (Site4D Nc)}
    {Good : ℕ → Set (Link4D Nf → G)} (C : RegionChain hNf c Λ Γ Δ Good) {lam M θ q D δ : ℝ}
    (hl0 : 0 < lam) (hl : lam ≤ 1 / 512) (hM0 : 0 ≤ M) (hM : M ≤ lam / 128)
    (hθ0 : 0 ≤ θ) (hqq : 0 ≤ q) (hθq : θ + q ≤ 2 * lam ^ 2)
    (hD : D ≤ lam ^ 2 / 4) (hDM : D ≤ 4 * M) (hδ : Real.exp (2 * δ) ≤ 1 + D)
    (hstep : ∀ j, j < c →
      RelativeW G hNf s a W (Λ j) (regNonTreeLinkSet hNf (Λ (j + 1))) δ V)
    {δs : ℕ → ℝ} (hδs : ∀ n, 1 ≤ n → n ≤ 4 → Real.exp (2 * δs n) ≤ 1 + M * lam ^ n)
    (hbase : ∀ n, 1 ≤ n → n ≤ 4 → n ≤ c →
      RelativeW G hNf s a W (Λ (c - n)) (regNonTreeLinkSet hNf (Λ c)) (δs n) V)
    (hscr : FineScreens hNf W Λ Good c M θ)
    (hcost : ∀ j, 1 ≤ j → j < c → ∀ U : Link4D Nf → G,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j))
        ((Good j)ᶜ.indicator fun _ ↦ (1 : ℝ)) V U ≤ q)
    {i : ℕ} (hi : i < c) :
    RelativeW G hNf s a W (Λ i) (regNonTreeLinkSet hNf (Λ c)) (M * lam ^ (c - i) / 2) V := by
  have hl1 : lam ≤ 1 := by linarith
  have hlam2 : lam ^ 2 ≤ 1 / 512 := by
    calc lam ^ 2 = lam * lam := sq lam
      _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hl1 hl0.le
      _ ≤ 1 / 512 := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hMθ : M * θ ≤ 1 / 2 := by
    have h1 : M * θ ≤ M * 1 := mul_le_mul_of_nonneg_left hθ1 hM0
    linarith
  have hD1 : D ≤ 1 := by linarith
  -- the tower of the regions
  obtain ⟨T, hT⟩ : ∃ T, T = regionTower G hNf hs a hW hWpos V Λ C.mono := ⟨_, rfl⟩
  have hAdm : ∀ f : (Link4D Nf → G) → ℝ,
      T.Adm f ↔ (Measurable f ∧ ∃ B : ℝ, ∀ U, |f U| ≤ B) := fun f ↦ by
    rw [hT]
    exact Iff.rfl
  have hE : ∀ (m : ℕ) (f : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G), T.E m f U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Λ m)) f V U :=
    fun m f U ↦ by
      rw [hT]
      rfl
  have habs : ∀ {f : (Link4D Nf → G) → ℝ}, T.Adm f → T.Adm (fun x ↦ |f x|) := fun {f} hf ↦ by
    obtain ⟨h1, B, h2⟩ := (hAdm f).mp hf
    refine (hAdm _).mpr ⟨h1.abs, B, fun U ↦ ?_⟩
    rw [abs_abs]
    exact h2 U
  have hcomp : ∀ (l : ℕ) {f : (Link4D Nf → G) → ℝ}, T.Adm f →
      T.Adm (fun x ↦ f (regionField hNf (Λ l) x)) := fun l {f} hf ↦ by
    obtain ⟨h1, B, h2⟩ := (hAdm f).mp hf
    exact (hAdm _).mpr ⟨h1.comp (measurable_regionField G hNf (Λ l)), B, fun U ↦ h2 _⟩
  -- one step
  have hone : ∀ i', i' < c → ∀ f : (Link4D Nf → G) → ℝ, T.Adm f → (∀ x, 0 ≤ f x) →
      (∀ x, f (regionField hNf (Λ i') x) = f x) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x, μ ≤ T.E (i' + 1) f x ∧
        T.E (i' + 1) f x ≤ (1 + D) * μ := by
    intro i' hi' f hf hf0 hfr
    obtain ⟨hfm, hfb⟩ := (hAdm f).mp hf
    obtain ⟨μ, hμ0, hb⟩ := exists_le_one_add_mul hδ (hstep i' hi' f hfm hfb hf0
      (readsTreeGaugeOn_of_regionField hNf (Λ i') hfr))
    refine ⟨μ, hμ0, fun x ↦ ?_⟩
    rw [hE]
    exact hb x
  -- the base cases
  have hbase' : ∀ n, 1 ≤ n → n ≤ 4 → n ≤ c → ∀ f : (Link4D Nf → G) → ℝ, T.Adm f →
      (∀ x, 0 ≤ f x) → (∀ x, f (regionField hNf (Λ (c - n)) x) = f x) →
      ∃ ν : ℝ, 0 ≤ ν ∧ ∀ x, ν ≤ T.E c f x ∧ T.E c f x ≤ (1 + M * lam ^ n) * ν := by
    intro n hn1 hn4 hnc f hf hf0 hfr
    obtain ⟨hfm, hfb⟩ := (hAdm f).mp hf
    obtain ⟨ν, hν0, hb⟩ := exists_le_one_add_mul (hδs n hn1 hn4) (hbase n hn1 hn4 hnc f hfm
      hfb hf0 (readsTreeGaugeOn_of_regionField hNf (Λ (c - n)) hfr))
    refine ⟨ν, hν0, fun x ↦ ?_⟩
    rw [hE]
    exact hb x
  -- the shells
  have hh_adm : ∀ i' l, T.Adm (fun U ↦
      4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) U) := fun i' l ↦ by
    refine (hAdm _).mpr ⟨?_, |4 * M| * 1, fun U ↦ ?_⟩
    · exact ((measurable_of_countable fun n : ℕ ↦ θ ^ n).comp
        (measurable_goodCount C.good_meas (Finset.Ico (i' + 1) l))).const_mul (4 * M)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hθ0 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0 hθ1) (abs_nonneg _)
  have hh_loc : ∀ (i' l : ℕ) (U : Link4D Nf → G),
      4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) (regionField hNf (Λ l) U) =
        4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) U := fun i' l U ↦ by
    have h1 : goodCount Good (Finset.Ico (i' + 1) l) (regionField hNf (Λ l) U) =
        goodCount Good (Finset.Ico (i' + 1) l) U := by
      refine C.goodCount_congr fun j hj w hw ↦ ?_
      have hj1 : j + 1 ≤ l := (Finset.mem_Ico.mp hj).2
      rw [treeGaugeFixedNonTree_regionField G hNf (Λ l) U w,
        ite_eq_left (C.mono_le hj1 (C.ring_sub j hw))]
    rw [h1]
  have hinf : ∀ i' l, i' + 2 ≤ l → l < c → ∀ f : (Link4D Nf → G) → ℝ, T.Adm f →
      (∀ x, 0 ≤ f x) → (∀ x, f (regionField hNf (Λ i') x) = f x) → ∀ μ : ℝ, 0 ≤ μ →
      (∀ x, μ ≤ T.E (i' + 1) f x ∧ T.E (i' + 1) f x ≤ (1 + D) * μ) →
      ∀ x, |T.E (i' + 1) f (regionField hNf (Λ l) x) - T.E (i' + 1) f x| ≤
        μ * (4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) x) := by
    intro i' l hil hlc f hf hf0 hfr μ hμ0 hμ x
    obtain ⟨hfm, B, hfb⟩ := (hAdm f).mp hf
    simp only [hE] at hμ ⊢
    exact abs_stepSetCondExpectW_regionField_sub_le G hNf hs hs_conj a hW hWpos hW_inv V C hM0
      hθ0 hθ1 hMθ hD1 hDM hμ0 hscr hil hlc hfm hfb hf0
      (readsTreeGaugeOn_of_regionField hNf (Λ i') hfr) hμ x
  have hα : ∀ i' l, i' + 2 ≤ l → l < c → ∀ x,
      T.E c (fun U ↦ 4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) U) x ≤
        4 * M * (θ + q) ^ (l - i' - 1) := by
    intro i' l hil hlc x
    have h1 := stepSetCondExpectW_pow_goodCount_le G hNf hs a hW hWpos V C hθ0 hθ1 hqq hcost
      (Finset.Ico (i' + 1) l) (fun j hj ↦ by
        have h2 := Finset.mem_Ico.mp hj
        omega) x
    have e : l - (i' + 1) = l - i' - 1 := by omega
    rw [Nat.card_Ico, e] at h1
    have h3 : T.E c (fun U ↦ 4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) U) x =
        4 * M * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Λ c))
          (fun U ↦ θ ^ goodCount Good (Finset.Ico (i' + 1) l) U) V x := by
      rw [hE]
      exact stepSetCondExpectW_const_mul G s a W (regNonTreeLinkSet hNf (Λ c)) (4 * M)
        (fun U ↦ θ ^ goodCount Good (Finset.Ico (i' + 1) l) U) V x
    rw [h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  intro F hF_m hF_b hF0 hF_r
  obtain ⟨ν, hν0, hν⟩ := chain_relative_oscillation T habs
    (fun l U ↦ regionField hNf (Λ l) U) hcomp (fun i' l U ↦ C.regionField_min i' l U) hone
    (fun i' l U ↦ 4 * M * θ ^ goodCount Good (Finset.Ico (i' + 1) l) U) hh_adm hh_loc hinf
    (fun k ↦ 4 * M * (θ + q) ^ k) hα (fun n ↦ M * lam ^ n)
    (fun n ↦ mul_nonneg hM0 (pow_nonneg hl0.le n)) hbase'
    (fun n hn ↦ chain_numbers hl0 hl hM0 hM (add_nonneg hθ0 hqq) hθq hD n hn)
    (c - i) (by omega) (by omega) F ((hAdm F).mpr ⟨hF_m, hF_b⟩) hF0 (fun U ↦ by
      have e : c - (c - i) = i := by omega
      change F (regionField hNf (Λ (c - (c - i))) U) = F U
      rw [e]
      exact eq_regionField_of_readsTreeGaugeOn G hNf (Λ i) hF_r U)
  refine ⟨Real.exp (M * lam ^ (c - i) / 2) * ν, mul_nonneg (Real.exp_pos _).le hν0,
    fun U ↦ ?_⟩
  have h1 : ν ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W
      (regNonTreeLinkSet hNf (Λ c)) F V U := by
    rw [← hE]
    exact (hν U).1
  have h2 : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Λ c)) F V
      U ≤ (1 + M * lam ^ (c - i)) * ν := by
    rw [← hE]
    exact (hν U).2
  have e1 : Real.exp (-(M * lam ^ (c - i) / 2)) *
      (Real.exp (M * lam ^ (c - i) / 2) * ν) = ν := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have e2 : Real.exp (M * lam ^ (c - i) / 2) * (Real.exp (M * lam ^ (c - i) / 2) * ν) =
      Real.exp (M * lam ^ (c - i)) * ν := by
    rw [← mul_assoc, ← Real.exp_add, add_halves]
  rw [e1, e2]
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ hν0)⟩
  linarith [Real.add_one_le_exp (M * lam ^ (c - i))]

/-- The quotient of the kernels at two coarse fields is a measurable, bounded, nonnegative
    function of the fine field. -/
private lemma kerQuot_props_sc (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (V V0 : Link4D Nc → G) :
    ∃ Mq : ℝ,
      Measurable (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) ∧
      (∀ U' : Link4D Nf → G, |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0| ≤ Mq) ∧
      ∀ U' : Link4D Nf → G, 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 := by
  have hc : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).div
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V0)
      fun U' ↦ (stapledBlockKer_pos G hs a U' V0).ne'
  obtain ⟨Mq, hMq⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Mq, hc.measurable, fun U' ↦ ?_, fun U' ↦
    (div_pos (stapledBlockKer_pos G hs a U' V) (stapledBlockKer_pos G hs a U' V0)).le⟩
  have h := hMq U' (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at h

/-- **(11) `abs_log_stepStapledWeight_fourPoint_le_of_chain`.** THE SCREENS OF THE WEIGHT OF A STEP
    FROM THE SCREENS OF ITS FINE WEIGHT, WITH THE SAME CONSTANT: under the hypotheses of
    statement (10) at the coarse field `V00`, for a change of the coarse links with both ends in
    `Λ 0` and any change of the coarse links with both ends off `Λ c`, the mixed difference of
    the logarithm of the weight `Z` of the step is at most `M λ^c`. -/
theorem abs_log_stepStapledWeight_fourPoint_le_of_chain (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    (V00 V10 V01 V11 : Link4D Nc → G) {c : ℕ} (hc : 1 ≤ c)
    {Λ Γ Δ : ℕ → Finset (Site4D Nc)} {Good : ℕ → Set (Link4D Nf → G)}
    (C : RegionChain hNf c Λ Γ Δ Good) {lam M θ q D δ : ℝ}
    (hl0 : 0 < lam) (hl : lam ≤ 1 / 512) (hM0 : 0 ≤ M) (hM : M ≤ lam / 128)
    (hθ0 : 0 ≤ θ) (hqq : 0 ≤ q) (hθq : θ + q ≤ 2 * lam ^ 2)
    (hD : D ≤ lam ^ 2 / 4) (hDM : D ≤ 4 * M) (hδ : Real.exp (2 * δ) ≤ 1 + D)
    (hstep : ∀ j, j < c →
      RelativeW G hNf s a W (Λ j) (regNonTreeLinkSet hNf (Λ (j + 1))) δ V00)
    {δs : ℕ → ℝ} (hδs : ∀ n, 1 ≤ n → n ≤ 4 → Real.exp (2 * δs n) ≤ 1 + M * lam ^ n)
    (hbase : ∀ n, 1 ≤ n → n ≤ 4 → n ≤ c →
      RelativeW G hNf s a W (Λ (c - n)) (regNonTreeLinkSet hNf (Λ c)) (δs n) V00)
    (hscr : FineScreens hNf W Λ Good c M θ)
    (hcost : ∀ j, 1 ≤ j → j < c → ∀ U : Link4D Nf → G,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf (Δ j))
        ((Good j)ᶜ.indicator fun _ ↦ (1 : ℝ)) V00 U ≤ q)
    (Λ_o : Finset (Site4D Nc)) (hdisj : Disjoint Λ_o (Λ c))
    (hV10 : ∀ ℓ : Link4D Nc, V10 ℓ ≠ V00 ℓ → ℓ.1 ∈ Λ 0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ 0)
    (hV01 : ∀ ℓ : Link4D Nc, V01 ℓ ≠ V00 ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    |Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) +
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00)| ≤ M * lam ^ c := by
  obtain ⟨Mq, hq_m, hq_b, hq0⟩ := kerQuot_props_sc G (Nf := Nf) hs a V10 V00
  have hq_reads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a (Λ 0) hV10
  have hrel := relativeW_of_chain G hNf hs hs_conj a hW hWpos hW_inv V00 C hl0 hl hM0 hM hθ0
    hqq hθq hD hDM hδ hstep hδs hbase hscr hcost (i := 0) (by omega)
  obtain ⟨μ₀, _, hrat⟩ := hrel (fun U' : Link4D Nf → G ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V10 /
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00) hq_m ⟨Mq, hq_b⟩ hq0 hq_reads
  have hq01_reads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a Λ_o hV01
  have hoff : ∀ (U : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf (Λ c)) → G),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (patchLinks (regNonTreeLinkSet hNf (Λ c)) u U) V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (patchLinks (regNonTreeLinkSet hNf (Λ c)) u U) V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 :=
    fun U u ↦ readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj hq01_reads U u
  have h1 := abs_log_stepStapledWeight_fourPoint_le G hs a hW hWpos
    (regNonTreeLinkSet hNf (Λ c)) V00 V10 V01 V11
    (fun U ↦ stapledBlockKer_mul_eq_of_exchange G s a U V00 V10 V01 V11 hex)
    hoff (fun U ↦ (hrat U).1) (fun U ↦ (hrat U).2)
  have e : 2 * (M * lam ^ (c - 0) / 2) = M * lam ^ c := by
    rw [Nat.sub_zero]
    ring
  rw [e] at h1
  exact h1

end

end Aperanton.ScreensAlongAChainOfRegions4D
