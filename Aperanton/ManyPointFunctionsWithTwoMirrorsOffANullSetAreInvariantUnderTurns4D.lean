/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ManyPointFunctionsWithTwoMirrorsAndTheLatticeSymmetriesAreInvariantUnderRotations4D

/-!
# Many-point functions with two mirrors at almost all configurations do not change under the turns

Namespace `Aperanton.FamilyWithTwoMirrorsOffANullSet4D`.

## What it proves

A configuration of points of the four-space is GENERIC (`Generic`) when the difference of any two
of its points along the second axis is not zero and is not of the size of their difference along
another axis.

1. `ae_generic_of_linear`: ALMOST ALL CONFIGURATIONS ARE GENERIC, in every family of
   configurations that an additive Haar measure moves by linear maps with a free difference: the
   points over any places of a plane at almost all transverse coordinates (`ae_generic_patches`),
   the pairs of independent words (`ae_generic_pairs`), and the configurations of the space
   (`ae_generic_volume`).
2. `sum_mean_nonneg_of_ae`: kernels whose sums over all pairs of `N` points are at least `- N c`
   at almost all points have a nonnegative sum of their means over two independent points.
3. `GenericFamily H s K₀ D`: a function `H k` of `k` points for every `k`, zero off the generic
   configurations and continuous at them; one at no point; invariant under the moves of the
   space, the signed permutations of the axes that keep the second axis and the order of the
   points; with sums over the pairs of words in the mirror of the time and in the mirror of the
   exchange of the time and the first axis that are nonnegative up to the diagonal (the pairs of a
   word with itself), where the loss is a number `D` of the length and of the separation; and at
   most `K₀ ^ k` times the product over the points of `1 + ∑ |x_i - x_j| ^ (-s)`.
4. `GenericFamily.turn_invariant`: THE STATEMENT: with `3 < s < 5` every `H k` takes the same value
   at a generic configuration over distinct places of the plane of the time and the first axis
   and at its turn by any angle in this plane, when the turned configuration is generic.

## From which hypotheses

The fields of `GenericFamily` and `3 < s < 5`. No continuity at the configurations that are not
generic, no modulus and no continuous symmetry is among them.

## The row in the library

`MirrorFamily.rotation_invariant`
(`ManyPointFunctionsWithTwoMirrorsAndTheLatticeSymmetriesAreInvariantUnderRotations4D`) is the
statement for functions that are continuous at every configuration of pairwise distinct points and
have positive sums at all words. The means over patches of the transverse plane, the chains of
new letters and the turn of a function of lists with two mirrors are taken from there; here the
means exist from the values at almost all transverse coordinates, and the diagonal of the sums,
which no generic configuration holds, is lost at the order `N` among `N ^ 2` pairs.

## The constants at the values the hypotheses force

`s < 5` enters as there: the four powers of `turn_of_two_mirrors` and the one power that the mean
over the two transverse coordinates gains. `D` does not enter the conclusion.

## The controls

The function that is one at the generic configurations and zero elsewhere is such a family, with
`K₀ = 1` and `D = 1` (`genericFamily_one`), and its values do not change under the turns. The
product over the axes of the functions `exp (- |x_μ|)` does not have the field `exch`.

## The field it works towards

The invariance of the limits of the correlators of the rungs under the rotations from their
product bound alone, without the hypothesis `ShellModulus` of
`complete_of_cold_schedule_and_productBound_from_three`: the limits exist and are continuous at
the generic configurations (`Mirrors.move` of
`MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D`), and the end theorem reads them
under integrals.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal NNReal

namespace Aperanton.FamilyWithTwoMirrorsOffANullSet4D

open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN)
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.TurnFromTwoMirrors4D Aperanton.PlaneFamily4D
open Aperanton.ChainOfSmearedInsertions4D
open Aperanton.FamilyWithTwoMirrors4D
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
  (rotPt rotPlane)

noncomputable section

/-! ## 1. Generic configurations -/

section Configurations

/-- **A GENERIC CONFIGURATION**: the difference of two of its points along the second axis is not
    zero and is not of the size of their difference along another axis. -/
def Generic {k : ℕ} (x : SpacetimeN k) : Prop :=
  ∀ i j, i ≠ j → x i 2 ≠ x j 2 ∧ ∀ ν, ν ≠ 2 → |x i ν - x j ν| ≠ |x i 2 - x j 2|

variable {k : ℕ} {x : SpacetimeN k}

lemma Generic.injective (h : Generic x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  exact (h i j hne).1 (by rw [hij])

lemma Generic.add (h : Generic x) (v : Spacetime4) : Generic fun i ↦ x i + v := by
  intro i j hij
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  exact ⟨fun e ↦ (h i j hij).1 (add_right_cancel e), (h i j hij).2⟩

lemma Generic.comp (h : Generic x) {k' : ℕ} {e : Fin k' → Fin k} (he : Function.Injective e) :
    Generic fun i ↦ x (e i) := fun i j hij ↦ h (e i) (e j) (he.ne hij)

lemma abs_act_sub (g : SignedPerm4) (v v' : Spacetime4) (ν : Fin 4) :
    |(g • v : Spacetime4) ν - (g • v' : Spacetime4) ν| = |v (g.perm ν) - v' (g.perm ν)| := by
  rw [SignedPerm4.smul_apply, SignedPerm4.smul_apply, ← mul_sub, abs_mul]
  by_cases h : g.neg ν = true
  · rw [ite_eq_left h, abs_neg, abs_one, one_mul]
  · rw [ite_eq_right h, abs_one, one_mul]

lemma norm_act_sub (g : SignedPerm4) (v v' : Spacetime4) :
    ‖(g • v : Spacetime4) - (g • v' : Spacetime4)‖ = ‖v - v'‖ := by
  have key : ∀ (g : SignedPerm4) (v v' : Spacetime4),
      ‖(g • v : Spacetime4) - (g • v' : Spacetime4)‖ ≤ ‖v - v'‖ := fun g v v' ↦ by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ν ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_act_sub]
    exact norm_le_pi_norm (v - v') (g.perm ν)
  refine le_antisymm (key g v v') ?_
  have h := key g⁻¹ (g • v) (g • v')
  rwa [inv_smul_smul, inv_smul_smul] at h

/-- The signed permutations of the axes that keep the second axis keep the generic
    configurations. -/
lemma Generic.act (h : Generic x) {g : SignedPerm4} (hg : g.perm 2 = 2) :
    Generic fun i ↦ (g • x i : Spacetime4) := by
  intro i j hij
  refine ⟨fun e ↦ (h i j hij).1 ?_, fun ν hν ↦ ?_⟩
  · have h1 := abs_act_sub g (x i) (x j) 2
    have e' : (g • x i : Spacetime4) 2 = (g • x j : Spacetime4) 2 := e
    rw [hg, e', sub_self, abs_zero] at h1
    exact sub_eq_zero.mp (abs_eq_zero.mp h1.symm)
  · change |(g • x i : Spacetime4) ν - (g • x j : Spacetime4) ν|
      ≠ |(g • x i : Spacetime4) 2 - (g • x j : Spacetime4) 2|
    rw [abs_act_sub, abs_act_sub, hg]
    exact (h i j hij).2 _ fun e ↦ hν (g.perm.injective (e.trans hg.symm))

/-- The configurations near a generic one are generic. -/
lemma Generic.eventually (h : Generic x) : ∀ᶠ y in 𝓝 x, Generic y := by
  have hc : ∀ (i : Fin k) (ν : Fin 4), Continuous fun y : SpacetimeN k ↦ y i ν := fun i ν ↦
    (continuous_apply ν).comp (continuous_apply i)
  change ∀ᶠ y : SpacetimeN k in 𝓝 x, ∀ i j, i ≠ j →
    y i 2 ≠ y j 2 ∧ ∀ ν, ν ≠ 2 → |y i ν - y j ν| ≠ |y i 2 - y j 2|
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun y hne ↦ absurd hij hne
  · have h1 : ∀ᶠ y : SpacetimeN k in 𝓝 x, y i 2 ≠ y j 2 :=
      ((hc i 2).continuousAt.ne_iff_eventually_ne (hc j 2).continuousAt).mp (h i j hij).1
    have h2 : ∀ᶠ y : SpacetimeN k in 𝓝 x, ∀ ν, ν ≠ 2 → |y i ν - y j ν| ≠ |y i 2 - y j 2| := by
      refine eventually_all.mpr fun ν ↦ ?_
      by_cases hν : ν = 2
      · exact Eventually.of_forall fun y hne ↦ absurd hν hne
      · have h3 := (((hc i ν).sub (hc j ν)).abs.continuousAt.ne_iff_eventually_ne
          ((hc i 2).sub (hc j 2)).abs.continuousAt).mp ((h i j hij).2 ν hν)
        exact h3.mono fun y hy _ ↦ hy
    filter_upwards [h1, h2] with y h3 h4 _
    exact ⟨h3, h4⟩

lemma isOpen_generic (k : ℕ) : IsOpen {x : SpacetimeN k | Generic x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx ↦ Generic.eventually hx

end Configurations

/-! ## 2. Almost all configurations are generic -/

section NullSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- A linear function that is not zero takes a given value on a null set only. -/
lemma ae_ne_of_linear (μ : Measure E) [μ.IsAddHaarMeasure] (ℓ : E →ₗ[ℝ] ℝ) {v : E} (hv : ℓ v ≠ 0)
    (c : ℝ) : ∀ᵐ y ∂μ, ℓ y ≠ c := by
  have h0 : μ {y | ℓ y = c} = 0 := by
    by_cases h : ∃ p, ℓ p = c
    · obtain ⟨p, hp⟩ := h
      have hs : AffineSubspace.mk' p (LinearMap.ker ℓ) ≠ ⊤ := by
        intro htop
        have h1 : p + v ∈ AffineSubspace.mk' p (LinearMap.ker ℓ) := by
          rw [htop]
          exact AffineSubspace.mem_top ℝ E _
        rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at h1
        exact hv h1
      refine measure_mono_null (fun y hy ↦ ?_) (Measure.addHaar_affineSubspace μ _ hs)
      change y ∈ AffineSubspace.mk' p (LinearMap.ker ℓ)
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hp]
      exact sub_eq_zero.mpr hy
    · exact measure_mono_null (t := ∅) (fun y hy ↦ (h ⟨y, hy⟩).elim) measure_empty
  rw [ae_iff]
  simpa only [ne_eq, not_not] using h0

/-- **ALMOST ALL CONFIGURATIONS ARE GENERIC**: the points `p j + X j w`, for almost all `w`, when
    for any two of them the difference of the linear maps `X` takes the value of a step along the
    second axis. -/
theorem ae_generic_of_linear (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} (p : SpacetimeN k)
    (X : Fin k → E →ₗ[ℝ] Spacetime4)
    (hX : ∀ i j, i ≠ j → ∃ v, X i v - X j v = (Pi.single 2 1 : Spacetime4)) :
    ∀ᵐ w ∂μ, Generic fun j ↦ p j + X j w := by
  change ∀ᵐ w ∂μ, ∀ i j, i ≠ j → (p i + X i w) 2 ≠ (p j + X j w) 2 ∧ ∀ ν, ν ≠ 2 →
    |(p i + X i w) ν - (p j + X j w) ν| ≠ |(p i + X i w) 2 - (p j + X j w) 2|
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun w hne ↦ absurd hij hne
  obtain ⟨v, hv⟩ := hX i j hij
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin 4 → E →ₗ[ℝ] ℝ, ∀ ν w, ℓ ν w = X i w ν - X j w ν :=
    ⟨fun ν ↦ (LinearMap.proj ν : Spacetime4 →ₗ[ℝ] ℝ) ∘ₗ (X i - X j), fun _ _ ↦ rfl⟩
  have hv' : ∀ ν, ℓ ν v = (Pi.single 2 1 : Spacetime4) ν := fun ν ↦ by
    rw [hℓ, ← hv]
    rfl
  have v2 : ℓ 2 v = 1 := by rw [hv', Pi.single_eq_same]
  have vν : ∀ ν, ν ≠ 2 → ℓ ν v = 0 := fun ν hν ↦ by rw [hv', Pi.single_eq_of_ne hν]
  have h2 := ae_ne_of_linear μ (ℓ 2) (v := v) (by rw [v2]; exact one_ne_zero)
    (-(p i 2 - p j 2))
  have h3 : ∀ᵐ w ∂μ, ∀ ν, ν ≠ 2 → (ℓ ν - ℓ 2) w ≠ (p i 2 - p j 2) - (p i ν - p j ν) ∧
      (ℓ ν + ℓ 2) w ≠ -((p i 2 - p j 2) + (p i ν - p j ν)) := by
    refine eventually_all.mpr fun ν ↦ ?_
    by_cases hν : ν = 2
    · exact Eventually.of_forall fun w hne ↦ absurd hν hne
    · have a := ae_ne_of_linear μ (ℓ ν - ℓ 2) (v := v)
        (by rw [LinearMap.sub_apply, v2, vν ν hν]; norm_num)
        ((p i 2 - p j 2) - (p i ν - p j ν))
      have b := ae_ne_of_linear μ (ℓ ν + ℓ 2) (v := v)
        (by rw [LinearMap.add_apply, v2, vν ν hν]; norm_num)
        (-((p i 2 - p j 2) + (p i ν - p j ν)))
      filter_upwards [a, b] with w ha hb _
      exact ⟨ha, hb⟩
  filter_upwards [h2, h3] with w k2 k3 _
  have e : ∀ ν, (p i + X i w) ν - (p j + X j w) ν = (p i ν - p j ν) + ℓ ν w := fun ν ↦ by
    rw [hℓ, Pi.add_apply, Pi.add_apply]
    ring
  refine ⟨fun h ↦ k2 ?_, fun ν hν h ↦ ?_⟩
  · have h1 := e 2
    linarith
  · rw [e, e] at h
    obtain ⟨a, b⟩ := k3 ν hν
    rw [LinearMap.sub_apply] at a
    rw [LinearMap.add_apply] at b
    rcases abs_eq_abs.mp h with h1 | h1
    · exact a (by linarith)
    · exact b (by linarith)

end NullSets

/-- Almost all configurations of the space are generic. -/
theorem ae_generic_volume (k : ℕ) : ∀ᵐ x : SpacetimeN k, Generic x := by
  classical
  have h := ae_generic_of_linear (volume : Measure (SpacetimeN k)) (k := k) 0
    (fun j ↦ (LinearMap.proj j : (Fin k → Spacetime4) →ₗ[ℝ] Spacetime4)) fun i j hij ↦
      ⟨Pi.single i (Pi.single 2 1), by
        rw [LinearMap.proj_apply, LinearMap.proj_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hij), sub_zero]⟩
  filter_upwards [h] with x hx
  have e : (fun j ↦ (0 : SpacetimeN k) j + (LinearMap.proj j :
      (Fin k → Spacetime4) →ₗ[ℝ] Spacetime4) x) = x := funext fun j ↦ zero_add (x j)
  rwa [e] at hx

/-- the places over the origin of the plane, as a linear map of the transverse coordinates -/
def trMap : Tr →ₗ[ℝ] Spacetime4 where
  toFun y := pt 0 y
  map_add' y y' := by
    funext μ
    fin_cases μ
    · exact (add_zero (0 : ℝ)).symm
    · exact (add_zero (0 : ℝ)).symm
    · rfl
    · rfl
  map_smul' c y := by
    funext μ
    fin_cases μ
    · exact (mul_zero c).symm
    · exact (mul_zero c).symm
    · rfl
    · rfl

lemma pt_eq_add (z : ℂ) (y : Tr) : pt z y = pt z 0 + trMap y := by
  funext μ
  fin_cases μ
  · exact (add_zero z.re).symm
  · exact (add_zero z.im).symm
  · exact (zero_add (y 0)).symm
  · exact (zero_add (y 1)).symm

lemma trMap_step : trMap (Pi.single 0 1) = (Pi.single 2 1 : Spacetime4) := by
  funext μ
  fin_cases μ
  · rfl
  · rfl
  · exact (Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) 0 1).trans
      (Pi.single_eq_same (M := fun _ : Fin 4 ↦ ℝ) 2 1).symm
  · exact (Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ ℝ) (by decide : (1 : Fin 2) ≠ 0) 1).trans
      (Pi.single_eq_of_ne (M := fun _ : Fin 4 ↦ ℝ) (by decide : (3 : Fin 4) ≠ 2) 1).symm

section Laws

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- A product of laws grows with its factors. -/
lemma pi_le_pi {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  have h1 : (Measure.pi μ).toOuterMeasure
      ≤ OuterMeasure.pi fun i ↦ (ν i).toOuterMeasure := by
    rw [OuterMeasure.le_pi]
    intro s _
    change Measure.pi μ (Set.pi Set.univ s) ≤ ∏ i, ν i (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ ↦ h i (s i)
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have h2 : Measure.pi ν s = OuterMeasure.pi (fun i ↦ (ν i).toOuterMeasure) s := by
    rw [Measure.pi_def]
    exact toMeasure_apply _ _ hs
  rw [h2]
  exact h1 s

/-- A product of laws with bounded densities has a bounded density. -/
lemma pi_le_smul_pi {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    {c : ι → ℝ≥0} (h : ∀ i, μ i ≤ c i • ν i) : Measure.pi μ ≤ (∏ i, c i) • Measure.pi ν := by
  have e : Measure.pi (fun i ↦ c i • ν i) = (∏ i, c i) • Measure.pi ν := by
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
      ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]
  rw [← e]
  exact pi_le_pi h

end Laws

lemma patches_le {k : ℕ} (i : Fin k → Patch) : ∃ c : ℝ≥0,
    (Measure.pi fun j ↦ (i j).ν) ≤ c • (volume : Measure (Fin k → Tr)) :=
  ⟨∏ j, (i j).M.toNNReal, pi_le_smul_pi (ν := fun _ : Fin k ↦ (volume : Measure Tr))
    fun j ↦ (i j).dom⟩

/-- **OVER ANY PLACES OF THE PLANE ALMOST ALL TRANSVERSE COORDINATES GIVE A GENERIC
    CONFIGURATION.** -/
theorem ae_generic_patches {k : ℕ} (z : Fin k → ℂ) (i : Fin k → Patch) :
    ∀ᵐ y ∂(Measure.pi fun j ↦ (i j).ν), Generic fun j ↦ pt (z j) (y j) := by
  classical
  obtain ⟨c, hc⟩ := patches_le i
  refine (Measure.absolutelyContinuous_of_le_smul hc).ae_le ?_
  have h := ae_generic_of_linear (volume : Measure (Fin k → Tr)) (fun j ↦ pt (z j) 0)
    (fun j ↦ trMap ∘ₗ (LinearMap.proj j : (Fin k → Tr) →ₗ[ℝ] Tr)) fun a b hab ↦
      ⟨Pi.single a (Pi.single 0 1), by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab), map_zero,
          sub_zero, trMap_step]⟩
  filter_upwards [h] with y hy
  have e : (fun j ↦ pt (z j) (y j)) = fun j ↦ pt (z j) 0
      + (trMap ∘ₗ (LinearMap.proj j : (Fin k → Tr) →ₗ[ℝ] Tr)) y := funext fun j ↦
    pt_eq_add (z j) (y j)
  rwa [e]

/-- **THE PAIRS OF INDEPENDENT WORDS ARE GENERIC**: for `N` independent samples of finitely many
    words, at almost all of them the configuration of every pair of two different words is
    generic, over any places of the plane. -/
theorem ae_generic_pairs {X : Type*} [Fintype X] {m : X → ℕ} (ν : ∀ x, Fin (m x) → Patch) (N : ℕ)
    (z : ∀ x y : X, Fin (m x + m y) → ℂ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin N ↦ Measure.pi fun x ↦ Measure.pi fun j ↦ (ν x j).ν),
      ∀ i j : Fin N × X, i ≠ j →
        Generic fun a ↦ pt (z i.2 j.2 a) (Fin.append (w i.1 i.2) (w j.1 j.2) a) := by
  classical
  choose c hc using fun x ↦ patches_le (ν x)
  have h1 : (Measure.pi fun x ↦ Measure.pi fun j ↦ (ν x j).ν)
      ≤ (∏ x, c x) • (volume : Measure (∀ x, Fin (m x) → Tr)) := pi_le_smul_pi hc
  have h2 : (Measure.pi fun _ : Fin N ↦ Measure.pi fun x ↦ Measure.pi fun j ↦ (ν x j).ν)
      ≤ (∏ _p : Fin N, ∏ x, c x) • (volume : Measure (Fin N → ∀ x, Fin (m x) → Tr)) :=
    pi_le_smul_pi fun _ ↦ h1
  refine (Measure.absolutelyContinuous_of_le_smul h2).ae_le ?_
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun w hne ↦ absurd hij hne
  -- the coordinates of the letters
  obtain ⟨L, hL⟩ : ∃ L : ∀ (q : Fin N × X), Fin (m q.2) →
      ((Fin N → ∀ x, Fin (m x) → Tr) →ₗ[ℝ] Tr), ∀ q l w, L q l w = w q.1 q.2 l :=
    ⟨fun q l ↦ (LinearMap.proj l : (Fin (m q.2) → Tr) →ₗ[ℝ] Tr)
      ∘ₗ (LinearMap.proj q.2 : (∀ x, Fin (m x) → Tr) →ₗ[ℝ] (Fin (m q.2) → Tr))
      ∘ₗ (LinearMap.proj q.1 : (Fin N → ∀ x, Fin (m x) → Tr) →ₗ[ℝ] ∀ x, Fin (m x) → Tr),
      fun _ _ _ ↦ rfl⟩
  obtain ⟨un, hun⟩ : ∃ un : ∀ (q : Fin N × X), Fin (m q.2) → Fin N → ∀ x, Fin (m x) → Tr,
      ∀ q l, un q l = Pi.single q.1 (Pi.single q.2 (Pi.single l (Pi.single 0 1))) :=
    ⟨fun q l ↦ Pi.single q.1 (Pi.single q.2 (Pi.single l (Pi.single 0 1))), fun _ _ ↦ rfl⟩
  have same : ∀ q l, L q l (un q l) = Pi.single 0 1 := fun q l ↦ by
    rw [hL, hun, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
  have letter : ∀ q l l', l' ≠ l → L q l' (un q l) = 0 := fun q l l' h ↦ by
    rw [hL, hun, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne h]
  have word : ∀ q q' l l', q' ≠ q → L q' l' (un q l) = 0 := fun q q' l l' h ↦ by
    rw [hL, hun]
    by_cases h3 : q'.1 = q.1
    · have h4 : q'.2 ≠ q.2 := fun h4 ↦ h (Prod.ext h3 h4)
      rw [h3, Pi.single_eq_same, Pi.single_eq_of_ne h4]
      rfl
    · rw [Pi.single_eq_of_ne h3]
      rfl
  obtain ⟨Y, hYl, hYr⟩ : ∃ Y : Fin (m i.2 + m j.2) → ((Fin N → ∀ x, Fin (m x) → Tr) →ₗ[ℝ] Tr),
      (∀ l, Y (Fin.castAdd _ l) = L i l) ∧ ∀ l, Y (Fin.natAdd _ l) = L j l :=
    ⟨Fin.addCases (fun l ↦ L i l) fun l ↦ L j l, fun l ↦ Fin.addCases_left l,
      fun l ↦ Fin.addCases_right l⟩
  have hY : ∀ a w, Y a w = Fin.append (w i.1 i.2) (w j.1 j.2) a := fun a w ↦ by
    induction a using Fin.addCases with
    | left l => rw [hYl, hL, Fin.append_left]
    | right l => rw [hYr, hL, Fin.append_right]
  have free : ∀ a b, a ≠ b → ∃ v, Y a v = Pi.single 0 1 ∧ Y b v = 0 := fun a b hab ↦ by
    induction a using Fin.addCases with
    | left l =>
      refine ⟨un i l, by rw [hYl, same], ?_⟩
      induction b using Fin.addCases with
      | left l' => rw [hYl, letter i l l' fun e ↦ hab (by rw [e])]
      | right l' => rw [hYr, word i j l l' (Ne.symm hij)]
    | right l =>
      refine ⟨un j l, by rw [hYr, same], ?_⟩
      induction b using Fin.addCases with
      | left l' => rw [hYl, word j i l l' hij]
      | right l' => rw [hYr, letter j l l' fun e ↦ hab (by rw [e])]
  have i1 : ∀ x, (volume : Measure (Fin (m x) → Tr)).IsAddHaarMeasure := fun x ↦
    Measure.pi.isAddHaarMeasure fun _ ↦ (volume : Measure Tr)
  have i2 : (volume : Measure (∀ x, Fin (m x) → Tr)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun x ↦ (volume : Measure (Fin (m x) → Tr))
  have i3 : (volume : Measure (Fin N → ∀ x, Fin (m x) → Tr)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun _ ↦ (volume : Measure (∀ x, Fin (m x) → Tr))
  have h := ae_generic_of_linear (volume : Measure (Fin N → ∀ x, Fin (m x) → Tr))
    (fun a ↦ pt (z i.2 j.2 a) 0) (fun a ↦ trMap ∘ₗ Y a) fun a b hab ↦ by
      obtain ⟨v, h3, h4⟩ := free a b hab
      exact ⟨v, by rw [LinearMap.comp_apply, LinearMap.comp_apply, h3, h4, map_zero, sub_zero,
        trMap_step]⟩
  filter_upwards [h] with w hw _
  have e : (fun a ↦ pt (z i.2 j.2 a) (Fin.append (w i.1 i.2) (w j.1 j.2) a))
      = fun a ↦ pt (z i.2 j.2 a) 0 + (trMap ∘ₗ Y a) w := funext fun a ↦ by
    rw [LinearMap.comp_apply, hY]
    exact pt_eq_add _ _
  rwa [e]

/-! ## 3. The mean of a kernel over independent points -/

section Samples

variable {X : Type*} [Fintype X] {Ω : X → Type*} [∀ x, MeasurableSpace (Ω x)]
  (P : ∀ x, Measure (Ω x)) [∀ x, IsProbabilityMeasure (P x)]

/-- **THE MEAN OF A KERNEL WITH SUMS THAT ARE POSITIVE UP TO THE DIAGONAL**: kernels between the
    points of finitely many spaces whose sums over all pairs of `N` points are at least `- N c₁` at
    almost all points have a nonnegative sum of their means over two independent points. -/
theorem sum_mean_nonneg_of_ae (K : ∀ x y, Ω x → Ω y → ℝ)
    (hK : ∀ x y, Measurable fun ab : Ω x × Ω y ↦ K x y ab.1 ab.2) {C : X → X → ℝ}
    (hC : ∀ x y a b, |K x y a b| ≤ C x y) {c₁ : ℝ}
    (hpos : ∀ N : ℕ, ∀ᵐ w ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P),
      -(N * c₁) ≤ ∑ p, ∑ q, ∑ x, ∑ y, K x y (w p x) (w q y)) :
    0 ≤ ∑ x, ∑ y, ∫ ab, K x y ab.1 ab.2 ∂((P x).prod (P y)) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ x, ∑ y, ∫ ab, K x y ab.1 ab.2 ∂((P x).prod (P y)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ x, ∑ y, C x y := ⟨_, rfl⟩
  rw [← hI]
  have m : ∀ {N : ℕ} (p q : Fin N) (x y : X),
      Measurable fun w : Fin N → ∀ z, Ω z ↦ (w p x, w q y) := fun p q x y ↦
    ((measurable_pi_apply x).comp (measurable_pi_apply p)).prodMk
      ((measurable_pi_apply y).comp (measurable_pi_apply q))
  have hint : ∀ {N : ℕ} (p q : Fin N) (x y : X),
      Integrable (fun w : Fin N → ∀ z, Ω z ↦ K x y (w p x) (w q y))
        (Measure.pi fun _ : Fin N ↦ Measure.pi P) := fun p q x y ↦
    Integrable.of_bound ((hK x y).comp (m p q x y)).aestronglyMeasurable (C x y)
      (Eventually.of_forall fun w ↦ hC x y _ _)
  have hint2 : ∀ {N : ℕ} (p q : Fin N),
      Integrable (fun w : Fin N → ∀ z, Ω z ↦ ∑ x, ∑ y, K x y (w p x) (w q y))
        (Measure.pi fun _ : Fin N ↦ Measure.pi P) := fun p q ↦
    integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint p q x y
  have hpair : ∀ {N : ℕ} (p q : Fin N),
      ∫ w, ∑ x, ∑ y, K x y (w p x) (w q y) ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P)
        ≤ I + if p = q then c - I else 0 := by
    intro N p q
    by_cases h : p = q
    · rw [ite_eq_left h, add_sub_cancel]
      refine (integral_mono (hint2 p q) (integrable_const c) fun w ↦ ?_).trans (le_of_eq ?_)
      · change ∑ x, ∑ y, K x y (w p x) (w q y) ≤ c
        rw [hc]
        exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          (le_abs_self _).trans (hC x y _ _)
      · rw [integral_const, probReal_univ, one_smul]
    · rw [ite_eq_right h, add_zero, hI,
        integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint p q x y]
      refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [integral_finsetSum _ fun y _ ↦ hint p q x y]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← law_of_two P h x y,
        integral_map (m p q x y).aemeasurable (hK x y).aestronglyMeasurable]
  have key : ∀ N : ℕ, -(N * c₁) ≤ (N : ℝ) * (N * I + (c - I)) := by
    intro N
    have h0 : -(N * c₁) ≤ ∫ w, ∑ p, ∑ q, ∑ x, ∑ y, K x y (w p x) (w q y)
        ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P) := by
      have h := integral_mono_ae (integrable_const (-(N * c₁)))
        (integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint2 p q) (hpos N)
      rwa [integral_const, probReal_univ, one_smul] at h
    calc -(N * c₁) ≤ ∫ w, ∑ p, ∑ q, ∑ x, ∑ y, K x y (w p x) (w q y)
          ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P) := h0
      _ = ∑ p, ∑ q, ∫ w, ∑ x, ∑ y, K x y (w p x) (w q y)
          ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P) := by
        rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint2 p q]
        exact Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hint2 p q
      _ ≤ ∑ p : Fin N, ∑ q : Fin N, (I + if p = q then c - I else 0) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpair p q
      _ = (N : ℝ) * (N * I + (c - I)) := by
        have h : ∀ p : Fin N, ∑ q : Fin N, (I + if p = q then c - I else 0)
            = N * I + (c - I) := fun p ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ p)]
        rw [Finset.sum_congr rfl fun p _ ↦ h p, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨N, hN⟩ := exists_nat_gt ((c + c₁) / -I)
  have h2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr N.succ_pos
  have h3 : 0 ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * I + (c - I) + c₁) := by
    have h4 := key (N + 1)
    linarith
  replace h3 := (mul_nonneg_iff_of_pos_left h2).mp h3
  rw [div_lt_iff₀ (neg_pos.mpr hneg)] at hN
  push_cast at h3
  linarith
end Samples

/-! ## 4. The family -/

/-- **THE SUMS OVER THE PAIRS OF WORDS IN A MIRROR `R` ARE NONNEGATIVE UP TO THE DIAGONAL**: for
    finitely many words of points of `A` whose pairs of different words are generic, every word and
    its image having all points apart by `δ i`, the sum is at least minus the sum of the squares of
    the coefficients times the number `D` of the length and the separation. -/
def MirrorSums (H : ∀ k, SpacetimeN k → ℝ) (D : ℕ → ℝ → ℝ) (R : Spacetime4 → Spacetime4)
    (A : Set Spacetime4) : Prop :=
  ∀ {I : Type} (S : Finset I) (κ : I → ℕ) (w : ∀ i, SpacetimeN (κ i)) (δ c : I → ℝ),
    (∀ i ∈ S, ∀ l, w i l ∈ A) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Generic (k := κ i + κ j) (Fin.append (fun l ↦ R (w i l)) (w j))) →
    (∀ i ∈ S, 0 < δ i) →
    (∀ i ∈ S, ∀ a b, a ≠ b → δ i ≤ ‖Fin.append (fun l ↦ R (w i l)) (w i) a
      - Fin.append (fun l ↦ R (w i l)) (w i) b‖) →
    -∑ i ∈ S, c i ^ 2 * D (κ i + κ i) (δ i) ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j
      * H (κ i + κ j) (Fin.append (fun l ↦ R (w i l)) (w j))

/-- **A FAMILY OF MANY-POINT FUNCTIONS WITH TWO MIRRORS OFF A NULL SET**: for every `k` a function
    of `k` points of the four-space, zero off the generic configurations and continuous at them, one
    at no point, invariant under the moves of the space, the signed permutations of the axes that
    keep the second axis and the order of the points, with sums over the pairs of words in the
    mirror of the time and in the mirror of the exchange of the time and the first axis that are
    nonnegative up to the diagonal, and at most `K₀ ^ k` times the product over the points of
    `1 + ∑ |x_i - x_j| ^ (-s)`. -/
structure GenericFamily (H : ∀ k, SpacetimeN k → ℝ) (s K₀ : ℝ) (D : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ (k : ℕ) (x : SpacetimeN k), Generic x → ContinuousAt (H k) x
  off : ∀ (k : ℕ) (x : SpacetimeN k), ¬Generic x → H k x = 0
  zero : ∀ x : SpacetimeN 0, H 0 x = 1
  add : ∀ (k : ℕ) (x : SpacetimeN k) (v : Spacetime4), Generic x → H k (fun i ↦ x i + v) = H k x
  act : ∀ (k : ℕ) (g : SignedPerm4) (x : SpacetimeN k), g.perm 2 = 2 → Generic x →
    H k (fun i ↦ g • x i) = H k x
  perm : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (x : SpacetimeN k), Generic x →
    H k (fun i ↦ x (π i)) = H k x
  time : MirrorSums H D (fun v ↦ (reflAxis 0 • v : Spacetime4)) {v | 0 < v 0}
  exch : MirrorSums H D (fun v ↦ (ofPerm (Equiv.swap 0 1) • v : Spacetime4)) {v | v 1 < v 0}
  nonneg : 0 ≤ K₀
  bound : ∀ (k : ℕ) (x : SpacetimeN k), Generic x →
    |H k x| ≤ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s))

namespace GenericFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} {D : ℕ → ℝ → ℝ} (hH : GenericFamily H s K₀ D)

include hH

/-! ### The symmetries at every configuration -/

lemma add' {k : ℕ} (x : SpacetimeN k) (v : Spacetime4) : H k (fun i ↦ x i + v) = H k x := by
  by_cases h : Generic x
  · exact hH.add k x v h
  · rw [hH.off k x h, hH.off]
    intro h'
    refine h ?_
    have h2 := h'.add (-v)
    simpa only [add_neg_cancel_right] using h2

lemma act' {k : ℕ} (g : SignedPerm4) (hg : g.perm 2 = 2) (x : SpacetimeN k) :
    H k (fun i ↦ (g • x i : Spacetime4)) = H k x := by
  by_cases h : Generic x
  · exact hH.act k g x hg h
  · rw [hH.off k x h, hH.off]
    intro h'
    have hg' : (g⁻¹).perm 2 = 2 := by rw [inv_perm, Equiv.Perm.inv_eq_iff_eq, hg]
    have h2 := h'.act hg'
    simp only [inv_smul_smul] at h2
    exact h h2

/-- The values, read at another set of `k` indices. -/
lemma equiv {k k' : ℕ} (e : Fin k ≃ Fin k') (x : SpacetimeN k') :
    H k (fun i ↦ x (e i)) = H k' x := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr e
  by_cases h : Generic x
  · exact hH.perm k e x h
  · rw [hH.off k x h, hH.off]
    intro h'
    have h2 := h'.comp e.symm.injective
    simp only [e.apply_symm_apply] at h2
    exact h h2

/-! ### The bounds and the measurability -/

lemma abs_le (hs : 0 ≤ s) {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z)
    (y : Fin k → Tr) : |H k (fun j ↦ pt (z j) (y j))|
      ≤ K₀ ^ k * ∏ i, fac (3 ^ s) s (fun i j ↦ ‖z i - z j‖) y i := by
  by_cases hg : Generic fun j ↦ pt (z j) (y j)
  · refine (hH.bound k _ hg).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH.nonneg k))
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)
    · unfold fac
      rw [Finset.mul_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
      have hij : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj).symm)
      rw [pt_sub]
      exact rpow_norm_pt_le hs hij (y i - y j)
  · rw [hH.off k _ hg, abs_zero]
    exact mul_nonneg (pow_nonneg hH.nonneg k) (Finset.prod_nonneg fun i _ ↦
      fac_nonneg (Real.rpow_nonneg (by norm_num) s) (fun _ _ ↦ norm_nonneg _) y i)

lemma abs_le_cap (hs : 0 ≤ s) {k : ℕ} {z : Fin k → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) (y : Fin k → Tr) :
    |H k (fun j ↦ pt (z j) (y j))| ≤ cap s K₀ k δ := by
  have hA : (0 : ℝ) ≤ 3 ^ s := Real.rpow_nonneg (by norm_num) s
  refine (hH.abs_le hs (injective_of_sep hδ h) y).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH.nonneg k))
  refine (Finset.prod_le_prod₀ (fun i _ ↦ fac_nonneg hA (fun _ _ ↦ norm_nonneg _) y i)
    fun i _ ↦ fac_le hA hs hδ h y i).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma measurable (k : ℕ) : Measurable (H k) := by
  classical
  have h1 : ContinuousOn (H k) {x | Generic x} := fun x hx ↦
    (hH.cont k x hx).continuousWithinAt
  have h2 := h1.measurable_piecewise (g := fun _ ↦ (0 : ℝ)) continuousOn_const
    (isOpen_generic k).measurableSet
  have e : Set.piecewise {x | Generic x} (H k) (fun _ ↦ (0 : ℝ)) = H k := by
    funext x
    by_cases h : Generic x
    · exact Set.piecewise_eq_of_mem _ _ _ h
    · exact (Set.piecewise_eq_of_notMem _ _ _ h).trans (hH.off k x h).symm
  rwa [e] at h2

lemma measurable_transverse {k : ℕ} (z : Fin k → ℂ) :
    Measurable fun y : Fin k → Tr ↦ H k (fun j ↦ pt (z j) (y j)) := by
  have h : Continuous fun y : Fin k → Tr ↦ (fun j ↦ pt (z j) (y j) : SpacetimeN k) :=
    continuous_pi fun j ↦ continuous_pt.comp
      ((continuous_const (y := z j)).prodMk (continuous_apply j))
  exact (hH.measurable k).comp h.measurable

/-- The means at places at mutual distances of at least `δ`. -/
lemma abs_mean_le (hs : 0 ≤ s) {k : ℕ} {z : Fin k → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) (i : Fin k → Patch) :
    |mean H k z i| ≤ cap s K₀ k δ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun j ↦ (i j).ν)
    (f := fun y : Fin k → Tr ↦ H k fun j ↦ pt (z j) (y j)) (C := cap s K₀ k δ)
    (Eventually.of_forall fun y ↦ hH.abs_le_cap hs hδ h y)
  rwa [probReal_univ, mul_one] at h1

/-- **THE MEANS ARE CONTINUOUS ALONG MOVING PLACES THAT STAY APART**: at almost all transverse
    coordinates the values converge. -/
lemma tendsto_mean (hs : 0 ≤ s) {k : ℕ} {T : Type*} {L : Filter T} [L.IsCountablyGenerated]
    {z : T → Fin k → ℂ} {z₀ : Fin k → ℂ} (hz : Tendsto z L (𝓝 z₀)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᶠ t in L, ∀ i j, i ≠ j → δ ≤ ‖z t i - z t j‖) (i : Fin k → Patch) :
    Tendsto (fun t ↦ mean H k (z t) i) L (𝓝 (mean H k z₀ i)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ cap s K₀ k δ) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun t ↦ (hH.measurable_transverse (z t)).aestronglyMeasurable
  · filter_upwards [hsep] with t ht
    exact Eventually.of_forall fun y ↦ hH.abs_le_cap hs hδ ht y
  · filter_upwards [ae_generic_patches z₀ i] with y hy
    refine (hH.cont k _ hy).tendsto.comp ?_
    exact tendsto_pi_nhds.mpr fun j ↦ (continuous_pt.tendsto (z₀ j, y j)).comp
      ((tendsto_pi_nhds.mp hz j).prodMk_nhds tendsto_const_nhds)

/-- The means, read at another set of `k` indices. -/
lemma mean_equiv {k k' : ℕ} (e : Fin k ≃ Fin k') (z : Fin k' → ℂ) (i : Fin k' → Patch) :
    mean H k (fun j ↦ z (e j)) (fun j ↦ i (e j)) = mean H k' z i := by
  unfold mean
  rw [integral_pi_equiv e fun j ↦ (i j).ν]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have h := hH.equiv e fun j' ↦ pt (z j') (y (e.symm j'))
  simpa only [e.symm_apply_apply] using h

/-! ### The lists -/

lemma onList_ofFn {k : ℕ} (p : Fin k → ℂ × Patch) :
    onList H (List.ofFn p) = mean H k (fun j ↦ (p j).1) fun j ↦ (p j).2 := by
  have hk : (List.ofFn p).length = k := List.length_ofFn
  rw [← hH.mean_equiv (finCongr hk) (fun j ↦ (p j).1) fun j ↦ (p j).2]
  unfold onList
  have e : ∀ j, (List.ofFn p).get j = p (finCongr hk j) := fun j ↦ List.get_ofFn p j
  simp only [e]

lemma onList_nil : onList H [] = 1 := by
  unfold onList mean
  have h : (fun y : Fin ([] : List (ℂ × Patch)).length → Tr ↦
      H ([] : List (ℂ × Patch)).length fun j ↦
        pt (([] : List (ℂ × Patch)).get j).1 (y j)) = fun _ ↦ 1 := funext fun y ↦ hH.zero _
  rw [h, integral_const, probReal_univ, one_smul]

lemma onList_perm {l l' : List (ℂ × Patch)} (h : l.Perm l') (hl : (l.map Prod.fst).Nodup) :
    onList H l = onList H l' := by
  classical
  have hl' : (l'.map Prod.fst).Nodup := (h.map _).nodup_iff.mp hl
  have n1 : l.Nodup := hl.of_map _
  have n2 : l'.Nodup := hl'.of_map _
  obtain ⟨e, he⟩ : ∃ e : Fin l.length ≃ Fin l'.length, ∀ i, l'.get (e i) = l.get i := by
    refine ⟨(List.Nodup.getEquiv l n1).trans ((Equiv.subtypeEquivRight fun _ ↦ h.mem_iff).trans
      (List.Nodup.getEquiv l' n2).symm), fun i ↦ ?_⟩
    exact congrArg Subtype.val ((List.Nodup.getEquiv l' n2).apply_symm_apply
      ⟨l.get i, h.mem_iff.mp (List.get_mem _ _)⟩)
  have h1 := hH.mean_equiv e (fun j ↦ (l'.get j).1) fun j ↦ (l'.get j).2
  simp only [he] at h1
  exact h1

/-- A symmetry of the functions of the places passes to the lists. -/
lemma onList_map {φ : ℂ → ℂ}
    (h : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr),
      H k (fun j ↦ pt (φ (z j)) (y j)) = H k (fun j ↦ pt (z j) (y j))) (l : List (ℂ × Patch)) :
    onList H (l.map fun p ↦ (φ p.1, p.2)) = onList H l := by
  rw [ofFn_get_map, hH.onList_ofFn]
  exact MirrorFamily.mean_congr (fun y ↦ h _ _ y) _

/-! ### A word in a mirror and a second word -/

lemma onList_pairing (θ : ℝ) (l l' : List (ℂ × Patch)) (a : ℂ) :
    onList H ((l.map mir ++ l'.map (mv a)).map (turn θ))
      = mean H (l.length + l'.length) (fun j ↦ (pairing θ l l' a j).1)
        fun j ↦ (pairing θ l l' 0 j).2 := by
  rw [ofFn_pairing, hH.onList_ofFn, pairing_snd]

lemma onList_pairing_zero (θ : ℝ) (l l' : List (ℂ × Patch)) :
    onList H ((l.map mir ++ l').map (turn θ))
      = mean H (l.length + l'.length) (fun j ↦ (pairing θ l l' 0 j).1)
        fun j ↦ (pairing θ l l' 0 j).2 := by
  have h1 := hH.onList_pairing θ l l' 0
  rwa [map_mv_zero] at h1

/-- The kernel of the means is a mean over the points of the two words. -/
lemma kern_eq_mean (θ : ℝ) (x y : Word Patch) :
    kern (fun l ↦ onList H (l.map (turn θ))) x y
      = ∫ ab : (Fin x.1.length → Tr) × (Fin y.1.length → Tr), H (x.1.length + y.1.length)
          (fun j ↦ pt (pairing θ x.1 y.1 0 j).1 (Fin.append ab.1 ab.2 j))
        ∂((Measure.pi fun j ↦ (x.1.get j).2.ν).prod
          (Measure.pi fun j ↦ (y.1.get j).2.ν)) := by
  refine (hH.onList_pairing_zero θ x.1 y.1).trans ?_
  unfold mean
  rw [integral_pi_append]
  have eL : (fun i ↦ (pairing θ x.1 y.1 0 (Fin.castAdd y.1.length i)).2.ν)
      = fun i ↦ (x.1.get i).2.ν := funext fun i ↦ by
    rw [pairing_left]
    rfl
  have eR : (fun i ↦ (pairing θ x.1 y.1 0 (Fin.natAdd x.1.length i)).2.ν)
      = fun i ↦ (y.1.get i).2.ν := funext fun i ↦ by
    rw [pairing_right]
    rfl
  rw [eL, eR]

/-- **THE POSITIVE SUMS UP TO THE DIAGONAL PASS TO THE MEANS OVER PATCHES**: of `N` independent
    samples of the words the diagonal holds `N` pairs of `N ^ 2`. -/
theorem pos_of_mirror (hs : 0 ≤ s) {θ : ℝ} {R : Spacetime4 → Spacetime4} {A : Set Spacetime4}
    (h1 : ∀ (z : ℂ) (y : Tr), 0 < z.re → pt (Complex.exp (θ * Complex.I) * z) y ∈ A)
    (h2 : ∀ (z : ℂ) (y : Tr), pt (Complex.exp (θ * Complex.I) * -conj z) y
      = R (pt (Complex.exp (θ * Complex.I) * z) y))
    (hpos : MirrorSums H D R A) (u : Word Patch →₀ ℝ) :
    0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y
      * kern (fun l ↦ onList H (l.map (turn θ))) x y := by
  unfold MirrorSums at hpos
  have hsep : ∀ x y : {x // x ∈ u.support}, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j →
      δ ≤ ‖(pairing θ x.1.1 y.1.1 0 i).1 - (pairing θ x.1.1 y.1.1 0 j).1‖ := fun x y ↦ by
    obtain ⟨δ, hδ, h⟩ := exists_sep_pairing θ x.1.2 y.1.2
    exact ⟨δ, hδ, h 0 (le_of_eq Complex.zero_re.symm)⟩
  choose δ hδ hsep using hsep
  obtain ⟨C, hCdef⟩ : ∃ C : {x // x ∈ u.support} → {x // x ∈ u.support} → ℝ, ∀ x y,
      C x y = |u x.1 * u y.1| * cap s K₀ (x.1.1.length + y.1.1.length) (δ x y) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hC : ∀ (x y : {x // x ∈ u.support}) (a : Fin x.1.1.length → Tr)
      (b : Fin y.1.1.length → Tr), |u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
        (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append a b j))| ≤ C x y :=
    fun x y a b ↦ by
      rw [abs_mul, hCdef]
      exact mul_le_mul_of_nonneg_left (hH.abs_le_cap hs (hδ x y) (hsep x y) (Fin.append a b))
        (abs_nonneg _)
  have hm : ∀ x y : {x // x ∈ u.support},
      Measurable fun ab : (Fin x.1.1.length → Tr) × (Fin y.1.1.length → Tr) ↦
        u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
          (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append ab.1 ab.2 j)) := fun x y ↦
    ((hH.measurable_transverse fun j ↦ (pairing θ x.1.1 y.1.1 0 j).1).comp
      continuous_append.measurable).const_mul _
  -- a word in the mirror and a second word, as a configuration over the places of the pairing
  have hconf : ∀ (x y : {x // x ∈ u.support}) (a : Fin x.1.1.length → Tr)
      (b : Fin y.1.1.length → Tr),
      (Fin.append (fun l ↦ R (pt (Complex.exp (θ * Complex.I) * (x.1.1.get l).1) (a l)))
        fun l ↦ pt (Complex.exp (θ * Complex.I) * (y.1.1.get l).1) (b l))
      = fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append a b j) := fun x y a b ↦ by
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left, pairing_left, ← h2]
      rfl
    | right j =>
      rw [Fin.append_right, Fin.append_right, pairing_right]
      change _ = pt (Complex.exp (θ * Complex.I) * ((y.1.1.get j).1 + 0)) (b j)
      rw [add_zero]
  have hp : ∀ N : ℕ, ∀ᵐ w ∂(Measure.pi fun _ : Fin N ↦ Measure.pi
        fun x : {x // x ∈ u.support} ↦ Measure.pi fun j ↦ (x.1.1.get j).2.ν),
      -(N * ∑ x : {x // x ∈ u.support},
          u x.1 ^ 2 * D (x.1.1.length + x.1.1.length) (δ x x / 3))
        ≤ ∑ p, ∑ q, ∑ x : {x // x ∈ u.support}, ∑ y : {x // x ∈ u.support},
        u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
          (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append (w p x) (w q y) j)) := by
    intro N
    filter_upwards [ae_generic_pairs (fun (x : {x // x ∈ u.support}) j ↦ (x.1.1.get j).2) N
      fun x y a ↦ (pairing θ x.1.1 y.1.1 0 a).1] with w hw
    have h := hpos (I := Fin N × {x // x ∈ u.support}) Finset.univ (fun i ↦ i.2.1.1.length)
      (fun i j ↦ pt (Complex.exp (θ * Complex.I) * (i.2.1.1.get j).1) (w i.1 i.2 j))
      (fun i ↦ δ i.2 i.2 / 3) (fun i ↦ u i.2.1)
      (fun i _ j ↦ h1 _ _ (i.2.1.2.pos _ (List.get_mem _ _)))
      (fun i _ j _ hij ↦ by
        have h5 := hw i j hij
        rw [← hconf] at h5
        exact h5)
      (fun i _ ↦ div_pos (hδ i.2 i.2) (by norm_num))
      (fun i _ a b hab ↦ by
        have e := hconf i.2 i.2 (w i.1 i.2) (w i.1 i.2)
        refine le_trans ?_ (le_of_eq (congrArg norm
          (congrArg₂ (· - ·) (congrFun e a) (congrFun e b)).symm))
        change δ i.2 i.2 / 3 ≤ ‖pt (pairing θ i.2.1.1 i.2.1.1 0 a).1
            (Fin.append (w i.1 i.2) (w i.1 i.2) a)
          - pt (pairing θ i.2.1.1 i.2.1.1 0 b).1 (Fin.append (w i.1 i.2) (w i.1 i.2) b)‖
        rw [pt_sub, div_le_iff₀ (by norm_num)]
        have h3 := hsep i.2 i.2 a b hab
        have h4 := norm_add_norm_le ((pairing θ i.2.1.1 i.2.1.1 0 a).1
          - (pairing θ i.2.1.1 i.2.1.1 0 b).1)
          (Fin.append (w i.1 i.2) (w i.1 i.2) a - Fin.append (w i.1 i.2) (w i.1 i.2) b)
        linarith [norm_nonneg (Fin.append (w i.1 i.2) (w i.1 i.2) a
          - Fin.append (w i.1 i.2) (w i.1 i.2) b)])
    have e1 : ∑ i : Fin N × {x // x ∈ u.support},
        u i.2.1 ^ 2 * D (i.2.1.1.length + i.2.1.1.length) (δ i.2 i.2 / 3)
        = N * ∑ x : {x // x ∈ u.support},
          u x.1 ^ 2 * D (x.1.1.length + x.1.1.length) (δ x x / 3) := by
      rw [Fintype.sum_prod_type]
      change ∑ _p : Fin N, ∑ x : {x // x ∈ u.support},
        u x.1 ^ 2 * D (x.1.1.length + x.1.1.length) (δ x x / 3) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine ((Finset.sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _).trans
      Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    exact congrArg (u x.1 * u y.1 * H (x.1.1.length + y.1.1.length) ·)
      (hconf x y (w p x) (w q y))
  have key := sum_mean_nonneg_of_ae (X := {x // x ∈ u.support})
    (Ω := fun x ↦ Fin x.1.1.length → Tr)
    (fun x ↦ Measure.pi fun j ↦ (x.1.1.get j).2.ν)
    (fun x y a b ↦ u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
      (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append a b j))) hm hC hp
  obtain ⟨g, hg⟩ : ∃ g : Word Patch → Word Patch → ℝ, ∀ x y, g x y
      = u x * u y * kern (fun l ↦ onList H (l.map (turn θ))) x y := ⟨_, fun _ _ ↦ rfl⟩
  have e1 : ∀ x y : {x // x ∈ u.support},
      ∫ ab : (Fin x.1.1.length → Tr) × (Fin y.1.1.length → Tr),
        u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
          (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append ab.1 ab.2 j))
        ∂((Measure.pi fun j ↦ (x.1.1.get j).2.ν).prod
          (Measure.pi fun j ↦ (y.1.1.get j).2.ν)) = g x.1 y.1 := fun x y ↦ by
    rw [hg, integral_const_mul, hH.kern_eq_mean θ x.1 y.1]
  have e2 : ∑ x ∈ u.support, ∑ y ∈ u.support, g x y
      = ∑ x : {x // x ∈ u.support}, ∑ y : {x // x ∈ u.support}, g x.1 y.1 :=
    (Finset.sum_coe_sort u.support fun x ↦ ∑ y ∈ u.support, g x y).symm.trans
      (Finset.sum_congr rfl fun x _ ↦
        (Finset.sum_coe_sort u.support fun y ↦ g x.1 y).symm)
  have e3 : ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y
      * kern (fun l ↦ onList H (l.map (turn θ))) x y
        = ∑ x ∈ u.support, ∑ y ∈ u.support, g x y :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ (hg x y).symm
  rw [e3, e2]
  exact key.trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ e1 x y))

/-- The sums of the words in the mirror of the other diagonal. -/
lemma diagonal : MirrorSums H D (fun v ↦ (reflAxis 1 • (ofPerm (Equiv.swap 0 1) •
      (reflAxis 1 • v : Spacetime4) : Spacetime4) : Spacetime4)) {v | -(v 1) < v 0} := by
  intro I S κ w δ c hA hG hδ hsep
  have r0 : ∀ v : Spacetime4, (reflAxis 1 • v : Spacetime4) 0 = v 0 := fun v ↦ by
    rw [reflAxis_smul, ite_eq_right (by decide)]
  have r1 : ∀ v : Spacetime4, (reflAxis 1 • v : Spacetime4) 1 = -(v 1) := fun v ↦ by
    rw [reflAxis_smul, ite_eq_left rfl]
  have e : ∀ i j, (Fin.append (fun l ↦ (ofPerm (Equiv.swap 0 1) •
        (reflAxis 1 • w i l : Spacetime4) : Spacetime4)) fun l ↦ (reflAxis 1 • w j l : Spacetime4))
      = fun a ↦ (reflAxis 1 • (Fin.append (fun l ↦ (reflAxis 1 • (ofPerm (Equiv.swap 0 1) •
        (reflAxis 1 • w i l : Spacetime4) : Spacetime4) : Spacetime4)) (w j)) a : Spacetime4) :=
    fun i j ↦ by
      funext a
      induction a using Fin.addCases with
      | left l => rw [Fin.append_left, Fin.append_left, reflAxis_reflAxis]
      | right l => rw [Fin.append_right, Fin.append_right]
  refine le_trans (hH.exch S κ (fun i l ↦ (reflAxis 1 • w i l : Spacetime4)) δ c
    (fun i hi l ↦ ?_) (fun i hi j hj hij ↦ ?_) hδ fun i hi a b hab ↦ ?_) (le_of_eq ?_)
  · change (reflAxis 1 • w i l : Spacetime4) 1 < (reflAxis 1 • w i l : Spacetime4) 0
    rw [r0, r1]
    exact hA i hi l
  · have h5 := (hG i hi j hj hij).act (g := reflAxis 1) rfl
    rw [← e i j] at h5
    exact h5
  · refine (hsep i hi a b hab).trans (le_of_eq ?_)
    exact ((congrArg norm (congrArg₂ (· - ·) (congrFun (e i i) a) (congrFun (e i i) b))).trans
      (norm_act_sub (reflAxis 1) _ _)).symm
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (c i * c j * ·) ((congrArg (H (κ i + κ j)) (e i j)).trans
        (hH.act' (reflAxis 1) rfl _))

/-! ### The cost of a new letter -/

/-- **THE COST OF A NEW LETTER**: the means at a word with `n` new letters at the time `q` in the
    mirror and the word itself grow at most like the power `2 n` of `R (1 + q ^ (-(s - 1)))`. -/
theorem chain_growth (hs : 3 < s) (θ : ℝ) (i : Patch) {q : ℝ} (hq : 0 < q)
    {l : List (ℂ × Patch)} (hl : IsWord l) : ∃ C : ℝ, ∀ n : ℕ,
      onList H ((((PlaneFamily4D.ins i q)^[n] l).map mir
          ++ (PlaneFamily4D.ins i q)^[n] l).map (turn θ))
        ≤ C * (K₀ * rate (volume : Measure Tr) (3 ^ s) s i.M * (1 + q ^ (-(s - 1)))) ^ (2 * n) := by
  have hs0 : 0 ≤ s := by linarith
  have hA : (0 : ℝ) ≤ 3 ^ s := Real.rpow_nonneg (by norm_num) s
  have hfin : (Module.finrank ℝ Tr : ℝ) = 2 := by
    have h : Module.finrank ℝ Tr = 2 := Module.finrank_fin_fun ℝ
    exact_mod_cast h
  obtain ⟨δ, hδ, hold⟩ := old_places hq hl
  refine ⟨K₀ ^ (2 * l.length) * endC (3 ^ s) s q δ δ (2 * l.length), fun n ↦ ?_⟩
  have hw : IsWord ((PlaneFamily4D.ins i q)^[n] l) := by
    have h : ((insW i hq)^[n] ⟨l, hl⟩).1 = (PlaneFamily4D.ins i q)^[n] l :=
      insW_iterate i hq ⟨l, hl⟩ n
    rw [← h]
    exact ((insW i hq)^[n] ⟨l, hl⟩).2
  have hnd : ((List.ofFn (chainPairing θ i q l n)).map Prod.fst).Nodup := by
    rw [← ofFn_chainPairing]
    exact nodup_turn θ (nodup_mirror hw hw)
  have hz := injective_places_ofFn hnd
  rw [ofFn_chainPairing, hH.onList_ofFn]
  obtain ⟨T, hT⟩ : ∃ T : Finset (Idx n l.length), T = Finset.univ.filter fun j ↦ isNew j = true :=
    ⟨_, rfl⟩
  have hmem : ∀ j, j ∈ T ↔ isNew j = true := fun j ↦ by
    rw [hT, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  have hmem' : ∀ j, j ∉ T → isNew j = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun h ↦ hj ((hmem j).mpr h)
  have hset : (T : Set (Idx n l.length)) = {j | isNew j = true} := Set.ext fun j ↦ hmem j
  have hdist : ∀ a b : Idx n l.length, ‖(chainPairing θ i q l n (num n l.length a)).1
      - (chainPairing θ i q l n (num n l.length b)).1‖ = ‖place q l n a - place q l n b‖ :=
    fun a b ↦ by
      rw [chainPairing_num, chainPairing_num]
      exact norm_turned θ _ _
  have hν : ∀ j ∈ T, (chainPairing θ i q l n (num n l.length j)).2.ν
      ≤ ENNReal.ofReal i.M • (volume : Measure Tr) := fun j hj ↦ by
    have h : label i l n j = i := by
      have hj' := (hmem j).mp hj
      rcases j with (k | j) | (k | j)
      · rfl
      · exact absurd hj' Bool.false_ne_true
      · rfl
      · exact absurd hj' Bool.false_ne_true
    rw [chainPairing_num, h]
    exact i.dom
  have h1 : ∀ a ∈ T, ∀ b ∈ T, rk a < rk b →
      2 * q * ((rk b : ℝ) - rk a) ≤ ‖(chainPairing θ i q l n (num n l.length a)).1
          - (chainPairing θ i q l n (num n l.length b)).1‖ ∧
        2 * q * ((rk b : ℝ) - rk a) ≤ ‖(chainPairing θ i q l n (num n l.length b)).1
          - (chainPairing θ i q l n (num n l.length a)).1‖ := fun a ha b hb _ ↦ by
    have ra := place_re q l n ((hmem a).mp ha)
    have rb := place_re q l n ((hmem b).mp hb)
    have h : 2 * q * ((rk b : ℝ) - rk a) ≤ ‖place q l n b - place q l n a‖ := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [Complex.sub_re, ra, rb]
      ring
    rw [hdist, hdist]
    exact ⟨by rw [norm_sub_rev]; exact h, h⟩
  have h2 : ∀ e, e ∉ T → ∃ σ' : Idx n l.length → ℕ, Set.InjOn σ' T ∧ ∀ a ∈ T,
      δ + 2 * q * σ' a ≤ ‖(chainPairing θ i q l n (num n l.length e)).1
          - (chainPairing θ i q l n (num n l.length a)).1‖ ∧
        δ + 2 * q * σ' a ≤ ‖(chainPairing θ i q l n (num n l.length a)).1
          - (chainPairing θ i q l n (num n l.length e)).1‖ := fun e he ↦ by
    obtain ⟨σ', hi, hσ⟩ := (hold n).1 e (hmem' e he)
    refine ⟨σ', by rw [hset]; exact hi, fun a ha ↦ ?_⟩
    have h := hσ a ((hmem a).mp ha)
    rw [hdist, hdist]
    exact ⟨h, by rw [norm_sub_rev]; exact h⟩
  have h3 : ∀ e, e ∉ T → ∀ e', e' ∉ T → e ≠ e' →
      δ ≤ ‖(chainPairing θ i q l n (num n l.length e)).1
        - (chainPairing θ i q l n (num n l.length e')).1‖ := fun e he e' he' hne ↦ by
    rw [hdist]
    exact (hold n).2 e e' (hmem' e he) (hmem' e' he') hne
  have hF : ∀ y : Idx n l.length → Tr, |H ((n + l.length) + (n + l.length)) fun j' ↦
      pt (chainPairing θ i q l n j').1 (y ((num n l.length).symm j'))|
        ≤ K₀ ^ ((n + l.length) + (n + l.length)) * ∏ a, fac (3 ^ s) s
          (fun a b ↦ ‖(chainPairing θ i q l n (num n l.length a)).1
            - (chainPairing θ i q l n (num n l.length b)).1‖) y a := fun y ↦ by
    have h := hH.abs_le hs0 hz fun j' ↦ y ((num n l.length).symm j')
    rwa [prod_fac_equiv (num n l.length) (3 ^ s) s (fun a b ↦
      ‖(chainPairing θ i q l n a).1 - (chainPairing θ i q l n b).1‖) y] at h
  have hT1 : Set.InjOn (rk : Idx n l.length → ℕ) T := by
    rw [hset]
    exact rk_injOn
  have hs1 : (Module.finrank ℝ Tr : ℝ) + 1 < s := by
    rw [hfin]
    linarith
  have hb := abs_integral_le_of_chain (volume : Measure Tr)
    (fun j ↦ (chainPairing θ i q l n (num n l.length j)).2.ν) hA i.nonneg hq hδ hδ hs1 T hν
    (r := fun a b ↦ ‖(chainPairing θ i q l n (num n l.length a)).1
      - (chainPairing θ i q l n (num n l.length b)).1‖) (fun _ _ _ ↦ norm_nonneg _) hT1
    h1 h2 h3 (pow_nonneg hH.nonneg _) hF
  have hTc : T.card = 2 * n := by
    rw [hT]
    exact card_new n l.length
  have hTcc : Tᶜ.card = 2 * l.length := by
    rw [hT]
    exact card_old n l.length
  have e1 : s - 2 / 2 = s - 1 := by norm_num
  have e2 : K₀ ^ ((n + l.length) + (n + l.length)) = K₀ ^ (2 * l.length) * K₀ ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hTc, hTcc, hfin, e1, e2] at hb
  have hmean := integral_pi_equiv (num n l.length) (fun j ↦ (chainPairing θ i q l n j).2.ν)
    fun y ↦ H ((n + l.length) + (n + l.length)) fun j ↦ pt (chainPairing θ i q l n j).1 (y j)
  unfold mean
  rw [hmean]
  refine (le_abs_self _).trans (hb.trans (le_of_eq ?_))
  rw [mul_assoc K₀, mul_pow K₀]
  ring

/-! ### Two mirrors, and the invariance under the turns -/

/-- **ONE MIRROR**: the means, turned by `θ`, are a function with one mirror when the turned mirror
    is a symmetry with positive sums. -/
theorem oneMirror (hs : 3 < s) (θ : ℝ)
    (hmir : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr),
      H k (fun j ↦ pt (-(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * conj (z j))) (y j))
        = H k (fun j ↦ pt (z j) (y j)))
    (hpos : ∀ u : Word Patch →₀ ℝ, 0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y
      * kern (fun l ↦ onList H (l.map (turn θ))) x y) :
    OneMirror (fun l ↦ onList H (l.map (turn θ))) (s - 1) where
  nil := hH.onList_nil
  perm l l' h hl := hH.onList_perm (h.map _) (nodup_turn θ hl)
  move l a _ := by
    have e : (l.map (mv a)).map (turn θ)
        = (l.map (turn θ)).map fun p ↦ (p.1 + Complex.exp (θ * Complex.I) * a, p.2) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ turn_mv θ a p
    change onList H ((l.map (mv a)).map (turn θ)) = onList H (l.map (turn θ))
    rw [e]
    refine hH.onList_map (φ := fun z ↦ z + Complex.exp (θ * Complex.I) * a) (fun k z y ↦ ?_) _
    simp only [pt_add_plane]
    exact hH.add' _ _
  mirror l _ := by
    have e : (l.map mir).map (turn θ) = (l.map (turn θ)).map fun p ↦
        (-(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * conj p.1), p.2) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p _ ↦ Prod.ext ?_ rfl
      change Complex.exp (θ * Complex.I) * -conj p.1
        = -(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
          * conj (Complex.exp (θ * Complex.I) * p.1))
      have h : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
          * conj (Complex.exp (θ * Complex.I)) = Complex.exp (θ * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [map_mul, ← mul_assoc, h, mul_neg]
    change onList H ((l.map mir).map (turn θ)) = onList H (l.map (turn θ))
    rw [e]
    exact hH.onList_map
      (φ := fun z ↦ -(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * conj z)) hmir _
  pos := hpos
  bdd l l' h h' := by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
    refine ⟨cap s K₀ (l.length + l'.length) δ, fun t ht ↦ ?_⟩
    have ht' : 0 ≤ (t : ℂ).re := by rwa [Complex.ofReal_re]
    change |onList H ((l.map mir ++ l'.map (mv (t : ℂ))).map (turn θ))| ≤ _
    rw [hH.onList_pairing θ l l' (t : ℂ)]
    exact hH.abs_mean_le (by linarith) hδ (hsep _ ht') _
  cont_t l l' h h' := by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
    rw [hH.onList_pairing_zero θ l l']
    have hz : Tendsto (fun (t : ℝ) j ↦ (pairing θ l l' (t : ℂ) j).1) (𝓝[>] 0)
        (𝓝 fun j ↦ (pairing θ l l' 0 j).1) := by
      have h1 := ((continuous_pairing θ l l').comp Complex.continuous_ofReal).tendsto 0
      have h2 := h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [Function.comp_def, Complex.ofReal_zero] at h2
      exact h2
    refine (hH.tendsto_mean (by linarith) hz hδ ?_ _).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hsep _ (by rw [Complex.ofReal_re]; exact (Set.mem_Ioi.mp ht).le)
    · exact Eventually.of_forall fun t ↦ (hH.onList_pairing θ l l' (t : ℂ)).symm
  cont_s l l' h h' := by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
    have hre : ∀ a : ℝ, 0 ≤ ((a : ℂ) * Complex.I).re := fun a ↦ by
      rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    have e : (fun a : ℝ ↦ onList H ((l.map mir ++ l'.map (mv ((a : ℂ) * Complex.I))).map
        (turn θ))) = fun a : ℝ ↦ mean H (l.length + l'.length)
          (fun j ↦ (pairing θ l l' ((a : ℂ) * Complex.I) j).1)
          fun j ↦ (pairing θ l l' 0 j).2 := funext fun a ↦ hH.onList_pairing θ l l' _
    change Continuous fun a : ℝ ↦ onList H ((l.map mir ++ l'.map (mv ((a : ℂ) * Complex.I))).map
      (turn θ))
    rw [e]
    have hz : Continuous fun (a : ℝ) j ↦ (pairing θ l l' ((a : ℂ) * Complex.I) j).1 :=
      (continuous_pairing θ l l').comp (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_iff_continuousAt.mpr fun a ↦ hH.tendsto_mean (by linarith) (hz.tendsto a) hδ
      (Eventually.of_forall fun b ↦ hsep _ (hre b)) _
  chain i := ⟨K₀ * rate (volume : Measure Tr) (3 ^ s) s i.M,
    mul_nonneg hH.nonneg (rate_nonneg _ _ _ _), fun _ hq _ hl ↦ hH.chain_growth hs θ i hq hl⟩

/-- The means have the mirror of the time. -/
theorem oneMirror_zero (hs : 3 < s) : OneMirror (onList H) (s - 1) := by
  have hexp : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hmir : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr),
      H k (fun j ↦ pt (-(Complex.exp (((2 * 0 : ℝ) : ℂ) * Complex.I) * conj (z j))) (y j))
        = H k (fun j ↦ pt (z j) (y j)) := fun k z y ↦ by
    rw [mul_zero, hexp]
    simp only [one_mul, pt_mirror]
    exact hH.act' (reflAxis 0) rfl _
  have h1 : ∀ (z : ℂ) (y : Tr), 0 < z.re →
      pt (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * z) y ∈ {v : Spacetime4 | 0 < v 0} :=
    fun z y hz ↦ by
      rw [hexp, one_mul]
      exact hz
  have h2 : ∀ (z : ℂ) (y : Tr), pt (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * -conj z) y
      = (reflAxis 0 • pt (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * z) y : Spacetime4) :=
    fun z y ↦ by
      rw [hexp, one_mul, one_mul]
      exact pt_mirror z y
  have h := hH.oneMirror hs 0 hmir (hH.pos_of_mirror (by linarith)
    (R := fun v ↦ (reflAxis 0 • v : Spacetime4)) (A := {v | 0 < v 0}) h1 h2
    hH.time)
  have e : (fun l : List (ℂ × Patch) ↦ onList H (l.map (turn 0))) = onList H :=
    funext fun l ↦ by rw [map_turn_zero]
  rwa [e] at h

/-- The means, turned by an eighth of a turn, have the mirror of the time. -/
theorem oneMirror_eighth (hs : 3 < s) :
    OneMirror (fun l ↦ onList H (l.map (turn (Real.pi / 4)))) (s - 1) := by
  have hI : Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have e : ((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_div_two_mul_I]
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hc : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hmir : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr),
      H k (fun j ↦ pt (-(Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)
        * conj (z j))) (y j)) = H k (fun j ↦ pt (z j) (y j)) := fun k z y ↦ by
    rw [hI]
    simp only [pt_diagonal]
    exact (hH.act' (reflAxis 1) rfl _).trans ((hH.act' (ofPerm (Equiv.swap 0 1)) (by decide)
      _).trans (hH.act' (reflAxis 1) rfl _))
  have h1 : ∀ (z : ℂ) (y : Tr), 0 < z.re →
      pt (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z) y
        ∈ {v : Spacetime4 | -(v 1) < v 0} := fun z y hz ↦ by
    change -(Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z).im
      < (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z).re
    rw [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← hcs]
    nlinarith [mul_pos hc hz]
  have h4 : Complex.I * conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
      = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    have h5 : conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
        = Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    calc Complex.I * conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
        = Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)
          * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by rw [hI, h5]
      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
  have h2 : ∀ (z : ℂ) (y : Tr), pt (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * -conj z) y
      = (reflAxis 1 • (ofPerm (Equiv.swap 0 1) • (reflAxis 1 •
        pt (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z) y : Spacetime4) :
          Spacetime4) : Spacetime4) := fun z y ↦ by
    have h : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * -conj z
        = -(Complex.I * conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z)) := by
      rw [map_mul, ← mul_assoc, h4, mul_neg]
    rw [h]
    exact pt_diagonal _ y
  exact hH.oneMirror hs (Real.pi / 4) hmir (hH.pos_of_mirror (by linarith)
    (R := fun v ↦ (reflAxis 1 • (ofPerm (Equiv.swap 0 1) • (reflAxis 1 • v : Spacetime4) :
      Spacetime4) : Spacetime4)) (A := {v | -(v 1) < v 0}) h1 h2
    hH.diagonal)

/-- The means are invariant under a quarter turn. -/
lemma quarter (l : List (ℂ × Patch)) :
    onList H (l.map (turn (Real.pi / 2))) = onList H l := by
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have e : l.map (turn (Real.pi / 2)) = l.map fun p ↦ (Complex.I * p.1, p.2) :=
    List.map_congr_left fun p _ ↦ Prod.ext (congrArg (· * p.1) hI) rfl
  rw [e]
  refine hH.onList_map (φ := fun z ↦ Complex.I * z) (fun k z y ↦ ?_) l
  simp only [pt_quarter]
  exact (hH.act' (reflAxis 0) rfl _).trans (hH.act' (ofPerm (Equiv.swap 0 1)) (by decide) _)

lemma continuous_turns (hs : 0 ≤ s) {l : List (ℂ × Patch)} (hl : (l.map Prod.fst).Nodup) :
    Continuous fun θ : ℝ ↦ onList H (l.map (turn θ)) := by
  have hz := injective_places hl
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_of_injective hz
  have hsep' : ∀ θ : ℝ, ∀ i j : Fin l.length, i ≠ j →
      δ ≤ ‖Complex.exp (θ * Complex.I) * (l.get i).1 - Complex.exp (θ * Complex.I) * (l.get j).1‖ :=
    fun θ i j hij ↦ by
      rw [norm_turned]
      exact hsep i j hij
  have e : (fun θ : ℝ ↦ onList H (l.map (turn θ))) = fun θ : ℝ ↦ mean H l.length
      (fun j ↦ Complex.exp (θ * Complex.I) * (l.get j).1) fun j ↦ (l.get j).2 := funext fun θ ↦ by
    rw [ofFn_get_map]
    exact hH.onList_ofFn fun j ↦ turn θ (l.get j)
  rw [e]
  have hc : Continuous fun (θ : ℝ) (j : Fin l.length) ↦
      Complex.exp (θ * Complex.I) * (l.get j).1 :=
    continuous_pi fun j ↦ (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  exact continuous_iff_continuousAt.mpr fun θ ↦ hH.tendsto_mean hs (hc.tendsto θ) hδ
    (Eventually.of_forall fun η ↦ hsep' η) _

/-- **THE MEANS ARE INVARIANT UNDER THE TURNS OF THE PLANE.** -/
theorem onList_turn (hs3 : 3 < s) (hs5 : s < 5) {l : List (ℂ × Patch)}
    (hl : (l.map Prod.fst).Nodup) (θ : ℝ) : onList H (l.map (turn θ)) = onList H l :=
  (hH.oneMirror_zero hs3).turn_of_two_mirrors (hH.oneMirror_eighth hs3) (by linarith)
    (by linarith) (fun _ _ ↦ rfl) (fun l _ ↦ hH.quarter l)
    (fun _ hl ↦ hH.continuous_turns (by linarith) hl) hl θ

end GenericFamily

/-! ## 5. From the means to the points -/

/-- Two bounded functions of the transverse coordinates with the same means over all patches are
    equal where both are continuous. -/
lemma eq_of_means_at {k : ℕ} {F F' : (Fin k → Tr) → ℝ} (hF : Measurable F) (hF' : Measurable F')
    {C : ℝ} (hC : ∀ y, |F y| ≤ C) (hC' : ∀ y, |F' y| ≤ C)
    (h : ∀ i : Fin k → Patch, ∫ y, F y ∂(Measure.pi fun j ↦ (i j).ν)
      = ∫ y, F' y ∂(Measure.pi fun j ↦ (i j).ν)) {y₀ : Fin k → Tr} (h0 : ContinuousAt F y₀)
    (h0' : ContinuousAt F' y₀) : F y₀ = F' y₀ := by
  by_contra hne
  obtain ⟨d, hd⟩ : ∃ d, d = F y₀ - F' y₀ := ⟨_, rfl⟩
  have hd0 : 0 < |d| := abs_pos.mpr (by rw [hd]; exact sub_ne_zero.mpr hne)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (h0.sub h0') (|d| / 2)
    (half_pos hd0)
  have hae : ∀ᵐ y ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν),
      ‖F y - F' y - d‖ ≤ |d| / 2 := by
    have h1 : ∀ᵐ y ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν),
        ∀ j, y j ∈ Metric.ball (y₀ j) ε := eventually_all.mpr fun j ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_mem_ballPatch (y₀ j) hε)
    filter_upwards [h1] with y hy
    have h2 : dist y y₀ < ε := (dist_pi_lt_iff hε).mpr hy
    have h3 : |F y - F' y - (F y₀ - F' y₀)| < |d| / 2 := hball h2
    rw [← hd] at h3
    exact h3.le
  have h1 := norm_integral_le_of_norm_le_const hae
  have iF : Integrable F (Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC)
  have iF' : Integrable F' (Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) :=
    Integrable.of_bound hF'.aestronglyMeasurable C (Eventually.of_forall hC')
  have h2 := h fun j ↦ ballPatch (y₀ j) hε
  have h3 : ∫ y, F y - F' y - d ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) = -d := by
    have h4 : ∫ y, F y - F' y - d ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν)
        = ∫ y, F y - F' y ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν)
          - ∫ _y, d ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) :=
      integral_sub (iF.sub iF') (integrable_const d)
    rw [h4, integral_sub iF iF', h2, sub_self, zero_sub, integral_const, probReal_univ, one_smul]
  rw [h3, norm_neg, Real.norm_eq_abs, probReal_univ, mul_one] at h1
  linarith

/-- The function that is one at the generic configurations and zero elsewhere is such a family. -/
theorem genericFamily_one (s : ℝ) : ∃ H : ∀ k, SpacetimeN k → ℝ,
    (∀ (k : ℕ) (x : SpacetimeN k), Generic x → H k x = 1) ∧
      GenericFamily H s 1 fun _ _ ↦ 1 := by
  classical
  obtain ⟨H, hon, hoff⟩ : ∃ H : ∀ k, SpacetimeN k → ℝ,
      (∀ (k : ℕ) (x : SpacetimeN k), Generic x → H k x = 1) ∧
        ∀ (k : ℕ) (x : SpacetimeN k), ¬Generic x → H k x = 0 :=
    ⟨fun _ x ↦ if Generic x then 1 else 0, fun _ _ h ↦ ite_eq_left h, fun _ _ h ↦ ite_eq_right h⟩
  have hnn : ∀ (k : ℕ) (x : SpacetimeN k), 0 ≤ H k x := fun k x ↦ by
    by_cases h : Generic x
    · rw [hon k x h]
      exact zero_le_one
    · rw [hoff k x h]
  have hms : ∀ (R : Spacetime4 → Spacetime4) (A : Set Spacetime4),
      MirrorSums H (fun _ _ ↦ 1) R A := by
    intro R A I S κ w δ c _ hG _ _
    have h1 : ∀ i ∈ S, ∑ j ∈ S, c i * c j - c i ^ 2
        ≤ ∑ j ∈ S, c i * c j * H (κ i + κ j) (Fin.append (fun l ↦ R (w i l)) (w j)) := by
      intro i hi
      rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S _ hi]
      have h2 : ∑ j ∈ S.erase i, c i * c j * H (κ i + κ j) (Fin.append (fun l ↦ R (w i l)) (w j))
          = ∑ j ∈ S.erase i, c i * c j := Finset.sum_congr rfl fun j hj ↦ by
        rw [hon _ _ (hG i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm),
          mul_one]
      rw [h2]
      have h3 := mul_nonneg (mul_self_nonneg (c i))
        (hnn (κ i + κ i) (Fin.append (fun l ↦ R (w i l)) (w i)))
      linarith [sq (c i)]
    have h4 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul_sum] at h4
    simp only [mul_one]
    linarith [mul_self_nonneg (∑ i ∈ S, c i)]
  refine ⟨H, hon, ?_⟩
  exact
    { cont := fun k x hx ↦ continuousAt_const.congr
        (hx.eventually.mono fun y hy ↦ (hon k y hy).symm)
      off := hoff
      zero := fun x ↦ hon 0 x fun i ↦ i.elim0
      add := fun k x v hx ↦ (hon k _ (hx.add v)).trans (hon k x hx).symm
      act := fun k g x hg hx ↦ (hon k _ (hx.act hg)).trans (hon k x hx).symm
      perm := fun k π x hx ↦ (hon k _ (hx.comp π.injective)).trans (hon k x hx).symm
      time := hms _ _
      exch := hms _ _
      nonneg := zero_le_one
      bound := fun k x hx ↦ by
        rw [one_pow, one_mul, hon k x hx, abs_one]
        have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k ↦ (1 : ℝ))
          (g := fun i ↦ 1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s))
          (fun _ _ ↦ zero_le_one) fun i _ ↦ le_add_of_nonneg_right
            (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        rwa [Finset.prod_const_one] at h }

namespace GenericFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} {D : ℕ → ℝ → ℝ} (hH : GenericFamily H s K₀ D)

include hH

/-- The turns at points over distinct places of the plane. -/
lemma turn_over (hs3 : 3 < s) (hs5 : s < 5) {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z)
    (y : Fin k → Tr) (θ : ℝ) (hg : Generic fun j ↦ pt (z j) (y j))
    (hg' : Generic fun j ↦ pt (Complex.exp (θ * Complex.I) * z j) (y j)) :
    H k (fun j ↦ pt (Complex.exp (θ * Complex.I) * z j) (y j)) = H k fun j ↦ pt (z j) (y j) := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_of_injective hz
  have hsep' : ∀ i j, i ≠ j → δ ≤ ‖Complex.exp (θ * Complex.I) * z i
      - Complex.exp (θ * Complex.I) * z j‖ := fun i j hij ↦ by
    rw [norm_turned]
    exact hsep i j hij
  have hc : ∀ z' : Fin k → ℂ, Generic (fun j ↦ pt (z' j) (y j)) →
      ContinuousAt (fun y : Fin k → Tr ↦ H k fun j ↦ pt (z' j) (y j)) y := fun z' h ↦ by
    have h1 : Continuous fun y : Fin k → Tr ↦ (fun j ↦ pt (z' j) (y j) : SpacetimeN k) :=
      continuous_pi fun j ↦ continuous_pt.comp
        ((continuous_const (y := z' j)).prodMk (continuous_apply j))
    exact (hH.cont k _ h).comp_of_eq h1.continuousAt rfl
  refine eq_of_means_at (F := fun y ↦ H k fun j ↦ pt (Complex.exp (θ * Complex.I) * z j) (y j))
    (F' := fun y ↦ H k fun j ↦ pt (z j) (y j)) (hH.measurable_transverse _)
    (hH.measurable_transverse z) (fun y ↦ hH.abs_le_cap hs0 hδ hsep' y)
    (fun y ↦ hH.abs_le_cap hs0 hδ hsep y) (fun i ↦ ?_)
    (hc (fun j ↦ Complex.exp (θ * Complex.I) * z j) hg') (hc z hg)
  have hl : ((List.ofFn fun j ↦ (z j, i j)).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr hz
  have h := hH.onList_turn hs3 hs5 hl θ
  rw [List.map_ofFn] at h
  have e1 := hH.onList_ofFn fun j ↦ (z j, i j)
  have e2 := hH.onList_ofFn (turn θ ∘ fun j ↦ (z j, i j))
  exact e2.symm.trans (h.trans e1)

/-- **THE TURNS OF THE PLANE OF THE TIME AND THE FIRST AXIS**: with `3 < s < 5` a function of a
    family with two mirrors off a null set takes the same value at a generic configuration over
    distinct places of the plane and at its turn by any angle, when the turned configuration is
    generic. -/
theorem turn_invariant (hs3 : 3 < s) (hs5 : s < 5) {k : ℕ} {x : SpacetimeN k} (θ : ℝ)
    (hx : Generic x) (hx' : Generic (rotPlane (0 : Fin 4) 1 θ x))
    (hp : Function.Injective fun j ↦ under (x j)) :
    H k (rotPlane (0 : Fin 4) 1 θ x) = H k x := by
  have e1 : (fun j ↦ pt (under (x j)) (across (x j))) = x := funext fun j ↦
    pt_under_across (x j)
  have e2 : (fun j ↦ pt (Complex.exp (θ * Complex.I) * under (x j)) (across (x j)))
      = rotPlane (0 : Fin 4) 1 θ x := funext fun j ↦ by
    rw [pt_turn, pt_under_across]
    rfl
  have h := hH.turn_over hs3 hs5 hp (fun j ↦ across (x j)) θ (by rw [e1]; exact hx)
    (by rw [e2]; exact hx')
  rwa [e1, e2] at h

end GenericFamily

end

end Aperanton.FamilyWithTwoMirrorsOffANullSet4D
