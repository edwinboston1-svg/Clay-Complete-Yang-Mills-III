/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D
import Aperanton.CentredQuantityOfTheLayerOfSU2AtATimeCouplingFromARaisedTimeCoupling4D

/-!
# The mean of a plaquette of SU(2) on a torus is at least its mean over one link

Namespace `Aperanton.PlaquetteMeanOfSU2AtLeastOneLink4D`.

## What it binds

SU(2) with the weight of Wilson `exp (κ tr)` at a coupling `κ ≥ 0`, every spin kept, on a torus
with the four sides `N`. `A` is a set of axes: the plaquettes with both directions in `A` carry the
weight over its mean, `wB κ`, all other plaquettes carry the weight `1` (`liveW κ A`). With `A` the
set of all axes this is the lattice gauge theory in four dimensions; with a side `1` and three axes
in `A` it is the theory of one slice.

## What it proves

1. `SpinSeries`, `spinSeries_wB`, `spinSeries_sub`: the weight over its mean, and the difference of
   two of them at couplings `κ ≤ κ'`, are uniform limits of sums of characters with coefficients
   that are not negative (every level `spinLevel m` rises with the coupling).
2. `exists_gram_near`, `pair_nonneg`, `posForm_stepKernel`: a time step with such weights on its
   links is a uniform limit of finite sums `∑ c_i F_i(V) F_i(W)`, `c_i ≥ 0`. So its form is not
   negative, and its integral against every kernel with a form that is not negative is not negative.
3. `chain_special_nonneg`: THE CLOSED CHAIN OF FOUR STEPS WITH ONE SPECIAL STEP. The three equal
   steps make a kernel with a form that is not negative, so the chain is not negative.
4. `special_nonneg`: on a torus whose side along the first direction of a plaquette is `4`, the
   integral with `wB κ' - wB κ` at this plaquette, `κ ≤ κ'`, and the live weights at all others is
   not negative.
5. `plaquette_mean_ge`: THE MEAN OF ONE PLAQUETTE. `2 spinLevel 1 κ` times the partition function is
   at most the integral of `tr U_p` times the weights: the mean of the trace on a plaquette of the
   torus is at least its mean over one link.

## The proof of the last step

With `κ' = κ + δ` the statement 4 reads `Z tiltZ κ' / tiltZ κ ≤ ∫ exp (δ tr U_p) ∏ w`. The left side
is at least `Z (1 + 2 spinLevel 1 κ δ)` and the right side is at most
`Z (1 + 4 δ²) + δ ∫ tr U_p ∏ w`. Divide by `δ` and let `δ` go to zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.SliceInsertionTrace4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D
open Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltN tiltZ_pos)
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_eq)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.SpinExpansionOfTheCutLayerOfSU2
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D (cutCoef_nonneg)
open Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D (spinLevel_mono)

namespace Aperanton.PlaquetteMeanOfSU2AtLeastOneLink4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Part 1. Series of characters with coefficients that are not negative -/

section Series

/-- A continuous function on SU(2) that is the uniform limit of the partial sums of characters with
the coefficients `a m ≥ 0`. -/
structure SpinSeries (f : SU2Group → ℝ) (a : ℕ → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ m, 0 ≤ a m
  lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ u,
    |∑ m ∈ Finset.range (K + 1), a m * spinChar m u - f u| ≤ ε

/-- The coefficients of the constant function `1`. -/
def unitCoef (m : ℕ) : ℝ := if m = 0 then 1 else 0

lemma spinSeries_one : SpinSeries (fun _ ↦ 1) unitCoef := by
  refine ⟨continuous_const, fun m ↦ ?_, fun ε hε ↦ Eventually.of_forall fun K u ↦ ?_⟩
  · unfold unitCoef
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · have h : ∑ m ∈ Finset.range (K + 1), unitCoef m * spinChar m u = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [spinChar_zero, mul_one]
        exact ite_eq_left rfl
      · intro m _ hm
        rw [show unitCoef m = 0 from ite_eq_right hm, zero_mul]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h0
    rw [h, sub_self, abs_zero]
    exact hε.le

/-- The weight of Wilson over its mean. -/
def wB (κ : ℝ) (u : SU2Group) : ℝ := Real.exp (κ * χ u) / tiltZ χ κ

lemma continuous_wB (κ : ℝ) : Continuous (wB κ) :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))).div_const _

lemma wB_pos (κ : ℝ) (u : SU2Group) : 0 < wB κ u :=
  div_pos (Real.exp_pos _) (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ)

lemma wB_inv (κ : ℝ) (u : SU2Group) : wB κ u⁻¹ = wB κ u := by
  unfold wB
  rw [charPlaq_inv SU2Group su2FundRep]

lemma wB_conj (κ : ℝ) (a u : SU2Group) : wB κ (a * u * a⁻¹) = wB κ u := by
  unfold wB
  rw [charPlaq_conj SU2Group su2FundRep]

lemma spinSeries_wB {κ : ℝ} (hκ : 0 ≤ κ) : SpinSeries (wB κ) fun m ↦ cutCoef m κ := by
  refine ⟨continuous_wB κ, fun m ↦ cutCoef_nonneg m hκ, fun ε hε ↦ ?_⟩
  have h : Tendsto (fun K : ℕ ↦ cutErr (K + 1) κ) atTop (𝓝 0) :=
    (tendsto_cutErr κ).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually (eventually_le_nhds hε), eventually_cut κ] with K h1 h2 u
  have e : ∑ m ∈ Finset.range (K + 1), cutCoef m κ * spinChar m u = cutW K κ u :=
    (Fin.sum_univ_eq_sum_range (fun m ↦ cutCoef m κ * spinChar m u) (K + 1)).symm
  rw [e]
  exact (abs_cutW_sub_le h2 u).trans h1

/-- The weight at a raised coupling less the weight has coefficients that are not negative. -/
lemma spinSeries_sub {κ κ' : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ κ') :
    SpinSeries (fun u ↦ wB κ' u - wB κ u) fun m ↦ cutCoef m κ' - cutCoef m κ := by
  refine ⟨(continuous_wB κ').sub (continuous_wB κ), fun m ↦ ?_, fun ε hε ↦ ?_⟩
  · have h0 : 0 ≤ (m : ℝ) + 1 := by positivity
    have h1 : cutCoef m κ ≤ cutCoef m κ' := by
      unfold cutCoef
      exact mul_le_mul_of_nonneg_left (spinLevel_mono m hκ h) h0
    exact sub_nonneg.mpr h1
  · filter_upwards [(spinSeries_wB (hκ.trans h)).lim (ε / 2) (half_pos hε),
      (spinSeries_wB hκ).lim (ε / 2) (half_pos hε)] with K h1 h2 u
    have e : ∑ m ∈ Finset.range (K + 1), (cutCoef m κ' - cutCoef m κ) * spinChar m u -
        (wB κ' u - wB κ u) =
        (∑ m ∈ Finset.range (K + 1), cutCoef m κ' * spinChar m u - wB κ' u) -
          (∑ m ∈ Finset.range (K + 1), cutCoef m κ * spinChar m u - wB κ u) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    have a1 := abs_le.mp (h1 u)
    have a2 := abs_le.mp (h2 u)
    exact abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

end Series

/-! ## Part 2. Kernels with a form that is not negative -/

section Kernels

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The form of a kernel is not negative. -/
def PosForm (P : X → X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, Continuous ψ → 0 ≤ ∫ x, ψ x * ∫ y, P x y * ψ y ∂μ ∂μ

/-- The exchange of the two integrals of a continuous function of two points. -/
lemma integral_swap_cont {F : X → X → ℝ} (hF : Continuous fun p : X × X ↦ F p.1 p.2) :
    ∫ x, ∫ y, F x y ∂μ ∂μ = ∫ y, ∫ x, F x y ∂μ ∂μ :=
  integral_integral_swap (f := F) (integrable_cont (F := Function.uncurry F) hF)

/-- The product of one function at the two points has a form that is not negative. -/
lemma posForm_mul (φ : X → ℝ) : PosForm μ fun x y ↦ φ x * φ y := by
  intro ψ _
  have e1 : ∀ x, ψ x * ∫ y, φ x * φ y * ψ y ∂μ = φ x * ψ x * ∫ y, φ y * ψ y ∂μ := fun x ↦ by
    have e0 : ∫ y, φ x * φ y * ψ y ∂μ = φ x * ∫ y, φ y * ψ y ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    rw [e0]
    ring
  have e2 : ∫ x, ψ x * ∫ y, φ x * φ y * ψ y ∂μ ∂μ =
      (∫ x, φ x * ψ x ∂μ) * ∫ y, φ y * ψ y ∂μ := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall e1)
  exact (mul_self_nonneg (∫ x, φ x * ψ x ∂μ)).trans_eq e2.symm

variable {k c : X → X → ℝ} {D : X → ℝ}

/-- The form of a kernel at two functions, read from the other side. -/
lemma form_swap (hk : Continuous fun p : X × X ↦ k p.1 p.2) {φ u : X → ℝ} (hφ : Continuous φ)
    (hu : Continuous u) :
    ∫ x, φ x * ∫ y, k x y * u y ∂μ ∂μ = ∫ y, u y * ∫ x, k x y * φ x ∂μ ∂μ := by
  have e1 : ∀ x, φ x * ∫ y, k x y * u y ∂μ = ∫ y, φ x * (k x y * u y) ∂μ := fun x ↦
    (integral_const_mul _ _).symm
  have e2 : ∀ y, ∫ x, φ x * (k x y * u y) ∂μ = u y * ∫ x, k x y * φ x ∂μ := fun y ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change φ x * (k x y * u y) = u y * (k x y * φ x)
    ring
  have hF : Continuous fun p : X × X ↦ φ p.1 * (k p.1 p.2 * u p.2) :=
    (hφ.comp continuous_fst).mul (hk.mul (hu.comp continuous_snd))
  calc ∫ x, φ x * ∫ y, k x y * u y ∂μ ∂μ
      = ∫ x, ∫ y, φ x * (k x y * u y) ∂μ ∂μ := integral_congr_ae (Eventually.of_forall e1)
    _ = ∫ y, ∫ x, φ x * (k x y * u y) ∂μ ∂μ :=
        integral_swap_cont μ (F := fun x y ↦ φ x * (k x y * u y)) hF
    _ = ∫ y, u y * ∫ x, k x y * φ x ∂μ ∂μ := integral_congr_ae (Eventually.of_forall e2)

/-- The kernel of several steps applied to a function. -/
lemma apply_pathK_succ (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D) (n : ℕ)
    {ψ : X → ℝ} (hψ : Continuous ψ) (x : X) :
    ∫ z, pathK μ k D (n + 1) x z * ψ z ∂μ =
      ∫ y, k x y * D y * ∫ z, pathK μ k D n y z * ψ z ∂μ ∂μ := by
  have hp := continuous_pathK μ hk hD n
  have hkx : Continuous fun y ↦ k x y :=
    hk.comp ((continuous_const : Continuous fun _ : X ↦ x).prodMk continuous_id)
  have hF : Continuous fun p : X × X ↦ k x p.2 * D p.2 * pathK μ k D n p.2 p.1 * ψ p.1 :=
    (((hkx.comp continuous_snd).mul (hD.comp continuous_snd)).mul
      (hp.comp (continuous_snd.prodMk continuous_fst))).mul (hψ.comp continuous_fst)
  calc ∫ z, pathK μ k D (n + 1) x z * ψ z ∂μ
      = ∫ z, ∫ y, k x y * D y * pathK μ k D n y z * ψ z ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        change (∫ y, k x y * D y * pathK μ k D n y z ∂μ) * ψ z =
          ∫ y, k x y * D y * pathK μ k D n y z * ψ z ∂μ
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ z, k x y * D y * pathK μ k D n y z * ψ z ∂μ ∂μ :=
        integral_swap_cont μ (F := fun z y ↦ k x y * D y * pathK μ k D n y z * ψ z) hF
    _ = ∫ y, k x y * D y * ∫ z, pathK μ k D n y z * ψ z ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        change ∫ z, k x y * D y * pathK μ k D n y z * ψ z ∂μ =
          k x y * D y * ∫ z, pathK μ k D n y z * ψ z ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ mul_assoc _ _ _)

/-- **Three equal steps between two densities have a form that is not negative.** -/
theorem posForm_sandwich (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (hs : ∀ x y, k x y = k y x) (hp : PosForm μ k) (hD : Continuous D) :
    PosForm μ fun x y ↦ D x * pathK μ k D 2 x y * D y := by
  intro ψ hψ
  have hφ : Continuous fun x ↦ D x * ψ x := hD.mul hψ
  obtain ⟨h, hh⟩ : ∃ h : X → ℝ, ∀ y, h y = ∫ z, k y z * (D z * ψ z) ∂μ := ⟨_, fun _ ↦ rfl⟩
  have hhc : Continuous h := by
    rw [show h = fun y ↦ ∫ z, k y z * (D z * ψ z) ∂μ from funext hh]
    exact continuous_integral_compact μ (fun y z ↦ k y z * (D z * ψ z))
      (hk.mul (hφ.comp continuous_snd))
  have hu : Continuous fun y ↦ D y * h y := hD.mul hhc
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, ∀ y, g y = ∫ w, k y w * (D w * h w) ∂μ := ⟨_, fun _ ↦ rfl⟩
  have hgc : Continuous g := by
    rw [show g = fun y ↦ ∫ w, k y w * (D w * h w) ∂μ from funext hg]
    exact continuous_integral_compact μ (fun y w ↦ k y w * (D w * h w))
      (hk.mul (hu.comp continuous_snd))
  have hw : Continuous fun y ↦ D y * g y := hD.mul hgc
  -- one step, then two steps, then three steps applied to `D ψ`
  have a1 : ∀ y, ∫ z, pathK μ k D 1 y z * (D z * ψ z) ∂μ = g y := fun y ↦ by
    have b1 : ∫ z, pathK μ k D 1 y z * (D z * ψ z) ∂μ =
        ∫ w, k y w * D w * ∫ z, k w z * (D z * ψ z) ∂μ ∂μ := apply_pathK_succ μ hk hD 0 hφ y
    rw [b1, hg y]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    change k y w * D w * ∫ z, k w z * (D z * ψ z) ∂μ = k y w * (D w * h w)
    rw [hh w, mul_assoc]
  have a2 : ∀ x, ∫ z, pathK μ k D 2 x z * (D z * ψ z) ∂μ = ∫ y, k x y * (D y * g y) ∂μ :=
      fun x ↦ by
    have b1 : ∫ z, pathK μ k D 2 x z * (D z * ψ z) ∂μ =
        ∫ y, k x y * D y * ∫ z, pathK μ k D 1 y z * (D z * ψ z) ∂μ ∂μ :=
      apply_pathK_succ μ hk hD 1 hφ x
    rw [b1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change k x y * D y * ∫ z, pathK μ k D 1 y z * (D z * ψ z) ∂μ = k x y * (D y * g y)
    rw [a1 y, mul_assoc]
  have s1 : ∀ x, ψ x * ∫ w, D x * pathK μ k D 2 x w * D w * ψ w ∂μ =
      D x * ψ x * ∫ y, k x y * (D y * g y) ∂μ := fun x ↦ by
    have b1 : ∫ w, D x * pathK μ k D 2 x w * D w * ψ w ∂μ =
        D x * ∫ w, pathK μ k D 2 x w * (D w * ψ w) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      change D x * pathK μ k D 2 x w * D w * ψ w = D x * (pathK μ k D 2 x w * (D w * ψ w))
      ring
    rw [b1, a2 x]
    ring
  have s2 : ∀ y, D y * g y * ∫ x, k x y * (D x * ψ x) ∂μ =
      D y * h y * ∫ w, k y w * (D w * h w) ∂μ := fun y ↦ by
    have b1 : ∫ x, k x y * (D x * ψ x) ∂μ = h y := by
      rw [hh y]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change k x y * (D x * ψ x) = k y x * (D x * ψ x)
      rw [hs x y]
    rw [b1, ← hg y]
    ring
  have e : ∫ x, ψ x * ∫ w, D x * pathK μ k D 2 x w * D w * ψ w ∂μ ∂μ =
      ∫ y, D y * h y * ∫ w, k y w * (D w * h w) ∂μ ∂μ :=
    calc ∫ x, ψ x * ∫ w, D x * pathK μ k D 2 x w * D w * ψ w ∂μ ∂μ
        = ∫ x, D x * ψ x * ∫ y, k x y * (D y * g y) ∂μ ∂μ :=
          integral_congr_ae (Eventually.of_forall s1)
      _ = ∫ y, D y * g y * ∫ x, k x y * (D x * ψ x) ∂μ ∂μ := form_swap μ hk hφ hw
      _ = ∫ y, D y * h y * ∫ w, k y w * (D w * h w) ∂μ ∂μ :=
          integral_congr_ae (Eventually.of_forall s2)
  exact (hp _ hu).trans_eq e.symm

/-- Several steps before a kernel `c`. -/
lemma iterate_stepBefore_eq (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D)
    (hc : Continuous fun p : X × X ↦ c p.1 p.2) (n : ℕ) (x z : X) :
    (stepBefore μ k D)^[n + 1] c x z = ∫ y, pathK μ k D n x y * (D y * c y z) ∂μ := by
  have hcz : Continuous fun y ↦ D y * c y z := hD.mul
    (hc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : X ↦ z)))
  induction n generalizing x with
  | zero =>
    change ∫ y, k x y * D y * c y z ∂μ = ∫ y, k x y * (D y * c y z) ∂μ
    exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
  | succ n ih =>
    have h1 : ∫ y, pathK μ k D (n + 1) x y * (D y * c y z) ∂μ =
        ∫ y, k x y * D y * ∫ w, pathK μ k D n y w * (D w * c w z) ∂μ ∂μ :=
      apply_pathK_succ μ hk hD n hcz x
    rw [Function.iterate_succ_apply', h1]
    change ∫ y, k x y * D y * (stepBefore μ k D)^[n + 1] c y z ∂μ = _
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change k x y * D y * (stepBefore μ k D)^[n + 1] c y z =
      k x y * D y * ∫ w, pathK μ k D n y w * (D w * c w z) ∂μ
    rw [ih y]

/-- **The integral over a closed chain with a special step that leaves the time `t₀`.** -/
theorem integral_cycle_special (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (hc : Continuous fun p : X × X ↦ c p.1 p.2) (hD : Continuous D) (n : ℕ)
    (t₀ : ZMod (n + 1)) :
    ∫ S : ZMod (n + 1) → X, ∏ t : ZMod (n + 1),
        (D (S t) * (if t = t₀ then c else k) (S t) (S (t + 1)))
        ∂(Measure.pi fun _ : ZMod (n + 1) ↦ μ) =
      ∫ x, D x * (stepBefore μ k D)^[n] c x x ∂μ := by
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) ≃ ZMod (n + 1), ∀ i, e i = fromOne n i + t₀ :=
    ⟨(fromOne n).trans (Equiv.addRight t₀), fun _ ↦ rfl⟩
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) e)
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) (Measure.pi fun _ : ZMod (n + 1) ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : ZMod (n + 1) ↦ μ) e
  have hS : ∀ (S : Fin (n + 1) → X) (i : Fin (n + 1)),
      MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) e S (e i) = S i :=
    fun S i ↦ Equiv.piCongrLeft_apply_apply (fun _ : ZMod (n + 1) ↦ X) e S i
  rw [← integral_chain_fin μ hk hD n c hc, ← hmp.integral_comp' (fun S : ZMod (n + 1) → X ↦
    ∏ t : ZMod (n + 1), (D (S t) * (if t = t₀ then c else k) (S t) (S (t + 1))))]
  refine integral_congr_ae (Eventually.of_forall fun S ↦ ?_)
  change ∏ t : ZMod (n + 1),
      (D (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) e S t) *
        (if t = t₀ then c else k) (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) e S t)
          (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) e S (t + 1))) =
    (∏ i : Fin n, D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
      (D (S (Fin.last n)) * c (S (Fin.last n)) (S 0))
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : e i.castSucc ≠ t₀ := by
      rw [he i.castSucc]
      intro h
      exact fromOne_castSucc_ne n i (add_eq_right.mp h)
    have h2 : e i.castSucc + 1 = e i.succ := by
      rw [he i.castSucc, he i.succ, ← fromOne_castSucc_add n i]
      ring
    rw [ite_eq_right h1, h2, hS, hS]
  · have h1 : e (Fin.last n) = t₀ := by rw [he, fromOne_last, zero_add]
    have h2 : e (Fin.last n) + 1 = e 0 := by
      rw [he (Fin.last n), he 0, ← fromOne_last_add n]
      ring
    rw [h2, hS, hS, ite_eq_left h1]

end Kernels

/-! ## Part 3. A step with such weights is near a finite sum of squares -/

section Gram

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

lemma exists_pow_sub_le (B : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (B + η) ^ n - B ^ n ≤ ε := by
  have hc : Continuous fun η : ℝ ↦ (B + η) ^ n - B ^ n :=
    ((continuous_const.add continuous_id).pow n).sub continuous_const
  have ht : Tendsto (fun η : ℝ ↦ (B + η) ^ n - B ^ n) (𝓝 0) (𝓝 0) := by
    have h := hc.tendsto 0
    beta_reduce at h
    rwa [add_zero, sub_self] at h
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (B + η) ^ n - B ^ n ≤ ε :=
    (ht.eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h2⟩

/-- Two continuous functions on a compact space with a probability measure that are nowhere further
apart than `ε` have integrals that are not further apart than `ε`. -/
lemma abs_integral_sub_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → ℝ}
    (hF : Continuous F) (hG : Continuous G) {ε : ℝ} (h : ∀ y, |F y - G y| ≤ ε) :
    |∫ y, F y ∂ν - ∫ y, G y ∂ν| ≤ ε := by
  rw [← integral_sub (integrable_cont hF) (integrable_cont hG)]
  have h1 : ∀ y, ‖F y - G y‖ ≤ ε := fun y ↦ by
    rw [Real.norm_eq_abs]
    exact h y
  have h2 := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall h1)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
  exact h2

/-- **A kernel near to finite sums of products `φ i x * φ i y` with coefficients that are not
negative, against a kernel with a form that is not negative.** -/
theorem pair_nonneg_of_near {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {P k : X → X → ℝ} (hPc : Continuous fun p : X × X ↦ P p.1 p.2)
    (hP : PosForm μ P) (hkc : Continuous fun p : X × X ↦ k p.1 p.2)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (φ : ι → X → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, Continuous (φ i)) ∧
        ∀ x y, |∑ i, c i * (φ i x * φ i y) - k x y| ≤ ε) :
    0 ≤ ∫ x, ∫ y, P x y * k x y ∂μ ∂μ := by
  have hfix : ∀ x : X, Continuous fun y : X ↦ (x, y) := fun x ↦
    (continuous_const : Continuous fun _ : X ↦ x).prodMk continuous_id
  have hPx : ∀ x, Continuous fun y ↦ P x y := fun x ↦ hPc.comp (hfix x)
  have hkx : ∀ x, Continuous fun y ↦ k x y := fun x ↦ hkc.comp (hfix x)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hPc.continuousOn
  have hC' : ∀ x y, |P x y| ≤ |C| := fun x y ↦
    (hC (x, y) (Set.mem_univ _)).trans (le_abs_self C)
  have hC1 : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ι, hι, c, φ, hc0, hφ, hN⟩ := hnear (ε / (|C| + 1)) (div_pos hε hC1)
  have hSc : Continuous fun p : X × X ↦ ∑ i, c i * (φ i p.1 * φ i p.2) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (((hφ i).comp continuous_fst).mul ((hφ i).comp continuous_snd))
  have hSx : ∀ x, Continuous fun y ↦ ∑ i, c i * (φ i x * φ i y) := fun x ↦ hSc.comp (hfix x)
  -- the finite sum
  have hS : 0 ≤ ∫ x, ∫ y, P x y * ∑ i, c i * (φ i x * φ i y) ∂μ ∂μ := by
    have hg : ∀ i, Continuous fun x ↦ ∫ y, P x y * φ i y ∂μ := fun i ↦
      continuous_integral_compact μ (fun x y ↦ P x y * φ i y)
        (hPc.mul ((hφ i).comp continuous_snd))
    have e1 : ∀ x, ∫ y, P x y * ∑ i, c i * (φ i x * φ i y) ∂μ =
        ∑ i, c i * (φ i x * ∫ y, P x y * φ i y ∂μ) := fun x ↦ by
      have e0 : ∀ y, P x y * ∑ i, c i * (φ i x * φ i y) =
          ∑ i, c i * φ i x * (P x y * φ i y) := fun y ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hi : ∀ i ∈ (Finset.univ : Finset ι),
          Integrable (fun y ↦ c i * φ i x * (P x y * φ i y)) μ := fun i _ ↦
        integrable_cont (continuous_const.mul ((hPx x).mul (hφ i)))
      refine (integral_congr_ae (Eventually.of_forall e0)).trans ?_
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_assoc]
    have hi : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun x ↦ c i * (φ i x * ∫ y, P x y * φ i y ∂μ)) μ := fun i _ ↦
      integrable_cont (continuous_const.mul ((hφ i).mul (hg i)))
    have e2 : ∫ x, ∫ y, P x y * ∑ i, c i * (φ i x * φ i y) ∂μ ∂μ =
        ∫ x, ∑ i, c i * (φ i x * ∫ y, P x y * φ i y ∂μ) ∂μ :=
      integral_congr_ae (Eventually.of_forall e1)
    rw [e2, integral_finsetSum _ hi]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [integral_const_mul]
    exact mul_nonneg (hc0 i) (hP _ (hφ i))
  -- the distance
  have hd : |∫ x, ∫ y, P x y * ∑ i, c i * (φ i x * φ i y) ∂μ ∂μ -
      ∫ x, ∫ y, P x y * k x y ∂μ ∂μ| ≤ ε := by
    refine abs_integral_sub_le (ν := μ)
      (continuous_integral_compact μ (fun x y ↦ P x y * ∑ i, c i * (φ i x * φ i y))
        (hPc.mul hSc))
      (continuous_integral_compact μ (fun x y ↦ P x y * k x y) (hPc.mul hkc)) fun x ↦ ?_
    refine abs_integral_sub_le (ν := μ) ((hPx x).mul (hSx x)) ((hPx x).mul (hkx x)) fun y ↦ ?_
    change |P x y * ∑ i, c i * (φ i x * φ i y) - P x y * k x y| ≤ ε
    rw [← mul_sub, abs_mul]
    calc |P x y| * |∑ i, c i * (φ i x * φ i y) - k x y|
        ≤ (|C| + 1) * (ε / (|C| + 1)) :=
          mul_le_mul ((hC' x y).trans (by linarith)) (hN x y) (abs_nonneg _) hC1.le
      _ = ε := mul_div_cancel₀ ε hC1.ne'
  have h1 := (abs_le.mp hd).2
  linarith

/-- The coefficient of an index of the expansion over the spins of the links. -/
def idxCoef (a : Link3D M → ℕ → ℝ) {N : ℕ} (i : Idx M N) : ℝ := ∏ e : Link3D M, a e (i.1 e)

/-- The step with the partial sums of the series on its links is a finite sum of products of
functions of one slice. -/
lemma integral_prod_series_eq (a : Link3D M → ℕ → ℝ) (N : ℕ) (V W : Link3D M → SU2Group) :
    ∫ τ, ∏ e : Link3D M,
        (∑ m ∈ Finset.range (N + 1), a e m * spinChar m (linkArg τ V W e))
        ∂(siteHaar3D SU2Group M) =
      ∑ i : Idx M N, idxCoef a i * (ft i V * ft i W) := by
  have e1 : ∀ τ : Site3D M → SU2Group,
      ∏ e : Link3D M, (∑ m ∈ Finset.range (N + 1), a e m * spinChar m (linkArg τ V W e)) =
        ∑ J : Link3D M → Fin (N + 1), (∏ e : Link3D M, a e (J e)) *
          ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) := fun τ ↦ by
    have e0 : ∀ e : Link3D M,
        ∑ m ∈ Finset.range (N + 1), a e m * spinChar m (linkArg τ V W e) =
          ∑ m : Fin (N + 1), a e m * spinChar m (linkArg τ V W e) := fun e ↦
      (Fin.sum_univ_eq_sum_range (fun m ↦ a e m * spinChar m (linkArg τ V W e)) (N + 1)).symm
    rw [Finset.prod_congr rfl fun e _ ↦ e0 e, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  have hint : ∀ J : Link3D M → Fin (N + 1),
      Integrable (fun τ : Site3D M → SU2Group ↦ (∏ e : Link3D M, a e (J e)) *
        ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)) (siteHaar3D SU2Group M) :=
    fun J ↦ integrable_cont (continuous_const.mul (continuous_finsetProd _ fun e _ ↦
      (continuous_spinChar _).comp (continuous_linkArg_gauge V W e)))
  simp only [e1]
  rw [integral_finsetSum _ fun J _ ↦ hint J, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul, integral_prod_spinChar_eq_sum (fun e ↦ (J e : ℕ)) V W, Finset.mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have c1 : idxCoef a (⟨J, p, true⟩ : Idx M N) = ∏ e : Link3D M, a e (J e) := rfl
  have c2 : idxCoef a (⟨J, p, false⟩ : Idx M N) = ∏ e : Link3D M, a e (J e) := rfl
  rw [Fintype.sum_bool, c1, c2, ft_mk_true, ft_mk_true, ft_mk_false, ft_mk_false]
  ring

variable {f : Link3D M → SU2Group → ℝ} {a : Link3D M → ℕ → ℝ}

/-- **A step whose weights are series of characters with coefficients that are not negative is near
a finite sum of products `F i V * F i W` with coefficients that are not negative.** -/
theorem exists_gram_near (h : ∀ e, SpinSeries (f e) (a e)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ V W : Link3D M → SU2Group,
      |∑ i : Idx M N, idxCoef a i * (ft i V * ft i W) - stepKernel SU2Group f V W| ≤ ε := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ e u, |f e u| ≤ B := by
    have h1 : ∀ e, ∃ C : ℝ, ∀ u, |f e u| ≤ C := fun e ↦ by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (h e).cont.continuousOn
      exact ⟨C, fun u ↦ hC u (Set.mem_univ u)⟩
    choose C hC using h1
    refine ⟨∑ e, |C e|, Finset.sum_nonneg fun e _ ↦ abs_nonneg _, fun e u ↦ ?_⟩
    exact ((hC e u).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun e ↦ |C e|) (fun e _ ↦ abs_nonneg _) (Finset.mem_univ e))
  obtain ⟨η, hη0, hη⟩ := exists_pow_sub_le B (Finset.univ : Finset (Link3D M)).card hε
  have h2 : ∀ᶠ N : ℕ in atTop, ∀ e, ∀ u,
      |∑ m ∈ Finset.range (N + 1), a e m * spinChar m u - f e u| ≤ η :=
    eventually_all.mpr fun e ↦ (h e).lim η hη0
  obtain ⟨N, hN⟩ := h2.exists
  refine ⟨N, fun V W ↦ ?_⟩
  have c1 : Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M, (∑ m ∈ Finset.range (N + 1), a e m * spinChar m (linkArg τ V W e)) :=
    continuous_finsetProd _ fun e _ ↦ continuous_finsetSum _ fun m _ ↦
      continuous_const.mul ((continuous_spinChar m).comp (continuous_linkArg_gauge V W e))
  have c2 : Continuous fun τ : Site3D M → SU2Group ↦ ∏ e : Link3D M, f e (linkArg τ V W e) :=
    continuous_finsetProd _ fun e _ ↦ (h e).cont.comp (continuous_linkArg_gauge V W e)
  have hp : ∀ τ : Site3D M → SU2Group,
      |∏ e : Link3D M, (∑ m ∈ Finset.range (N + 1), a e m * spinChar m (linkArg τ V W e)) -
        ∏ e : Link3D M, f e (linkArg τ V W e)| ≤ ε := fun τ ↦
    (abs_prod_sub_prod_le Finset.univ
      (fun e ↦ ∑ m ∈ Finset.range (N + 1), a e m * spinChar m (linkArg τ V W e))
      (fun e ↦ f e (linkArg τ V W e)) hB0 hη0.le (fun e _ ↦ hB e _) fun e _ ↦ hN e _).trans hη
  rw [← integral_prod_series_eq a N V W]
  exact abs_integral_sub_le (ν := siteHaar3D SU2Group M) c1 c2 hp

/-- **The integral of a step with such weights against a kernel with a form that is not
negative.** -/
theorem pair_nonneg {P : (Link3D M → SU2Group) → (Link3D M → SU2Group) → ℝ}
    (hPc : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦ P p.1 p.2)
    (hP : PosForm (sliceHaar3D SU2Group M) P) (h : ∀ e, SpinSeries (f e) (a e)) :
    0 ≤ ∫ V, ∫ W, P V W * stepKernel SU2Group f V W
      ∂(sliceHaar3D SU2Group M) ∂(sliceHaar3D SU2Group M) := by
  refine pair_nonneg_of_near (sliceHaar3D SU2Group M) hPc hP
    (continuous_stepKernel (M := M) fun e ↦ (h e).cont) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_gram_near h hε
  exact ⟨Idx M N, inferInstance, idxCoef a, fun i ↦ ft i,
    fun i ↦ Finset.prod_nonneg fun e _ ↦ (h e).nonneg _, fun i ↦ continuous_ft i, hN⟩

/-- **The form of a step with such weights is not negative.** -/
theorem posForm_stepKernel (h : ∀ e, SpinSeries (f e) (a e)) :
    PosForm (sliceHaar3D SU2Group M) (stepKernel SU2Group f) := by
  intro ψ hψ
  have h1 := pair_nonneg (f := f) (a := a)
    (P := fun V W : Link3D M → SU2Group ↦ ψ V * ψ W)
    ((hψ.comp continuous_fst).mul (hψ.comp continuous_snd))
    (posForm_mul (sliceHaar3D SU2Group M) ψ) h
  refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun V ↦ ?_))
  change ∫ W, ψ V * ψ W * stepKernel SU2Group f V W ∂(sliceHaar3D SU2Group M) =
    ψ V * ∫ W, stepKernel SU2Group f V W * ψ W ∂(sliceHaar3D SU2Group M)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
  change ψ V * ψ W * stepKernel SU2Group f V W = ψ V * (stepKernel SU2Group f V W * ψ W)
  ring

/-- **The closed chain of four steps with one special step is not negative**, if the three equal
steps are symmetric with a form that is not negative and the special step has weights that are
series of characters with coefficients that are not negative. -/
theorem chain_special_nonneg {k : (Link3D M → SU2Group) → (Link3D M → SU2Group) → ℝ}
    {D : (Link3D M → SU2Group) → ℝ}
    (hk : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦ k p.1 p.2)
    (hs : ∀ V W, k V W = k W V) (hp : PosForm (sliceHaar3D SU2Group M) k) (hD : Continuous D)
    (h : ∀ e, SpinSeries (f e) (a e)) :
    0 ≤ ∫ V, D V * (stepBefore (sliceHaar3D SU2Group M) k D)^[2 + 1] (stepKernel SU2Group f) V V
      ∂(sliceHaar3D SU2Group M) := by
  have hc := continuous_stepKernel (M := M) fun e ↦ (h e).cont
  have hP := continuous_pathK (sliceHaar3D SU2Group M) hk hD 2
  have hQc : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      D p.1 * pathK (sliceHaar3D SU2Group M) k D 2 p.1 p.2 * D p.2 :=
    ((hD.comp continuous_fst).mul hP).mul (hD.comp continuous_snd)
  have hF : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      D p.2 * pathK (sliceHaar3D SU2Group M) k D 2 p.2 p.1 * D p.1 *
        stepKernel SU2Group f p.2 p.1 := (hQc.mul hc).comp continuous_swap
  have h1 := pair_nonneg (f := f) (a := a)
    (P := fun V W ↦ D V * pathK (sliceHaar3D SU2Group M) k D 2 V W * D W) hQc
    (posForm_sandwich (sliceHaar3D SU2Group M) hk hs hp hD) h
  have e : ∫ V, D V * (stepBefore (sliceHaar3D SU2Group M) k D)^[2 + 1]
        (stepKernel SU2Group f) V V ∂(sliceHaar3D SU2Group M) =
      ∫ V, ∫ W, D V * pathK (sliceHaar3D SU2Group M) k D 2 V W * D W *
        stepKernel SU2Group f V W ∂(sliceHaar3D SU2Group M) ∂(sliceHaar3D SU2Group M) :=
    calc ∫ V, D V * (stepBefore (sliceHaar3D SU2Group M) k D)^[2 + 1]
          (stepKernel SU2Group f) V V ∂(sliceHaar3D SU2Group M)
        = ∫ V, ∫ W, D W * pathK (sliceHaar3D SU2Group M) k D 2 W V * D V *
            stepKernel SU2Group f W V ∂(sliceHaar3D SU2Group M) ∂(sliceHaar3D SU2Group M) := by
          refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
          change D V * (stepBefore (sliceHaar3D SU2Group M) k D)^[2 + 1]
              (stepKernel SU2Group f) V V =
            ∫ W, D W * pathK (sliceHaar3D SU2Group M) k D 2 W V * D V *
              stepKernel SU2Group f W V ∂(sliceHaar3D SU2Group M)
          rw [iterate_stepBefore_eq (sliceHaar3D SU2Group M) hk hD hc 2 V V,
            ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
          change D V * (pathK (sliceHaar3D SU2Group M) k D 2 V W *
              (D W * stepKernel SU2Group f W V)) =
            D W * pathK (sliceHaar3D SU2Group M) k D 2 W V * D V * stepKernel SU2Group f W V
          rw [pathK_symm (sliceHaar3D SU2Group M) hk hD hs 2 V W]
          ring
      _ = ∫ W, ∫ V, D W * pathK (sliceHaar3D SU2Group M) k D 2 W V * D V *
            stepKernel SU2Group f W V ∂(sliceHaar3D SU2Group M) ∂(sliceHaar3D SU2Group M) :=
          integral_swap_cont (sliceHaar3D SU2Group M)
            (F := fun V W ↦ D W * pathK (sliceHaar3D SU2Group M) k D 2 W V * D V *
              stepKernel SU2Group f W V) hF
  rw [e]
  exact h1

end Gram

/-! ## Part 4. The torus in the variables of the slices, with weights that depend on the time -/

section Slices

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The integral of the plaquette weights in the variables of the slices**: the weights of the
plaquettes with a time side depend on the time. -/
theorem plaqPartition_slice_time (L : ℕ) [NeZero L] {W : Plaquette4D (cons4 L M) → G → ℝ}
    {wt : ZMod L → Link3D M → G → ℝ} {ws : Plaquette3D M → G → ℝ}
    (hwt : ∀ t e, Continuous (wt t e)) (hws : ∀ q, Continuous (ws q))
    (hWt : ∀ (t : ZMod L) (e : Link3D M) (u : G),
      W (plaqSplitEquiv L M (Sum.inl (t, e))) u = wt t e u)
    (hWs : ∀ (t : ZMod L) (q : Plaquette3D M) (u : G),
      W (plaqSplitEquiv L M (Sum.inr (t, q))) u = ws q u) :
    plaqPartition G (cons4 L M) W =
      ∫ S : ZMod L → Link3D M → G, ∏ t : ZMod L,
        (layerWeight ws (S t) * stepKernel G (wt t) (S t) (S (t + 1)))
        ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := by
  have hpt : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G),
      ∏ p, W p (plaquetteHolonomy4D (sliceSplit G L M (T, S)) p) =
        ∏ t : ZMod L, (layerWeight ws (S t) * stepWeight (wt t) (T t) (S t) (S (t + 1))) := by
    intro T S
    rw [← (plaqSplitEquiv L M).prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [mul_comm]
    congr 1
    · unfold layerWeight
      refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
      rw [hWs]
      congr 1
      rw [plaqSplitEquiv_inr]
      dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
      rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
        sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
    · unfold stepWeight
      refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
      rw [hWt]
      have hhol : plaquetteHolonomy4D (sliceSplit G L M (T, S))
            (plaqSplitEquiv L M (Sum.inl (t, (x, a)))) =
          T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ := by
        rw [plaqSplitEquiv_inl]
        dsimp only [plaquetteHolonomy4D]
        rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
          sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
      rw [hhol]
  have hcont : Continuous fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      ∏ t : ZMod L, (layerWeight ws (p.2 t) *
        stepWeight (wt t) (p.1 t) (p.2 t) (p.2 (t + 1))) := by
    have hS : ∀ t : ZMod L, Continuous fun S : ZMod L → Link3D M → G ↦ S t := fun t ↦
      continuous_apply t
    have hT : ∀ t : ZMod L, Continuous fun T : ZMod L → Site3D M → G ↦ T t := fun t ↦
      continuous_apply t
    refine continuous_finsetProd _ fun t _ ↦ ?_
    have h3 : Continuous fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
        ((p.2 t, p.2 (t + 1)), p.1 t) :=
      (((hS t).comp continuous_snd).prodMk ((hS (t + 1)).comp continuous_snd)).prodMk
        ((hT t).comp continuous_fst)
    exact ((continuous_layerWeight hws).comp ((hS t).comp continuous_snd)).mul
      ((continuous_stepWeight (hwt t)).comp h3)
  calc plaqPartition G (cons4 L M) W
      = ∫ p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G),
          ∏ t : ZMod L, (layerWeight ws (p.2 t) *
            stepWeight (wt t) (p.1 t) (p.2 t) (p.2 (t + 1)))
          ∂((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
            (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) := by
        unfold plaqPartition
        rw [← (measurePreserving_sliceSplit G L M).integral_comp'
          (fun U ↦ ∏ p, W p (plaquetteHolonomy4D U p))]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ hpt p.1 p.2)
    _ = ∫ S : ZMod L → Link3D M → G, ∫ T : ZMod L → Site3D M → G,
          ∏ t : ZMod L, (layerWeight ws (S t) * stepWeight (wt t) (T t) (S t) (S (t + 1)))
          ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)
          ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) :=
        integral_prod_symm _ (integrable_cont hcont)
    _ = ∫ S : ZMod L → Link3D M → G, ∏ t : ZMod L, (layerWeight ws (S t) *
          stepKernel G (wt t) (S t) (S (t + 1)))
          ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := by
        refine integral_congr_ae (Eventually.of_forall fun S ↦ ?_)
        change ∫ T : ZMod L → Site3D M → G, ∏ t : ZMod L, (layerWeight ws (S t) *
            stepWeight (wt t) (T t) (S t) (S (t + 1)))
            ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M) =
          ∏ t : ZMod L, (layerWeight ws (S t) * stepKernel G (wt t) (S t) (S (t + 1)))
        rw [integral_fintype_pi_prod (siteHaar3D G M)
          (fun (t : ZMod L) (τ : Site3D M → G) ↦ layerWeight ws (S t) *
            stepWeight (wt t) τ (S t) (S (t + 1)))
          (fun t ↦ continuous_const.mul ((continuous_stepWeight (hwt t)).comp
            ((continuous_const : Continuous fun _ : Site3D M → G ↦
              (S t, S (t + 1))).prodMk continuous_id)))]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [integral_const_mul]
        rfl

end Slices

/-! ## Part 5. The live weights -/

section Live

/-- The live weights: the weight over its mean on the plaquettes with both directions in `A`, the
weight `1` on the others. -/
def liveW {N : Fin 4 → ℕ} (κ : ℝ) (A : Finset (Fin 4)) (p : Plaquette4D N) : SU2Group → ℝ :=
  if p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A then wB κ else fun _ ↦ 1

lemma continuous_liveW {N : Fin 4 → ℕ} (κ : ℝ) (A : Finset (Fin 4)) (p : Plaquette4D N) :
    Continuous (liveW κ A p) := by
  unfold liveW
  split_ifs
  · exact continuous_wB κ
  · exact continuous_const

lemma liveW_pos {N : Fin 4 → ℕ} (κ : ℝ) (A : Finset (Fin 4)) (p : Plaquette4D N)
    (u : SU2Group) : 0 < liveW κ A p u := by
  unfold liveW
  split_ifs
  · exact wB_pos κ u
  · exact one_pos

lemma liveW_inv {N : Fin 4 → ℕ} (κ : ℝ) (A : Finset (Fin 4)) (p : Plaquette4D N)
    (u : SU2Group) : liveW κ A p u⁻¹ = liveW κ A p u := by
  unfold liveW
  split_ifs
  · exact wB_inv κ u
  · rfl

/-- The partition function of the live weights. -/
def liveZ (κ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A : Finset (Fin 4)) : ℝ :=
  plaqPartition SU2Group N (liveW κ A)

lemma liveZ_nonneg (κ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A : Finset (Fin 4)) :
    0 ≤ liveZ κ N A :=
  integral_nonneg fun _ ↦ Finset.prod_nonneg fun p _ ↦ (liveW_pos κ A p _).le

/-- The axes of `A`, read through a permutation of the axes. -/
def permAxes (σ : Equiv.Perm (Fin 4)) (A : Finset (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun b ↦ σ b ∈ A

lemma mem_permAxes {σ : Equiv.Perm (Fin 4)} {A : Finset (Fin 4)} {b : Fin 4} :
    b ∈ permAxes σ A ↔ σ b ∈ A := by
  unfold permAxes
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ b, h⟩⟩

lemma liveW_perm {N : Fin 4 → ℕ} (κ : ℝ) (A : Finset (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (y : Site4D N) {b c : Fin 4} (hbc : b < c) (hlt : σ b < σ c) :
    liveW κ A ((y, ⟨(σ b, σ c), hlt⟩) : Plaquette4D N) =
      liveW κ (permAxes σ A) ((permSitePull σ y, ⟨(b, c), hbc⟩) : Plaquette4D (N ∘ σ)) := by
  change (if σ b ∈ A ∧ σ c ∈ A then wB κ else fun _ ↦ 1) =
    if b ∈ permAxes σ A ∧ c ∈ permAxes σ A then wB κ else fun _ ↦ 1
  by_cases h : σ b ∈ A ∧ σ c ∈ A
  · rw [ite_eq_left h, ite_eq_left ⟨mem_permAxes.mpr h.1, mem_permAxes.mpr h.2⟩]
  · rw [ite_eq_right h,
      ite_eq_right fun h' ↦ h ⟨mem_permAxes.mp h'.1, mem_permAxes.mp h'.2⟩]

lemma liveW_perm_rev {N : Fin 4 → ℕ} (κ : ℝ) (A : Finset (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (y : Site4D N) {b c : Fin 4} (hbc : b < c) (hgt : σ c < σ b) :
    liveW κ A ((y, ⟨(σ c, σ b), hgt⟩) : Plaquette4D N) =
      liveW κ (permAxes σ A) ((permSitePull σ y, ⟨(b, c), hbc⟩) : Plaquette4D (N ∘ σ)) := by
  change (if σ c ∈ A ∧ σ b ∈ A then wB κ else fun _ ↦ 1) =
    if b ∈ permAxes σ A ∧ c ∈ permAxes σ A then wB κ else fun _ ↦ 1
  by_cases h : σ c ∈ A ∧ σ b ∈ A
  · rw [ite_eq_left h, ite_eq_left ⟨mem_permAxes.mpr h.2, mem_permAxes.mpr h.1⟩]
  · rw [ite_eq_right h,
      ite_eq_right fun h' ↦ h ⟨mem_permAxes.mp h'.2, mem_permAxes.mp h'.1⟩]

/-- The partition function of the live weights under a permutation of the axes. -/
theorem liveZ_perm (κ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero ((N ∘ σ) μ)] (A : Finset (Fin 4)) :
    liveZ κ (N ∘ σ) (permAxes σ A) = liveZ κ N A :=
  plaqPartition_perm_axes N σ
    (fun y _ _ hbc hlt u ↦ congrFun (liveW_perm κ A σ y hbc hlt) u)
    (fun y _ _ hbc hgt u ↦ (liveW_inv κ A _ u).trans
      (congrFun (liveW_perm_rev κ A σ y hbc hgt) u))

variable {M : Fin 3 → ℕ}

/-- The weight of the plaquettes with a time side, for a time axis in `A`. -/
def timeW (κ : ℝ) (A : Finset (Fin 4)) (e : Link3D M) : SU2Group → ℝ :=
  if Fin.succ e.2 ∈ A then wB κ else fun _ ↦ 1

/-- The weight of the plaquettes of one slice. -/
def spaceW (κ : ℝ) (A : Finset (Fin 4)) (q : Plaquette3D M) : SU2Group → ℝ :=
  if Fin.succ q.2.1.1 ∈ A ∧ Fin.succ q.2.1.2 ∈ A then wB κ else fun _ ↦ 1

lemma liveW_inl {L : ℕ} (κ : ℝ) {A : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ A) (t : ZMod L)
    (e : Link3D M) : liveW κ A (plaqSplitEquiv L M (Sum.inl (t, e))) = timeW κ A e := by
  rcases e with ⟨x, a⟩
  change (if (0 : Fin 4) ∈ A ∧ Fin.succ a ∈ A then wB κ else fun _ ↦ 1) =
    if Fin.succ a ∈ A then wB κ else fun _ ↦ 1
  by_cases h : Fin.succ a ∈ A
  · rw [ite_eq_left (⟨h0, h⟩ : (0 : Fin 4) ∈ A ∧ Fin.succ a ∈ A), ite_eq_left h]
  · rw [ite_eq_right fun h' : (0 : Fin 4) ∈ A ∧ Fin.succ a ∈ A ↦ h h'.2, ite_eq_right h]

lemma liveW_inr {L : ℕ} (κ : ℝ) (A : Finset (Fin 4)) (t : ZMod L) (q : Plaquette3D M) :
    liveW κ A (plaqSplitEquiv L M (Sum.inr (t, q))) = spaceW κ A q := by
  rcases q with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  rfl

lemma continuous_spaceW (κ : ℝ) (A : Finset (Fin 4)) (q : Plaquette3D M) :
    Continuous (spaceW κ A q) := by
  unfold spaceW
  split_ifs
  · exact continuous_wB κ
  · exact continuous_const

lemma spaceW_pos (κ : ℝ) (A : Finset (Fin 4)) (q : Plaquette3D M) (u : SU2Group) :
    0 < spaceW κ A q u := by
  unfold spaceW
  split_ifs
  · exact wB_pos κ u
  · exact one_pos

lemma timeW_conj (κ : ℝ) (A : Finset (Fin 4)) (e : Link3D M) (b u : SU2Group) :
    timeW κ A e (b * u * b⁻¹) = timeW κ A e u := by
  unfold timeW
  split_ifs
  · exact wB_conj κ b u
  · rfl

lemma timeW_inv (κ : ℝ) (A : Finset (Fin 4)) (e : Link3D M) (u : SU2Group) :
    timeW κ A e u⁻¹ = timeW κ A e u := by
  unfold timeW
  split_ifs
  · exact wB_inv κ u
  · rfl

lemma exists_spinSeries_timeW {κ : ℝ} (hκ : 0 ≤ κ) (A : Finset (Fin 4)) (e : Link3D M) :
    ∃ a, SpinSeries (timeW κ A e) a := by
  by_cases h : Fin.succ e.2 ∈ A
  · rw [show timeW κ A e = wB κ from ite_eq_left h]
    exact ⟨_, spinSeries_wB hκ⟩
  · rw [show timeW κ A e = fun _ ↦ 1 from ite_eq_right h]
    exact ⟨_, spinSeries_one⟩

/-- The weights of the step with one special link `e₀`. -/
def specialW (κ κ' : ℝ) (A : Finset (Fin 4)) (e₀ e : Link3D M) : SU2Group → ℝ :=
  if e = e₀ then fun u ↦ wB κ' u - wB κ u else timeW κ A e

lemma specialW_self (κ κ' : ℝ) (A : Finset (Fin 4)) (e₀ : Link3D M) :
    specialW κ κ' A e₀ e₀ = fun u ↦ wB κ' u - wB κ u := ite_eq_left rfl

lemma specialW_ne (κ κ' : ℝ) (A : Finset (Fin 4)) {e₀ e : Link3D M} (h : e ≠ e₀) :
    specialW κ κ' A e₀ e = timeW κ A e := ite_eq_right h

lemma exists_spinSeries_specialW {κ κ' : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ κ') (A : Finset (Fin 4))
    (e₀ e : Link3D M) : ∃ a, SpinSeries (specialW κ κ' A e₀ e) a := by
  by_cases he : e = e₀
  · rw [he, specialW_self]
    exact ⟨_, spinSeries_sub hκ h⟩
  · rw [specialW_ne κ κ' A he]
    exact exists_spinSeries_timeW hκ A e

end Live

/-! ## Part 6. One plaquette at a raised coupling -/

section OnePlaquette

/-- One plaquette with a time side, in the variables of the slices. -/
lemma special_slice_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {A : Finset (Fin 4)}
    (h0A : (0 : Fin 4) ∈ A) {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') (t₀ : ZMod (3 + 1))
    (e₀ : Link3D M) :
    0 ≤ plaqPartition SU2Group (cons4 (3 + 1) M)
      (Function.update (liveW κ A) (plaqSplitEquiv (3 + 1) M (Sum.inl (t₀, e₀)))
        fun u ↦ wB κ' u - wB κ u) := by
  choose a ha using fun e : Link3D M ↦ exists_spinSeries_timeW hκ A e
  choose b hb using fun e : Link3D M ↦ exists_spinSeries_specialW hκ hκ' A e₀ e
  have hk := continuous_stepKernel (M := M) fun e ↦ (ha e).cont
  have hc := continuous_stepKernel (M := M) fun e ↦ (hb e).cont
  have hD := continuous_layerWeight (M := M) (continuous_spaceW κ A)
  have e1 : plaqPartition SU2Group (cons4 (3 + 1) M)
        (Function.update (liveW κ A) (plaqSplitEquiv (3 + 1) M (Sum.inl (t₀, e₀)))
          fun u ↦ wB κ' u - wB κ u) =
      ∫ S : ZMod (3 + 1) → Link3D M → SU2Group, ∏ t : ZMod (3 + 1),
        (layerWeight (spaceW κ A) (S t) *
          stepKernel SU2Group (if t = t₀ then specialW κ κ' A e₀ else timeW κ A)
            (S t) (S (t + 1)))
        ∂(Measure.pi fun _ : ZMod (3 + 1) ↦ sliceHaar3D SU2Group M) := by
    refine plaqPartition_slice_time SU2Group (3 + 1)
      (wt := fun t ↦ if t = t₀ then specialW κ κ' A e₀ else timeW κ A) (ws := spaceW κ A)
      (fun t e ↦ ?_) (continuous_spaceW κ A) (fun t e u ↦ ?_) (fun t q u ↦ ?_)
    · change Continuous ((if t = t₀ then specialW κ κ' A e₀ else timeW κ A) e)
      by_cases ht : t = t₀
      · rw [ite_eq_left ht]
        exact (hb e).cont
      · rw [ite_eq_right ht]
        exact (ha e).cont
    · change Function.update (liveW κ A) (plaqSplitEquiv (3 + 1) M (Sum.inl (t₀, e₀)))
          (fun u ↦ wB κ' u - wB κ u) (plaqSplitEquiv (3 + 1) M (Sum.inl (t, e))) u =
        (if t = t₀ then specialW κ κ' A e₀ else timeW κ A) e u
      by_cases ht : t = t₀
      · rw [ite_eq_left ht]
        by_cases he : e = e₀
        · rw [ht, he, Function.update_self, specialW_self]
        · have hne : plaqSplitEquiv (3 + 1) M (Sum.inl (t, e)) ≠
              plaqSplitEquiv (3 + 1) M (Sum.inl (t₀, e₀)) := fun h ↦
            he (congrArg Prod.snd (Sum.inl.inj ((plaqSplitEquiv (3 + 1) M).injective h)))
          rw [Function.update_of_ne hne, liveW_inl κ h0A, specialW_ne κ κ' A he]
      · have hne : plaqSplitEquiv (3 + 1) M (Sum.inl (t, e)) ≠
            plaqSplitEquiv (3 + 1) M (Sum.inl (t₀, e₀)) := fun h ↦
          ht (congrArg Prod.fst (Sum.inl.inj ((plaqSplitEquiv (3 + 1) M).injective h)))
        rw [ite_eq_right ht, Function.update_of_ne hne, liveW_inl κ h0A]
    · have hne : plaqSplitEquiv (3 + 1) M (Sum.inr (t, q)) ≠
          plaqSplitEquiv (3 + 1) M (Sum.inl (t₀, e₀)) := fun h ↦
        Sum.inr_ne_inl ((plaqSplitEquiv (3 + 1) M).injective h)
      rw [Function.update_of_ne hne, liveW_inr]
  have e2 : ∀ S : ZMod (3 + 1) → Link3D M → SU2Group,
      ∏ t : ZMod (3 + 1), (layerWeight (spaceW κ A) (S t) *
          stepKernel SU2Group (if t = t₀ then specialW κ κ' A e₀ else timeW κ A)
            (S t) (S (t + 1))) =
        ∏ t : ZMod (3 + 1), (layerWeight (spaceW κ A) (S t) *
          (if t = t₀ then stepKernel SU2Group (specialW κ κ' A e₀)
            else stepKernel SU2Group (timeW κ A)) (S t) (S (t + 1))) := fun S ↦
    Finset.prod_congr rfl fun t _ ↦ by
      by_cases ht : t = t₀
      · rw [ite_eq_left ht, ite_eq_left ht]
      · rw [ite_eq_right ht, ite_eq_right ht]
  have e3 := integral_cycle_special (sliceHaar3D SU2Group M) hk hc hD 3 t₀
  rw [e1.trans ((integral_congr_ae (Eventually.of_forall e2)).trans e3)]
  exact chain_special_nonneg hk
    (stepKernel_symm (fun e ↦ (ha e).cont) (timeW_conj κ A) (timeW_inv κ A))
    (posForm_stepKernel ha) hD hb

/-- One plaquette with a time side: the weight at `κ'` less the weight at `κ`. -/
lemma special_time_nonneg {N : Fin 4 → ℕ} [iN : ∀ μ, NeZero (N μ)] (h4 : N 0 = 3 + 1)
    {A : Finset (Fin 4)} (h0A : (0 : Fin 4) ∈ A) {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ κ')
    {p₀ : Plaquette4D N} (h0 : p₀.2.1.1 = 0) :
    0 ≤ plaqPartition SU2Group N
      (Function.update (liveW κ A) p₀ fun u ↦ wB κ' u - wB κ u) := by
  obtain ⟨L, M, rfl⟩ : ∃ (L : ℕ) (M : Fin 3 → ℕ), N = cons4 L M := ⟨_, _, eq_cons4 N⟩
  have hL : L = 3 + 1 := h4
  subst hL
  have i3 : ∀ a, NeZero (M a) := fun a ↦ iN (Fin.succ a)
  obtain ⟨s, rfl⟩ := (plaqSplitEquiv (3 + 1) M).surjective p₀
  rcases s with ⟨t₀, e₀⟩ | ⟨t, x, ⟨⟨a, b⟩, hab⟩⟩
  · exact special_slice_nonneg h0A hκ hκ' t₀ e₀
  · exact absurd h0 (Fin.succ_ne_zero a)

/-- **One plaquette at a raised coupling.** On a torus whose side along the first direction of a
live plaquette is `4`, the integral with the weight at `κ'` less the weight at `κ` on this
plaquette, `κ ≤ κ'`, and the live weights on all others is not negative. -/
theorem special_nonneg {N : Fin 4 → ℕ} [iN : ∀ μ, NeZero (N μ)] {A : Finset (Fin 4)} {κ κ' : ℝ}
    (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') {p₀ : Plaquette4D N} (h1 : p₀.2.1.1 ∈ A)
    (h4 : N p₀.2.1.1 = 3 + 1) :
    0 ≤ plaqPartition SU2Group N
      (Function.update (liveW κ A) p₀ fun u ↦ wB κ' u - wB κ u) := by
  obtain ⟨x₀, ⟨⟨μ, ν⟩, hμν⟩⟩ := p₀
  change μ ∈ A at h1
  change N μ = 3 + 1 at h4
  have hμν' : μ < ν := hμν
  obtain ⟨σ, hσ0, hσν⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = μ ∧ σ ν = ν :=
    ⟨Equiv.swap 0 μ, Equiv.swap_apply_left 0 μ,
      Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt (Fin.zero_le μ) hμν').ne' hμν'.ne'⟩
  have h0ν : (0 : Fin 4) < ν := lt_of_le_of_lt (Fin.zero_le μ) hμν'
  have i2 : ∀ b, NeZero ((N ∘ σ) b) := fun b ↦ iN (σ b)
  have key : plaqPartition SU2Group (N ∘ σ)
        (Function.update (liveW κ (permAxes σ A)) (permSitePull σ x₀, ⟨(0, ν), h0ν⟩)
          fun u ↦ wB κ' u - wB κ u) =
      plaqPartition SU2Group N
        (Function.update (liveW κ A) (x₀, ⟨(μ, ν), hμν⟩) fun u ↦ wB κ' u - wB κ u) := by
    refine plaqPartition_perm_axes N σ (fun y b c hbc hlt u ↦ ?_) (fun y b c hbc hgt u ↦ ?_)
    · have hiff : ((y, ⟨(σ b, σ c), hlt⟩) : Plaquette4D N) = (x₀, ⟨(μ, ν), hμν⟩) ↔
          ((permSitePull σ y, ⟨(b, c), hbc⟩) : Plaquette4D (N ∘ σ)) =
            (permSitePull σ x₀, ⟨(0, ν), h0ν⟩) := by
        constructor
        · intro h
          have hy : y = x₀ := congrArg Prod.fst h
          have hb : σ b = σ 0 :=
            (congrArg (fun p : Plaquette4D N ↦ p.2.1.1) h).trans hσ0.symm
          have hc : σ c = σ ν :=
            (congrArg (fun p : Plaquette4D N ↦ p.2.1.2) h).trans hσν.symm
          exact Prod.ext (congrArg (permSitePull σ) hy)
            (Subtype.ext (Prod.ext (σ.injective hb) (σ.injective hc)))
        · intro h
          have hy : y = x₀ := (permSitePull (N := N) σ).injective (congrArg Prod.fst h)
          have hb : b = 0 := congrArg (fun p : Plaquette4D (N ∘ σ) ↦ p.2.1.1) h
          have hc : c = ν := congrArg (fun p : Plaquette4D (N ∘ σ) ↦ p.2.1.2) h
          exact Prod.ext hy
            (Subtype.ext (Prod.ext ((congrArg σ hb).trans hσ0) ((congrArg σ hc).trans hσν)))
      by_cases h : ((y, ⟨(σ b, σ c), hlt⟩) : Plaquette4D N) = (x₀, ⟨(μ, ν), hμν⟩)
      · rw [h, hiff.mp h, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne fun h' ↦ h (hiff.mpr h'),
          liveW_perm κ A σ y hbc hlt]
    · have n1 : ((y, ⟨(σ c, σ b), hgt⟩) : Plaquette4D N) ≠ (x₀, ⟨(μ, ν), hμν⟩) := by
        intro h
        have h2 : σ c = μ := congrArg (fun p : Plaquette4D N ↦ p.2.1.1) h
        have h3 : c = 0 := σ.injective (h2.trans hσ0.symm)
        rw [h3] at hbc
        exact absurd hbc (Fin.not_lt_zero b)
      have n2 : ((permSitePull σ y, ⟨(b, c), hbc⟩) : Plaquette4D (N ∘ σ)) ≠
          (permSitePull σ x₀, ⟨(0, ν), h0ν⟩) := by
        intro h
        have h2 : b = 0 := congrArg (fun p : Plaquette4D (N ∘ σ) ↦ p.2.1.1) h
        have h3 : c = ν := congrArg (fun p : Plaquette4D (N ∘ σ) ↦ p.2.1.2) h
        have h5 : ν < μ := by
          have h6 := hgt
          rw [h2, h3, hσ0, hσν] at h6
          exact h6
        exact absurd h5 (not_lt.mpr hμν'.le)
      rw [Function.update_of_ne n1, Function.update_of_ne n2, liveW_inv,
        liveW_perm_rev κ A σ y hbc hgt]
  rw [← key]
  have h0' : (N ∘ σ) 0 = 3 + 1 := by
    change N (σ 0) = 3 + 1
    rw [hσ0]
    exact h4
  have h0A : (0 : Fin 4) ∈ permAxes σ A := by
    rw [mem_permAxes, hσ0]
    exact h1
  exact special_time_nonneg h0' h0A hκ hκ' rfl

/-! ## Part 7. The mean of one plaquette -/

lemma tiltZ_add_ge (κ δ : ℝ) :
    tiltZ χ κ * (1 + 2 * spinLevel 1 κ * δ) ≤ tiltZ χ (κ + δ) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hz := tiltZ_pos hs κ
  have hN : tiltN χ κ = 2 * spinLevel 1 κ * tiltZ χ κ := by
    have h := (eq_div_iff (mul_ne_zero two_ne_zero hz.ne')).mp (spinLevel_one_eq κ)
    rw [← h]
    ring
  have c1 : Continuous fun g : SU2Group ↦ Real.exp (κ * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have c2 : Continuous fun g : SU2Group ↦ χ g * Real.exp (κ * χ g) := hs.mul c1
  have c3 : Continuous fun g : SU2Group ↦ Real.exp ((κ + δ) * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have h1 : ∫ g, (Real.exp (κ * χ g) + δ * (χ g * Real.exp (κ * χ g))) ∂(probHaar SU2Group) ≤
      ∫ g, Real.exp ((κ + δ) * χ g) ∂(probHaar SU2Group) := by
    refine integral_mono (integrable_cont (c1.add (continuous_const.mul c2)))
      (integrable_cont c3) fun g ↦ ?_
    change Real.exp (κ * χ g) + δ * (χ g * Real.exp (κ * χ g)) ≤ Real.exp ((κ + δ) * χ g)
    have h2 : Real.exp ((κ + δ) * χ g) = Real.exp (κ * χ g) * Real.exp (δ * χ g) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ * χ g))
      (Real.exp_pos (κ * χ g)).le
    rw [h2]
    refine le_trans (le_of_eq ?_) h3
    ring
  have i1 : Integrable (fun g : SU2Group ↦ Real.exp (κ * χ g)) (probHaar SU2Group) :=
    integrable_cont c1
  have i2 : Integrable (fun g : SU2Group ↦ δ * (χ g * Real.exp (κ * χ g))) (probHaar SU2Group) :=
    integrable_cont (continuous_const.mul c2)
  rw [integral_add i1 i2, integral_const_mul] at h1
  change tiltZ χ κ + δ * tiltN χ κ ≤ tiltZ χ (κ + δ) at h1
  rw [hN] at h1
  calc tiltZ χ κ * (1 + 2 * spinLevel 1 κ * δ)
      = tiltZ χ κ + δ * (2 * spinLevel 1 κ * tiltZ χ κ) := by ring
    _ ≤ tiltZ χ (κ + δ) := h1

lemma wB_add_sub (κ δ : ℝ) (u : SU2Group) :
    wB (κ + δ) u - wB κ u =
      (Real.exp (δ * χ u) * (tiltZ χ κ / tiltZ χ (κ + δ)) - 1) * wB κ u := by
  have hz := (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ).ne'
  have e1 : Real.exp ((κ + δ) * χ u) = Real.exp (δ * χ u) * Real.exp (κ * χ u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : tiltZ χ κ / tiltZ χ (κ + δ) * (Real.exp (κ * χ u) / tiltZ χ κ) =
      Real.exp (κ * χ u) / tiltZ χ (κ + δ) := by
    rw [div_mul_div_comm, mul_comm (tiltZ χ κ), mul_div_mul_right _ _ hz]
  unfold wB
  rw [e1, sub_mul, one_mul, mul_assoc, e2, mul_div_assoc]

lemma exp_step_le {r δ y : ℝ} (hr : 0 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hy : |y| ≤ 2) :
    Real.exp (δ * y) * r - 1 ≤ r * (1 + 4 * δ ^ 2) - 1 + r * δ * y := by
  have h1 : |δ * y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hδ0]
    calc δ * |y| ≤ 1 / 2 * 2 := mul_le_mul hδ1 hy (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
  have h3 : y ^ 2 ≤ 4 := by
    have h4 : |y| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at h4
    exact h4.trans_eq (by norm_num)
  have h5 : (δ * y) ^ 2 ≤ 4 * δ ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)
    rw [mul_pow]
    linarith
  have h7 : Real.exp (δ * y) ≤ 1 + 4 * δ ^ 2 + δ * y := by linarith
  have h8 := mul_le_mul_of_nonneg_right h7 hr
  have h9 : (1 + 4 * δ ^ 2 + δ * y) * r = r * (1 + 4 * δ ^ 2) + r * δ * y := by ring
  linarith

lemma mean_step {z z' s δ Z E : ℝ} (hz : 0 < z) (hz' : 0 < z') (hδ : 0 < δ) (hZ : 0 ≤ Z)
    (h1 : z * (1 + s * δ) ≤ z')
    (h2 : 0 ≤ (z / z' * (1 + 4 * δ ^ 2) - 1) * Z + z / z' * δ * E) :
    s * Z ≤ E + 4 * δ * Z := by
  have h0 : z' * (z / z') = z := mul_div_cancel₀ z hz'.ne'
  have h3 : 0 ≤ (z * (1 + 4 * δ ^ 2) - z') * Z + z * δ * E := by
    have h4 := mul_nonneg hz'.le h2
    have e : z' * ((z / z' * (1 + 4 * δ ^ 2) - 1) * Z + z / z' * δ * E) =
        (z' * (z / z') * (1 + 4 * δ ^ 2) - z') * Z + z' * (z / z') * δ * E := by ring
    rwa [e, h0] at h4
  have h5 : (z * (1 + 4 * δ ^ 2) - z') * Z ≤ (z * (1 + 4 * δ ^ 2) - z * (1 + s * δ)) * Z :=
    mul_le_mul_of_nonneg_right (by linarith) hZ
  have h6 : 0 ≤ z * δ * (E + 4 * δ * Z - s * Z) := by
    have e : z * δ * (E + 4 * δ * Z - s * Z) =
        (z * (1 + 4 * δ ^ 2) - z * (1 + s * δ)) * Z + z * δ * E := by ring
    rw [e]
    linarith
  have h7 := (mul_nonneg_iff_of_pos_left (mul_pos hz hδ)).mp h6
  linarith

/-- A product over the plaquettes with one factor replaced. -/
lemma prod_update_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (W : Plaquette4D N → SU2Group → ℝ)
    (p₀ : Plaquette4D N) (g : SU2Group → ℝ) (U : Link4D N → SU2Group) :
    ∏ p, Function.update W p₀ g p (plaquetteHolonomy4D U p) =
      g (plaquetteHolonomy4D U p₀) *
        ∏ p ∈ Finset.univ.erase p₀, W p (plaquetteHolonomy4D U p) := by
  have h1 : Function.update W p₀ g p₀ (plaquetteHolonomy4D U p₀) =
      g (plaquetteHolonomy4D U p₀) := by rw [Function.update_self]
  have h2 : ∏ p ∈ Finset.univ.erase p₀, Function.update W p₀ g p (plaquetteHolonomy4D U p) =
      ∏ p ∈ Finset.univ.erase p₀, W p (plaquetteHolonomy4D U p) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  have h3 : Function.update W p₀ g p₀ (plaquetteHolonomy4D U p₀) *
      ∏ p ∈ Finset.univ.erase p₀, Function.update W p₀ g p (plaquetteHolonomy4D U p) =
      ∏ p, Function.update W p₀ g p (plaquetteHolonomy4D U p) :=
    Finset.mul_prod_erase Finset.univ
      (fun p ↦ Function.update W p₀ g p (plaquetteHolonomy4D U p)) (Finset.mem_univ p₀)
  rw [← h3, h1, h2]

/-- **The mean of the trace on a plaquette of the torus is at least its mean over one link**, for a
live plaquette whose first direction has the side `4`. -/
theorem plaquette_mean_ge {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {A : Finset (Fin 4)} {κ : ℝ}
    (hκ : 0 ≤ κ) {p₀ : Plaquette4D N} (h1 : p₀.2.1.1 ∈ A) (h2 : p₀.2.1.2 ∈ A)
    (h4 : N p₀.2.1.1 = 3 + 1) :
    2 * spinLevel 1 κ * liveZ κ N A ≤
      ∫ U : Link4D N → SU2Group, χ (plaquetteHolonomy4D U p₀) *
        ∏ p, liveW κ A p (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hz := tiltZ_pos hs κ
  have hhol : ∀ p : Plaquette4D N, Continuous fun U : Link4D N → SU2Group ↦
      plaquetteHolonomy4D U p := fun p ↦ continuous_plaquetteHolonomy4D SU2Group p
  have cP : Continuous fun U : Link4D N → SU2Group ↦
      ∏ p, liveW κ A p (plaquetteHolonomy4D U p) :=
    continuous_finsetProd _ fun p _ ↦ (continuous_liveW κ A p).comp (hhol p)
  have cχ : Continuous fun U : Link4D N → SU2Group ↦ χ (plaquetteHolonomy4D U p₀) :=
    hs.comp (hhol p₀)
  have hP0 : ∀ U : Link4D N → SU2Group, 0 ≤ ∏ p, liveW κ A p (plaquetteHolonomy4D U p) :=
    fun U ↦ Finset.prod_nonneg fun p _ ↦ (liveW_pos κ A p _).le
  have hZ0 : 0 ≤ liveZ κ N A := liveZ_nonneg κ N A
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∫ U : Link4D N → SU2Group, χ (plaquetteHolonomy4D U p₀) *
    ∏ p, liveW κ A p (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N) := ⟨_, rfl⟩
  have hZ : liveZ κ N A = ∫ U : Link4D N → SU2Group,
      ∏ p, liveW κ A p (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N) := rfl
  have hlive : liveW κ A p₀ = wB κ := ite_eq_left ⟨h1, h2⟩
  -- the bound at a small step of the coupling
  have hδ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      2 * spinLevel 1 κ * liveZ κ N A ≤ E + 4 * δ * liveZ κ N A := by
    intro δ hδ0 hδ1
    have hz' := tiltZ_pos hs (κ + δ)
    have hr : 0 ≤ tiltZ χ κ / tiltZ χ (κ + δ) := (div_pos hz hz').le
    have h3 := special_nonneg (A := A) hκ (by linarith : κ ≤ κ + δ) (p₀ := p₀) h1 h4
    have hpt : ∀ U : Link4D N → SU2Group,
        ∏ p, Function.update (liveW κ A) p₀ (fun u ↦ wB (κ + δ) u - wB κ u) p
          (plaquetteHolonomy4D U p) =
        (Real.exp (δ * χ (plaquetteHolonomy4D U p₀)) * (tiltZ χ κ / tiltZ χ (κ + δ)) - 1) *
          ∏ p, liveW κ A p (plaquetteHolonomy4D U p) := by
      intro U
      have e1 : ∏ p, Function.update (liveW κ A) p₀ (fun u ↦ wB (κ + δ) u - wB κ u) p
          (plaquetteHolonomy4D U p) =
          (wB (κ + δ) (plaquetteHolonomy4D U p₀) - wB κ (plaquetteHolonomy4D U p₀)) *
            ∏ p ∈ Finset.univ.erase p₀, liveW κ A p (plaquetteHolonomy4D U p) :=
        prod_update_eq (liveW κ A) p₀ (fun u ↦ wB (κ + δ) u - wB κ u) U
      have e2 : ∏ p, liveW κ A p (plaquetteHolonomy4D U p) =
          wB κ (plaquetteHolonomy4D U p₀) *
            ∏ p ∈ Finset.univ.erase p₀, liveW κ A p (plaquetteHolonomy4D U p) := by
        have h5 := prod_update_eq (liveW κ A) p₀ (liveW κ A p₀) U
        rw [Function.update_eq_self] at h5
        rw [h5, hlive]
      rw [e1, e2, wB_add_sub, mul_assoc]
    have hle : ∀ U : Link4D N → SU2Group,
        (Real.exp (δ * χ (plaquetteHolonomy4D U p₀)) * (tiltZ χ κ / tiltZ χ (κ + δ)) - 1) *
          ∏ p, liveW κ A p (plaquetteHolonomy4D U p) ≤
        (tiltZ χ κ / tiltZ χ (κ + δ) * (1 + 4 * δ ^ 2) - 1) *
            ∏ p, liveW κ A p (plaquetteHolonomy4D U p) +
          tiltZ χ κ / tiltZ χ (κ + δ) * δ * (χ (plaquetteHolonomy4D U p₀) *
            ∏ p, liveW κ A p (plaquetteHolonomy4D U p)) := by
      intro U
      refine (mul_le_mul_of_nonneg_right (exp_step_le hr hδ0.le hδ1
        (su2_abs_charPlaq_le_two (plaquetteHolonomy4D U p₀))) (hP0 U)).trans (le_of_eq ?_)
      ring
    have c1 : Continuous fun U : Link4D N → SU2Group ↦
        (Real.exp (δ * χ (plaquetteHolonomy4D U p₀)) * (tiltZ χ κ / tiltZ χ (κ + δ)) - 1) *
          ∏ p, liveW κ A p (plaquetteHolonomy4D U p) :=
      (((Real.continuous_exp.comp (continuous_const.mul cχ)).mul
        continuous_const).sub continuous_const).mul cP
    have c2 : Continuous fun U : Link4D N → SU2Group ↦
        (tiltZ χ κ / tiltZ χ (κ + δ) * (1 + 4 * δ ^ 2) - 1) *
          ∏ p, liveW κ A p (plaquetteHolonomy4D U p) := continuous_const.mul cP
    have c3 : Continuous fun U : Link4D N → SU2Group ↦
        tiltZ χ κ / tiltZ χ (κ + δ) * δ * (χ (plaquetteHolonomy4D U p₀) *
          ∏ p, liveW κ A p (plaquetteHolonomy4D U p)) := continuous_const.mul (cχ.mul cP)
    have h5 : 0 ≤ (tiltZ χ κ / tiltZ χ (κ + δ) * (1 + 4 * δ ^ 2) - 1) * liveZ κ N A +
        tiltZ χ κ / tiltZ χ (κ + δ) * δ * E := by
      have h6 : plaqPartition SU2Group N
            (Function.update (liveW κ A) p₀ fun u ↦ wB (κ + δ) u - wB κ u) ≤
          ∫ U : Link4D N → SU2Group,
            ((tiltZ χ κ / tiltZ χ (κ + δ) * (1 + 4 * δ ^ 2) - 1) *
                ∏ p, liveW κ A p (plaquetteHolonomy4D U p) +
              tiltZ χ κ / tiltZ χ (κ + δ) * δ * (χ (plaquetteHolonomy4D U p₀) *
                ∏ p, liveW κ A p (plaquetteHolonomy4D U p))) ∂(linkHaar4D SU2Group N) := by
        have h7 : plaqPartition SU2Group N
              (Function.update (liveW κ A) p₀ fun u ↦ wB (κ + δ) u - wB κ u) =
            ∫ U : Link4D N → SU2Group,
              (Real.exp (δ * χ (plaquetteHolonomy4D U p₀)) *
                (tiltZ χ κ / tiltZ χ (κ + δ)) - 1) *
              ∏ p, liveW κ A p (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N) :=
          integral_congr_ae (Eventually.of_forall hpt)
        rw [h7]
        exact integral_mono (integrable_cont c1) (integrable_cont (c2.add c3)) hle
      rw [integral_add (integrable_cont c2) (integrable_cont c3), integral_const_mul,
        integral_const_mul, ← hZ, ← hE] at h6
      exact h3.trans h6
    exact mean_step hz hz' hδ0 hZ0 (tiltZ_add_ge κ δ) h5
  -- the step of the coupling goes to zero
  rw [← hE]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hZ1 : 0 < 4 * liveZ κ N A + 1 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (1 / 2) (ε / (4 * liveZ κ N A + 1)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (by norm_num) (div_pos hε hZ1)
  have hm1 : m ≤ 1 / 2 := by
    rw [hm]
    exact min_le_left _ _
  have hm2 : m * (4 * liveZ κ N A + 1) ≤ ε := by
    have h6 : m ≤ ε / (4 * liveZ κ N A + 1) := by
      rw [hm]
      exact min_le_right _ _
    exact (le_div_iff₀ hZ1).mp h6
  refine (hδ m hm0 hm1).trans (add_le_add le_rfl ?_)
  have h7 : m * (4 * liveZ κ N A + 1) = 4 * m * liveZ κ N A + m := by ring
  linarith

end OnePlaquette

end

end Aperanton.PlaquetteMeanOfSU2AtLeastOneLink4D
