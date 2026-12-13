/-
  Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
  On a chain of layers with a midpoint convex density, the covariance of a pickup of the centre
  with a pickup of the outermost layer is at most the product of their two Lipschitz constants
  over the modulus, times the factor by which the chain contracts through the layers between.
-/
import Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

set_option linter.style.header false

/-!
# The box covariance of a centre pickup and an outer pickup decays through the layers

## What it binds

The flat chain of layers of `BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D`
(`flatDim`, `flatHead`, `flatTail`, `flatLayeredDensity`), its joint midpoint convexity
`FlatChainConvex`, the conditional mean of a centre pickup given the outermost layer
(`outerShellCondMean`) with the marginal of that layer (`outerShellMarginalNegLog`) of
`OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D`, the coalescing of the innermost
layers into one fat core of `FatCentreCoalescingAndRecursiveRoughTailContraction4D`, and the
variance bound and the Cauchy-Schwarz inequality of a box mean of
`MidpointConvexFibreSharpVarianceAndMeanResponse4D`.

## What it proves

* `flatOuter`: the coordinates of the layer `0` (the outermost layer) of a flat vector, with its
  continuity and its value at a vector that is split into inner layers and the outermost layer
  (`flatOuter_flatSplitOutVec`).
* `boxProbExpect_outer_eq`: the box mean of a function of the outermost layer is its mean under
  the marginal of that layer.
* `boxProbExpect_centre_mul_outer_eq`: THE TOWER WITH A TEST FUNCTION. The box mean of the
  product of a centre pickup `G` and a function `h` of the outermost layer is the mean, under
  the marginal of that layer, of the conditional mean of `G` times `h`.
* `boxProbExpect_centred_mul_eq`: the box mean of `(u - c) (v - d)`.
* `abs_boxProbExpect_cov_le_of_lipschitz`: under a density that is midpoint convex with the
  modulus `κ`, the covariance of two functions that are Lipschitz with the constants `L₁`, `L₂`
  is at most `L₁ L₂ / κ`.
* `abs_boxCov_centre_outer_le`: THE DECAY OF THE BOX COVARIANCE. On a chain of `n + 3` layers
  whose density is midpoint convex with the modulus `κ` and whose couplings are cross-Lipschitz
  with the constant `ℓ`, the covariance of an `L_G`-Lipschitz pickup of the centre with an
  `L_H`-Lipschitz pickup of the outermost layer is at most
  `(L_G ℓ chainSlopeConst κ ℓ 1 n / κ) L_H / κ`.
* `boxProbExpect_eq_of_reindex_density`: the box mean under a relabelling of the coordinates
  that carries one density to the other.
* `abs_boxCov_fatCore_outer_le`: the same decay for a pickup of a fat core of `r_core + 1`
  innermost layers behind `n + 2` layers, on the flat box of all the `n + 3 + r_core` layers.

## How it meets the other roots

Root 916 proves that the conditional mean of a centre pickup given the outermost layer is
Lipschitz with the constant `L_eff = L_G ℓ chainSlopeConst κ ℓ 1 n / κ`, and that the marginal
of that layer is midpoint convex with the modulus `κ`; its expectation identity is the tower at
the test function `1`. Root 865 bounds the variance of a Lipschitz function under a midpoint
convex density by the square of the constant over the modulus. Here the two are joined by the
tower at a general test function: the covariance of the centre pickup with an outer pickup is
the covariance, under the marginal of the outermost layer, of the conditional mean with the
outer pickup, and the square of a covariance is at most the product of the two variances.
The bounds of roots 1051, 1057 and 1178 of the covariance of two kernel forces pair a bound of
the conditional mean in the supremum norm with the supremum of the other force; the bound here
pairs two variances, so it is of the order of the product of the two Lipschitz constants over
the modulus.

## Its strength

The statements are about one flat box with one density: a chain of layers on which the density
is midpoint convex. No lattice object is named here. The pickup of the outer side is a function
of the outermost layer of the chain alone.

## The domain of the theorems

`a < b` are the ends of the box, `D k` the dimension of the layer `k` (the layer `0` is the
outermost one), `A k` couples the layer `k + 1` to the layer `k`, `B t` is the potential of the
exterior on the layer `0`, `J` the own potential of the centre.
-/

set_option autoImplicit false

namespace Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

open private flatSplitOutVec_succ_append_oscm fin_append_castAdd_natAdd_oscm
  continuous_flatSplitOutVec_pair_oscm from
  Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

noncomputable section

/-! ## Section 0 (`BCO0`). The outermost layer of a flat vector -/

/-- **`BCO0` (`flatOuter`).** The coordinates of the layer `0` (the outermost layer) of a flat
    vector of the layers `0, …, K`. -/
def flatOuter (D : ℕ → ℕ) : (K : ℕ) → (Fin (flatDim D K) → ℝ) → Fin (D 0) → ℝ
  | 0 => fun z ↦ z
  | K + 1 => fun z ↦ flatOuter D K (flatTail D K z)

/-- **`BCO0` (`continuous_flatOuter`).** The outermost layer is continuous. -/
theorem continuous_flatOuter (D : ℕ → ℕ) : ∀ K : ℕ, Continuous (flatOuter D K)
  | 0 => by
      change Continuous fun z : Fin (flatDim D 0) → ℝ ↦ z
      exact continuous_id
  | K + 1 => by
      change Continuous fun z : Fin (flatDim D (K + 1)) → ℝ ↦
        flatOuter D K (flatTail D K z)
      exact (continuous_flatOuter D K).comp (continuous_flatTail D K)

/-- **`BCO0` (`flatOuter_succ_append`).** The outermost layer of an appended vector. -/
theorem flatOuter_succ_append (D : ℕ → ℕ) (K : ℕ) (y : Fin (D (K + 1)) → ℝ)
    (w : Fin (flatDim D K) → ℝ) :
    flatOuter D (K + 1) (Fin.append y w) = flatOuter D K w := by
  change flatOuter D K (flatTail D K (Fin.append y w)) = flatOuter D K w
  rw [flatTail_append]

/-- **`BCO0` (`flatOuter_flatSplitOutVec`).** The outermost layer of a vector that is split into
    the inner layers `w` and the outermost layer `x₀` is `x₀`. -/
theorem flatOuter_flatSplitOutVec (D : ℕ → ℕ) :
    ∀ (m : ℕ) (w : Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ) (x₀ : Fin (D 0) → ℝ),
      flatOuter D (m + 1) (flatSplitOutVec D m w x₀) = x₀
  | 0, w, x₀ => by
      change flatOuter D 0 (flatTail D 0 (Fin.append w x₀)) = x₀
      exact congrArg (flatOuter D 0) (flatTail_append D 0 w x₀)
  | m + 1, w, x₀ => by
      have hw : Fin.append (flatHead (fun k ↦ D (k + 1)) (m + 1) w)
          (flatTail (fun k ↦ D (k + 1)) m w) = w := fin_append_castAdd_natAdd_oscm w
      rw [← hw, flatSplitOutVec_succ_append_oscm, flatOuter_succ_append]
      exact flatOuter_flatSplitOutVec D m _ x₀

/-! ## Section 1 (`BCO1`, `BCO2`). The tower with a test function of the outermost layer -/

/-- **`BCO1` (`boxProbExpect_outer_eq`).** The box mean of a function of the outermost layer is
    its mean under the marginal of that layer. -/
theorem boxProbExpect_outer_eq {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (m : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < m + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    {J : (Fin (D (m + 1)) → ℝ) → ℝ} (hJ : Continuous J)
    {h : (Fin (D 0) → ℝ) → ℝ} (hh : Continuous h) :
    boxProbExpect (flatDim D (m + 1)) a b
        (fun z ↦ J (flatHead D (m + 1) z) + flatLayeredDensity D A B (m + 1) t z)
        (fun z ↦ h (flatOuter D (m + 1) z)) =
      boxProbExpect (D 0) a b (outerShellMarginalNegLog D a b A B t m J) h := by
  let D_in : ℕ → ℕ := fun k ↦ D (k + 1)
  let Φ_tot : (Fin (flatDim D (m + 1)) → ℝ) → ℝ :=
    fun z ↦ J (flatHead D (m + 1) z) + flatLayeredDensity D A B (m + 1) t z
  have hΦ_tot_c : Continuous Φ_tot :=
    (hJ.comp (continuous_flatHead D (m + 1))).add
      (continuous_flatLayeredDensity hBc (m + 1) hAc)
  have hΦ_pair_c : Continuous (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim D_in m) → ℝ) ↦
      Φ_tot (flatSplitOutVec D m p.2 p.1)) :=
    hΦ_tot_c.comp (continuous_flatSplitOutVec_pair_oscm D m)
  have hslice_c : ∀ x₀ : Fin (D 0) → ℝ,
      Continuous fun w : Fin (flatDim D_in m) → ℝ ↦ Φ_tot (flatSplitOutVec D m w x₀) :=
    fun x₀ ↦ hΦ_pair_c.comp (continuous_const.prodMk continuous_id)
  have hexp_tot_c : Continuous (fun z ↦ Real.exp (-Φ_tot z)) :=
    Real.continuous_exp.comp hΦ_tot_c.neg
  have hnum_tot_c : Continuous (fun z ↦ h (flatOuter D (m + 1) z) * Real.exp (-Φ_tot z)) :=
    (hh.comp (continuous_flatOuter D (m + 1))).mul hexp_tot_c
  have hden_split := boxIterIntegral_flatSplitOut_eq hlt.le D m hexp_tot_c
  have hnum_split := boxIterIntegral_flatSplitOut_eq hlt.le D m hnum_tot_c
  have hden_pt : ∀ x₀ : Fin (D 0) → ℝ,
      Real.exp (-outerShellMarginalNegLog D a b A B t m J x₀) =
        boxIterIntegral (flatDim D_in m) a b
          (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) := fun x₀ ↦
    exp_neg_boxMarginalNegLog hlt (flatDim D_in m) x₀ (hslice_c x₀)
  have hnum_pt : ∀ x₀ : Fin (D 0) → ℝ,
      h x₀ * Real.exp (-outerShellMarginalNegLog D a b A B t m J x₀) =
        boxIterIntegral (flatDim D_in m) a b
          (fun w ↦ h (flatOuter D (m + 1) (flatSplitOutVec D m w x₀)) *
            Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) := fun x₀ ↦ by
    rw [hden_pt x₀]
    have heq : (fun w : Fin (flatDim D_in m) → ℝ ↦
          h (flatOuter D (m + 1) (flatSplitOutVec D m w x₀)) *
            Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
        fun w ↦ h x₀ * Real.exp (-Φ_tot (flatSplitOutVec D m w x₀)) := by
      funext w
      rw [flatOuter_flatSplitOutVec]
    rw [heq]
    exact (boxIterIntegral_const_mul' hlt.le (flatDim D_in m) (h x₀)
      (Real.continuous_exp.comp (hslice_c x₀).neg)).symm
  change boxProbExpect (flatDim D (m + 1)) a b Φ_tot (fun z ↦ h (flatOuter D (m + 1) z)) =
    boxProbExpect (D 0) a b (outerShellMarginalNegLog D a b A B t m J) h
  unfold boxProbExpect
  rw [hnum_split, hden_split]
  congr 1
  · exact (congrArg (boxIterIntegral (D 0) a b) (funext hnum_pt)).symm
  · exact (congrArg (boxIterIntegral (D 0) a b) (funext hden_pt)).symm

private lemma ratio_mul_cancel_bco (N Z e hx : ℝ) (hZ : Z ≠ 0) :
    (N / Z * hx) * (e * Z) = (hx * e) * N := by
  have h1 : (N / Z * hx) * (e * Z) = (hx * e) * N * (Z / Z) := by ring
  rw [h1, div_self hZ, mul_one]

/-- **`BCO2` (`boxProbExpect_centre_mul_outer_eq`).** THE TOWER WITH A TEST FUNCTION. The box
    mean of the product of a centre pickup `G` and a function `h` of the outermost layer is the
    mean, under the marginal of the outermost layer, of the conditional mean of `G` given that
    layer times `h`. -/
theorem boxProbExpect_centre_mul_outer_eq {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (m : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < m + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    {J G : (Fin (D (m + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    {h : (Fin (D 0) → ℝ) → ℝ} (hh : Continuous h) :
    boxProbExpect (flatDim D (m + 1)) a b
        (fun z ↦ J (flatHead D (m + 1) z) + flatLayeredDensity D A B (m + 1) t z)
        (fun z ↦ G (flatHead D (m + 1) z) * h (flatOuter D (m + 1) z)) =
      boxProbExpect (D 0) a b (outerShellMarginalNegLog D a b A B t m J)
        (fun x₀ ↦ outerShellCondMean D a b A m J G x₀ * h x₀) := by
  let D_in : ℕ → ℕ := fun k ↦ D (k + 1)
  let Φ_tot : (Fin (flatDim D (m + 1)) → ℝ) → ℝ :=
    fun z ↦ J (flatHead D (m + 1) z) + flatLayeredDensity D A B (m + 1) t z
  have hΦ_tot_c : Continuous Φ_tot :=
    (hJ.comp (continuous_flatHead D (m + 1))).add
      (continuous_flatLayeredDensity hBc (m + 1) hAc)
  have hΦ_pair_c : Continuous (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim D_in m) → ℝ) ↦
      Φ_tot (flatSplitOutVec D m p.2 p.1)) :=
    hΦ_tot_c.comp (continuous_flatSplitOutVec_pair_oscm D m)
  have hslice_c : ∀ x₀ : Fin (D 0) → ℝ,
      Continuous fun w : Fin (flatDim D_in m) → ℝ ↦ Φ_tot (flatSplitOutVec D m w x₀) :=
    fun x₀ ↦ hΦ_pair_c.comp (continuous_const.prodMk continuous_id)
  have hexp_tot_c : Continuous (fun z ↦ Real.exp (-Φ_tot z)) :=
    Real.continuous_exp.comp hΦ_tot_c.neg
  have hnum_tot_c : Continuous (fun z ↦
      (G (flatHead D (m + 1) z) * h (flatOuter D (m + 1) z)) * Real.exp (-Φ_tot z)) :=
    ((hG.comp (continuous_flatHead D (m + 1))).mul
      (hh.comp (continuous_flatOuter D (m + 1)))).mul hexp_tot_c
  have hden_split := boxIterIntegral_flatSplitOut_eq hlt.le D m hexp_tot_c
  have hnum_split := boxIterIntegral_flatSplitOut_eq hlt.le D m hnum_tot_c
  have hden_pt : ∀ x₀ : Fin (D 0) → ℝ,
      Real.exp (-outerShellMarginalNegLog D a b A B t m J x₀) =
        boxIterIntegral (flatDim D_in m) a b
          (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) := fun x₀ ↦
    exp_neg_boxMarginalNegLog hlt (flatDim D_in m) x₀ (hslice_c x₀)
  have hnum_pt : ∀ x₀ : Fin (D 0) → ℝ,
      (outerShellCondMean D a b A m J G x₀ * h x₀) *
          Real.exp (-outerShellMarginalNegLog D a b A B t m J x₀) =
        boxIterIntegral (flatDim D_in m) a b
          (fun w ↦ (G (flatHead D (m + 1) (flatSplitOutVec D m w x₀)) *
              h (flatOuter D (m + 1) (flatSplitOutVec D m w x₀))) *
            Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) := fun x₀ ↦ by
    rw [hden_pt x₀]
    let Φ_in : (Fin (flatDim D_in m) → ℝ) → ℝ := fun w ↦
      J (flatHead D_in m w) +
        flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w
    have hΦ_in_c : Continuous Φ_in := by
      have heq : Φ_in = fun w ↦ Φ_tot (flatSplitOutVec D m w x₀) - B t x₀ := by
        funext w
        obtain ⟨hh', hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w x₀ x₀
        dsimp [Φ_tot, Φ_in]
        rw [hh', hl]; ring
      rw [heq]
      exact (hslice_c x₀).sub continuous_const
    have hZ_in_pos : 0 < boxIterIntegral (flatDim D_in m) a b (fun w ↦ Real.exp (-Φ_in w)) :=
      boxPartition_pos hlt hΦ_in_c
    have hden_fac : boxIterIntegral (flatDim D_in m) a b
          (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
        Real.exp (-B t x₀) *
          boxIterIntegral (flatDim D_in m) a b (fun w ↦ Real.exp (-Φ_in w)) := by
      have heq : (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
          fun w ↦ Real.exp (-B t x₀) * Real.exp (-Φ_in w) := by
        funext w
        obtain ⟨hh', hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w x₀ x₀
        dsimp [Φ_tot, Φ_in]
        rw [hh', hl, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact boxIterIntegral_const_mul' hlt.le (flatDim D_in m) (Real.exp (-B t x₀))
        (Real.continuous_exp.comp hΦ_in_c.neg)
    have hnum_fac : boxIterIntegral (flatDim D_in m) a b
          (fun w ↦ (G (flatHead D (m + 1) (flatSplitOutVec D m w x₀)) *
              h (flatOuter D (m + 1) (flatSplitOutVec D m w x₀))) *
            Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
        (h x₀ * Real.exp (-B t x₀)) *
          boxIterIntegral (flatDim D_in m) a b
            (fun w ↦ G (flatHead D_in m w) * Real.exp (-Φ_in w)) := by
      have heq : (fun w ↦ (G (flatHead D (m + 1) (flatSplitOutVec D m w x₀)) *
              h (flatOuter D (m + 1) (flatSplitOutVec D m w x₀))) *
            Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
          fun w ↦ (h x₀ * Real.exp (-B t x₀)) *
            (G (flatHead D_in m w) * Real.exp (-Φ_in w)) := by
        funext w
        obtain ⟨hh', hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w x₀ x₀
        rw [flatOuter_flatSplitOutVec]
        dsimp [Φ_tot, Φ_in]
        rw [hh', hl]
        have hexp : Real.exp (-(J (flatHead D_in m w) +
              (flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w +
                B t x₀))) =
            Real.exp (-B t x₀) * Real.exp (-Φ_in w) := by
          dsimp [Φ_in]; rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [heq]
      exact boxIterIntegral_const_mul' hlt.le (flatDim D_in m) (h x₀ * Real.exp (-B t x₀))
        ((hG.comp (continuous_flatHead D_in m)).mul (Real.continuous_exp.comp hΦ_in_c.neg))
    rw [hden_fac, hnum_fac]
    have hμ : outerShellCondMean D a b A m J G x₀ =
        boxIterIntegral (flatDim D_in m) a b
            (fun w ↦ G (flatHead D_in m w) * Real.exp (-Φ_in w)) /
          boxIterIntegral (flatDim D_in m) a b (fun w ↦ Real.exp (-Φ_in w)) := rfl
    rw [hμ]
    exact ratio_mul_cancel_bco _ _ _ _ hZ_in_pos.ne'
  change boxProbExpect (flatDim D (m + 1)) a b Φ_tot
      (fun z ↦ G (flatHead D (m + 1) z) * h (flatOuter D (m + 1) z)) =
    boxProbExpect (D 0) a b (outerShellMarginalNegLog D a b A B t m J)
      (fun x₀ ↦ outerShellCondMean D a b A m J G x₀ * h x₀)
  unfold boxProbExpect
  rw [hnum_split, hden_split]
  congr 1
  · exact (congrArg (boxIterIntegral (D 0) a b) (funext hnum_pt)).symm
  · exact (congrArg (boxIterIntegral (D 0) a b) (funext hden_pt)).symm

/-! ## Section 2 (`BCO3`). The covariance of two Lipschitz functions under a midpoint convex
density -/

/-- **`BCO3` (`boxProbExpect_centred_mul_eq`).** The box mean of `(u - c) (v - d)`. -/
theorem boxProbExpect_centred_mul_eq {D : ℕ} {a b : ℝ} (hlt : a < b)
    {W u v : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hu : Continuous u) (hv : Continuous v)
    (c d : ℝ) :
    boxProbExpect D a b W (fun x ↦ (u x - c) * (v x - d)) =
      boxProbExpect D a b W (fun x ↦ u x * v x) - c * boxProbExpect D a b W v -
        d * boxProbExpect D a b W u + c * d := by
  have h1 : (fun x : Fin D → ℝ ↦ (u x - c) * (v x - d)) =
      fun x ↦ (u x * v x + (-c) * v x) + ((-d) * u x + c * d) := by
    funext x; ring
  rw [h1, boxProbExpect_add (φ := fun x ↦ u x * v x + (-c) * v x)
      (ψ := fun x ↦ (-d) * u x + c * d) hW
      ((hu.mul hv).add (continuous_const.mul hv))
      ((continuous_const.mul hu).add continuous_const),
    boxProbExpect_add (φ := fun x ↦ u x * v x) (ψ := fun x ↦ (-c) * v x) hW (hu.mul hv)
      (continuous_const.mul hv),
    boxProbExpect_add (φ := fun x ↦ (-d) * u x) (ψ := fun _ ↦ c * d) hW
      (continuous_const.mul hu) continuous_const,
    boxProbExpect_const_mul hW hv (-c), boxProbExpect_const_mul hW hu (-d),
    boxProbExpect_const hlt hW (c * d)]
  ring

/-- **`BCO3` (`abs_boxProbExpect_cov_le_of_lipschitz`).** Under a density that is midpoint
    convex with the modulus `κ` on the box, the covariance of two continuous functions that are
    Lipschitz on the box with the constants `L₁` and `L₂` is at most `L₁ L₂ / κ`. -/
theorem abs_boxProbExpect_cov_le_of_lipschitz {D : ℕ} {a b κ L₁ L₂ : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {W u v : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hu : Continuous u) (hv : Continuous v)
    (hW_sc : MidConvexOn D a b W κ)
    (hu_lip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |u x - u y| ≤ L₁ * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hv_lip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |v x - v y| ≤ L₂ * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D a b W (fun x ↦ u x * v x) -
        boxProbExpect D a b W u * boxProbExpect D a b W v| ≤ L₁ * L₂ / κ := by
  have hvar : ∀ {L : ℝ} {f : (Fin D → ℝ) → ℝ}, 0 ≤ L → Continuous f →
      (∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
        |f x - f y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) →
      boxProbExpect D a b W (fun x ↦ (f x - boxProbExpect D a b W f) ^ 2) ≤ L ^ 2 / κ := by
    intro L f hL hf hf_lip
    have h865 := boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hW hf hW_sc hf_lip
    have hsq : (fun x : Fin D → ℝ ↦ (f x - boxProbExpect D a b W f) ^ 2) =
        fun x ↦ (f x - boxProbExpect D a b W f) * (f x - boxProbExpect D a b W f) := by
      funext x; ring
    have hff : (fun x : Fin D → ℝ ↦ f x * f x) = fun x ↦ f x ^ 2 := by
      funext x; ring
    rw [hsq, boxProbExpect_centred_mul_eq hlt hW hf hf, hff]
    linarith [h865, sq (boxProbExpect D a b W f)]
  have hcov : boxProbExpect D a b W
        (fun x ↦ (u x - boxProbExpect D a b W u) * (v x - boxProbExpect D a b W v)) =
      boxProbExpect D a b W (fun x ↦ u x * v x) -
        boxProbExpect D a b W u * boxProbExpect D a b W v := by
    rw [boxProbExpect_centred_mul_eq hlt hW hu hv]
    ring
  have hcs : (boxProbExpect D a b W
        (fun x ↦ (u x - boxProbExpect D a b W u) * (v x - boxProbExpect D a b W v))) ^ 2 ≤
      boxProbExpect D a b W (fun x ↦ (u x - boxProbExpect D a b W u) ^ 2) *
        boxProbExpect D a b W (fun x ↦ (v x - boxProbExpect D a b W v) ^ 2) :=
    boxProbExpect_mul_sq_le hlt hW (u := fun x ↦ u x - boxProbExpect D a b W u)
      (v := fun x ↦ v x - boxProbExpect D a b W v) (hu.sub continuous_const)
      (hv.sub continuous_const)
  have hvu := hvar hL₁ hu hu_lip
  have hvv := hvar hL₂ hv hv_lip
  have hvv_nn : 0 ≤ boxProbExpect D a b W (fun x ↦ (v x - boxProbExpect D a b W v) ^ 2) :=
    boxProbExpect_nonneg hlt hW ((hv.sub continuous_const).pow 2) (fun x _ ↦ sq_nonneg _)
  have hL₁κ : 0 ≤ L₁ ^ 2 / κ := div_nonneg (sq_nonneg _) hκ.le
  have hprod : boxProbExpect D a b W (fun x ↦ (u x - boxProbExpect D a b W u) ^ 2) *
        boxProbExpect D a b W (fun x ↦ (v x - boxProbExpect D a b W v) ^ 2) ≤
      (L₁ ^ 2 / κ) * (L₂ ^ 2 / κ) := mul_le_mul hvu hvv hvv_nn hL₁κ
  have hsq_le : (boxProbExpect D a b W (fun x ↦ u x * v x) -
        boxProbExpect D a b W u * boxProbExpect D a b W v) ^ 2 ≤ (L₁ * L₂ / κ) ^ 2 := by
    rw [← hcov]
    have heq : (L₁ * L₂ / κ) ^ 2 = (L₁ ^ 2 / κ) * (L₂ ^ 2 / κ) := by
      ring
    rw [heq]
    exact hcs.trans hprod
  exact abs_le_of_sq_le_sq hsq_le (div_nonneg (mul_nonneg hL₁ hL₂) hκ.le)

/-! ## Section 3 (`BCO4`). The decay of the box covariance through the layers -/

/-- **`BCO4` (`abs_boxCov_centre_outer_le`).** THE DECAY OF THE BOX COVARIANCE THROUGH THE
    LAYERS. On a chain of the layers `0, …, n + 2` whose density is midpoint convex with the
    modulus `κ` and whose couplings are cross-Lipschitz with the constant `ℓ`: the covariance of
    an `L_G`-Lipschitz pickup of the centre (the layer `n + 2`) with an `L_H`-Lipschitz pickup
    of the outermost layer is at most `(L_G ℓ chainSlopeConst κ ℓ 1 n / κ) L_H / κ`. -/
theorem abs_boxCov_centre_outer_le {D : ℕ → ℕ} {a b κ ℓ L_G L_H : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLG : 0 ≤ L_G) (hLH : 0 ≤ L_H)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (n : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < n + 2, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < n + 2, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J G : (Fin (D (n + 2)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hfull : FlatChainConvex D a b κ A B t (n + 2) J)
    (hG_lip : ∀ x y : Fin (D (n + 2)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D (n + 2)), (x i - y i) ^ 2))
    {H : (Fin (D 0) → ℝ) → ℝ} (hH : Continuous H)
    (hH_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |H x - H y| ≤ L_H * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D (n + 2)) a b
          (fun z ↦ J (flatHead D (n + 2) z) + flatLayeredDensity D A B (n + 2) t z)
          (fun z ↦ G (flatHead D (n + 2) z) * H (flatOuter D (n + 2) z)) -
        boxProbExpect (flatDim D (n + 2)) a b
            (fun z ↦ J (flatHead D (n + 2) z) + flatLayeredDensity D A B (n + 2) t z)
            (fun z ↦ G (flatHead D (n + 2) z)) *
          boxProbExpect (flatDim D (n + 2)) a b
            (fun z ↦ J (flatHead D (n + 2) z) + flatLayeredDensity D A B (n + 2) t z)
            (fun z ↦ H (flatOuter D (n + 2) z))| ≤
      (L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ) * L_H / κ := by
  obtain ⟨hW_c, hW_sc, _, hexp_G⟩ :=
    outerShellCondMean_midConvex_and_expect_eq hlt hκ (n + 1) hBc hAc hJ hG hfull
  obtain ⟨hμ_c, hμ_lip, _, _⟩ := outerShellCondMean_lipschitz_and_subgaussian_sq_mgf
    hlt hκ hℓ hLG n hBc hAc hX hJ hG hfull hG_lip
  have hLeff_nn : 0 ≤ L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ := by
    have hcs := chainSlopeConst_nonneg hκ hℓ zero_le_one n
    positivity
  have hGH := boxProbExpect_centre_mul_outer_eq hlt (n + 1) hBc hAc hJ hG hH
  have hH' := boxProbExpect_outer_eq hlt (n + 1) hBc hAc hJ hH
  have hmain := abs_boxProbExpect_cov_le_of_lipschitz hlt hκ hLeff_nn hLH hW_c hμ_c hH
    hW_sc hμ_lip hH_lip
  have key : ∀ X Y Z X' Y' Z' C : ℝ, X = X' → Y' = Y → Z = Z' →
      |X' - Y' * Z'| ≤ C → |X - Y * Z| ≤ C := by
    intro X Y Z X' Y' Z' C h1 h2 h3 hC
    rw [h1, ← h2, h3]
    exact hC
  exact key _ _ _ _ _ _ _ hGH hexp_G hH' hmain

/-- **`BCO4` (`boxProbExpect_eq_of_reindex_density`).** The box mean under a relabelling of the
    coordinates that carries one density to the other. -/
theorem boxProbExpect_eq_of_reindex_density {a b : ℝ} (hab : a ≤ b) {D₁ D₂ : ℕ}
    (e : Fin D₁ ≃ Fin D₂) {W₁ : (Fin D₁ → ℝ) → ℝ} {W₂ : (Fin D₂ → ℝ) → ℝ}
    (hW : ∀ x : Fin D₁ → ℝ, W₁ x = W₂ (fun j ↦ x (e.symm j)))
    (hW₂ : Continuous W₂) {φ : (Fin D₁ → ℝ) → ℝ} (hφ : Continuous φ) :
    boxProbExpect D₁ a b W₁ φ =
      boxProbExpect D₂ a b W₂ (fun z ↦ φ (fun i ↦ z (e i))) := by
  have hφ₂ : Continuous fun z : Fin D₂ → ℝ ↦ φ (fun i ↦ z (e i)) :=
    hφ.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have h := boxProbExpect_reindex hab e hW₂ hφ₂
  have hW' : W₁ = fun x : Fin D₁ → ℝ ↦ W₂ (fun j ↦ x (e.symm j)) := funext hW
  have hφ' : φ = fun x : Fin D₁ → ℝ ↦
      (fun z : Fin D₂ → ℝ ↦ φ (fun i ↦ z (e i))) (fun j ↦ x (e.symm j)) := by
    funext x
    change φ x = φ (fun i ↦ x (e.symm (e i)))
    congr 1
    funext i
    rw [e.symm_apply_apply]
  exact (congrArg₂ (fun (W' φ' : (Fin D₁ → ℝ) → ℝ) ↦ boxProbExpect D₁ a b W' φ')
    hW' hφ').trans h

/-- **`BCO4` (`abs_boxCov_fatCore_outer_le`).** THE DECAY OF THE BOX COVARIANCE BEHIND A FAT
    CORE. On a chain of the layers `0, …, n + 2 + r_core` whose density is midpoint convex with
    the modulus `κ` and whose first `n + 2` couplings are cross-Lipschitz with the constant `ℓ`:
    the covariance, on the flat box of all the layers, of an `L_G`-Lipschitz pickup of the fat
    core (the `r_core + 1` innermost layers) with an `L_H`-Lipschitz pickup of the outermost
    layer is at most `(L_G ℓ chainSlopeConst κ ℓ 1 n / κ) L_H / κ`. -/
theorem abs_boxCov_fatCore_outer_le
    {D : ℕ → ℕ} {a b κ ℓ L_G L_H : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLG : 0 ≤ L_G) (hLH : 0 ≤ L_H)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (n r_core : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < n + 2 + r_core,
      Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
    (hX : ∀ k < n + 2, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J : (Fin (D (n + 2 + r_core)) → ℝ) → ℝ} (hJ : Continuous J)
    (hfull : FlatChainConvex D a b κ A B t (n + 2 + r_core) J)
    {G_core : (Fin (coalesceFatDim D (n + 1) r_core (n + 2)) → ℝ) → ℝ}
    (hG : Continuous G_core)
    (hG_lip : ∀ x y : Fin (coalesceFatDim D (n + 1) r_core (n + 2)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G_core x - G_core y| ≤ L_G * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {H : (Fin (D 0) → ℝ) → ℝ} (hH : Continuous H)
    (hH_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |H x - H y| ≤ L_H * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D (n + 2 + r_core)) a b
          (fun z ↦ J (flatHead D (n + 2 + r_core) z) +
            flatLayeredDensity D A B (n + 2 + r_core) t z)
          (fun z ↦
            G_core (flatHead (coalesceFatDim D (n + 1) r_core) (n + 2)
                (fun idx ↦ z (coalesceFatEquiv D (n + 1) r_core idx))) *
              H (flatOuter (coalesceFatDim D (n + 1) r_core) (n + 2)
                (fun idx ↦ z (coalesceFatEquiv D (n + 1) r_core idx)))) -
        boxProbExpect (flatDim D (n + 2 + r_core)) a b
            (fun z ↦ J (flatHead D (n + 2 + r_core) z) +
              flatLayeredDensity D A B (n + 2 + r_core) t z)
            (fun z ↦
              G_core (flatHead (coalesceFatDim D (n + 1) r_core) (n + 2)
                (fun idx ↦ z (coalesceFatEquiv D (n + 1) r_core idx)))) *
          boxProbExpect (flatDim D (n + 2 + r_core)) a b
            (fun z ↦ J (flatHead D (n + 2 + r_core) z) +
              flatLayeredDensity D A B (n + 2 + r_core) t z)
            (fun z ↦
              H (flatOuter (coalesceFatDim D (n + 1) r_core) (n + 2)
                (fun idx ↦ z (coalesceFatEquiv D (n + 1) r_core idx))))| ≤
      (L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ) * L_H / κ := by
  obtain ⟨hdens, hcont, hconv, hX_fat, _⟩ :=
    coalesceFat_density_and_convex_preserve (κ := κ) (ℓ := ℓ) hlt.le
      (A := A) (B := B) (t := t) (n + 1) r_core (J := J)
  obtain ⟨hJf_c, hAf_c⟩ := hcont ⟨hJ, hAc⟩
  have hfull_fat := hconv hfull
  have hΦ_c : Continuous (fun z : Fin (flatDim D (n + 2 + r_core)) → ℝ ↦
      J (flatHead D (n + 2 + r_core) z) + flatLayeredDensity D A B (n + 2 + r_core) t z) :=
    (hJ.comp (continuous_flatHead D (n + 2 + r_core))).add
      (continuous_flatLayeredDensity hBc (n + 2 + r_core) hAc)
  have hfat := abs_boxCov_centre_outer_le (D := coalesceFatDim D (n + 1) r_core)
    (A := coalesceFatCoupling D A (n + 1) r_core) (B := B) (t := t)
    hlt hκ hℓ hLG hLH n hBc hAf_c (hX_fat hX hℓ) hJf_c hG hfull_fat hG_lip hH hH_lip
  have hGc : Continuous fun z_c : Fin (flatDim (coalesceFatDim D (n + 1) r_core) (n + 2)) → ℝ ↦
      G_core (flatHead (coalesceFatDim D (n + 1) r_core) (n + 2) z_c) :=
    hG.comp (continuous_flatHead (coalesceFatDim D (n + 1) r_core) (n + 2))
  have hHc : Continuous fun z_c : Fin (flatDim (coalesceFatDim D (n + 1) r_core) (n + 2)) → ℝ ↦
      H (flatOuter (coalesceFatDim D (n + 1) r_core) (n + 2) z_c) :=
    hH.comp (continuous_flatOuter (coalesceFatDim D (n + 1) r_core) (n + 2))
  have e1 := boxProbExpect_eq_of_reindex_density hlt.le (coalesceFatEquiv D (n + 1) r_core)
    (W₂ := fun z ↦ J (flatHead D (n + 2 + r_core) z) +
      flatLayeredDensity D A B (n + 2 + r_core) t z) hdens hΦ_c (hGc.mul hHc)
  have e2 := boxProbExpect_eq_of_reindex_density hlt.le (coalesceFatEquiv D (n + 1) r_core)
    (W₂ := fun z ↦ J (flatHead D (n + 2 + r_core) z) +
      flatLayeredDensity D A B (n + 2 + r_core) t z) hdens hΦ_c hGc
  have e3 := boxProbExpect_eq_of_reindex_density hlt.le (coalesceFatEquiv D (n + 1) r_core)
    (W₂ := fun z ↦ J (flatHead D (n + 2 + r_core) z) +
      flatLayeredDensity D A B (n + 2 + r_core) t z) hdens hΦ_c hHc
  have key : ∀ X Y Z X' Y' Z' C : ℝ, X = X' → Y = Y' → Z = Z' →
      |X - Y * Z| ≤ C → |X' - Y' * Z'| ≤ C := by
    intro X Y Z X' Y' Z' C h1 h2 h3 hC
    rw [← h1, ← h2, ← h3]
    exact hC
  exact key _ _ _ _ _ _ _ e1 e2 e3 hfat

end

end Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
