/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RetainedWilsonResponsesWithFixedLinks4D
import Aperanton.SparseWilsonCubeCorrelators4D
import Aperanton.UVCompositeOperatorLocalization4D

/-!
# Exterior response of the centered cube through the second block

Keep the exterior W while integrating the ball and the two retained
fields. The sum of the centered logarithms differentiates to the exact
thick annulus observable. The exponential moment keeps the absolute
value and the fourth power of the radius inside the microscopic insertion.
-/
namespace Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.SignedSourcesOfTwoWilsonBlocks4D Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayYangMillsDefs Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.SparseWilsonCubeCorrelators4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {n : ℕ} [NeZero n]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

def freeze (r : ℕ) (W U : Cfg(cube4 n)) : Cfg(cube4 n) :=
  patchBallLinks n r 0 (fun e ↦ U e.val) W

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NeZero n] in
theorem freeze_cont (r : ℕ) (W : Cfg(cube4 n)) : Continuous (freeze r W) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : ballLinkPred n r 0 e
  · simp only [freeze, patchBallLinks, h, ↓reduceDIte]
    exact continuous_apply e
  · simp only [freeze, patchBallLinks, h, ↓reduceDIte]
    exact continuous_const

omit [T2Space G] in
theorem freeze_integral (r : ℕ) (W : Cfg(cube4 n)) {f : Cfg(cube4 n) → ℝ}
    (hf : Continuous f) :
    (∫ U, f (freeze r W U) ∂linkHaar4D G (cube4 n)) =
      ∫ u, f (patchBallLinks n r 0 u W) ∂ballLinkHaar G n r 0 := by
  let p := ballLinkPred n r 0
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 n) ↦ G) p
  let ν : Measure ({e : Link4D (cube4 n) // ¬ p e} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hm : MeasurePreserving me (linkHaar4D G (cube4 n)) ((ballLinkHaar G n r 0).prod ν) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D (cube4 n) ↦ probHaar G) p
  have hp : MeasurePreserving (fun U : Cfg(cube4 n) ↦ fun e : Subtype p ↦ U e.val)
      (linkHaar4D G (cube4 n)) (ballLinkHaar G n r 0) :=
    measurePreserving_fst.comp hm
  have hc : Continuous (fun u : Subtype p → G ↦ patchBallLinks n r 0 u W) := by
    refine continuous_pi fun e ↦ ?_
    by_cases h : ballLinkPred n r 0 e
    · simp only [patchBallLinks, h, ↓reduceDIte]
      exact continuous_apply (⟨e, h⟩ : Subtype p)
    · simp only [patchBallLinks, h, ↓reduceDIte]
      exact continuous_const
  have hfc : Continuous (fun u : Subtype p → G ↦ f (patchBallLinks n r 0 u W)) := hf.comp hc
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hfc.aestronglyMeasurable]
  rfl

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

def ballLog (s : G → ℝ) (β a b : ℝ) (r : ℕ) (W : Cfg(cube4 n))
    (φ : Cfg(cube4 n) → ℝ) (t : ℝ) : ℝ :=
  Real.log (∫ Z, retain M (freeze r W) s a b (fine s β φ t) Z ∂linkHaar4D G L)

theorem ball_response (hs : Continuous s) (β a b : ℝ) (r : ℕ) (W : Cfg(cube4 n))
    {φ : Cfg(cube4 n) → ℝ} (hφ : Continuous φ) :
    HasDerivAt (ballLog M L s β a b r W φ) (ballCondExpect G s β n r 0 φ W) 0 := by
  have hp := freeze_cont r W
  have he (t : ℝ) : ballLog M L s β a b r W φ t =
      Real.log (expZ G (fun U ↦ wilsonAction4D s β (freeze r W U) + t * φ (freeze r W U))) :=
    congrArg Real.log (retain_mass M L hp hs a b (fine_cont hs β hφ t))
  have hd := hasDerivAt_log_expZ_tilt G
    ((continuous_wilsonAction4D_tilt G hs β).comp hp) (hφ.comp hp) 0
  rw [funext he]
  refine hd.congr_deriv ?_
  unfold expMean expZ ballCondExpect ballCondPartition
  simp only [Function.comp_apply, zero_mul, add_zero]
  have hw := continuous_wilsonBoltzmann4D G hs β (N := cube4 n)
  rw [← freeze_integral r W (f := fun U ↦ wilsonBoltzmann4D s β U * φ U) (hw.mul hφ),
    ← freeze_integral r W hw]
  rfl

/-- Reconstruct the actual ball expectation from the conditional means
at individual second fields, weighted by their unnormalized masses. -/
theorem ball_from_readout (hs : Continuous s) (β a b : ℝ) (r : ℕ) (W : Cfg(cube4 n))
    {φ : Cfg(cube4 n) → ℝ} (hφ : Continuous φ) :
    let w := retain M (freeze r W) s a b (fine s β φ 0) (L := L)
    (∫ Z, w Z * readout M L (freeze r W) s β a b φ 0 φ Z ∂linkHaar4D G L) /
        (∫ Z, w Z ∂linkHaar4D G L) = ballCondExpect G s β n r 0 φ W := by
  intro w
  have hp := freeze_cont r W
  have hpos (Z : Cfg L) : 0 < w Z := by
    unfold w
    rw [retain_partition M L hp hs β a b hφ]
    exact expZ_pos G ((base_cont M L hp hs β a b Z).add (continuous_const.mul (hφ.comp hp)))
  have hw : Continuous (fine s β φ 0) := fine_cont hs β hφ 0
  have hf : Continuous (fun U ↦ fine s β φ 0 U * φ U) := hw.mul hφ
  have he (Z : Cfg L) : w Z * readout M L (freeze r W) s β a b φ 0 φ Z =
      retain M (freeze r W) s a b (fun U ↦ fine s β φ 0 U * φ U) Z :=
    mul_div_cancel₀ _ (hpos Z).ne'
  simp_rw [he]
  unfold w
  rw [retain_mass M L hp hs a b hf, retain_mass M L hp hs a b hw,
    freeze_integral r W hf, freeze_integral r W hw]
  simp only [fine, zero_mul, add_zero]
  rfl

def annulusLog (s : G → ℝ) (β a b : ℝ) (R : ℕ) (W : Cfg(cube4 n)) (t : ℝ) : ℝ :=
  (1 / (R : ℝ)) * ∑ j : Fin R,
    (ballLog M L s β a b (R + j.val) W (plaqCubeCellField s 0) t -
      logMass M L s β a b (N := cube4 n) (plaqCubeCellField s 0) t)

theorem annulus_response (hs : Continuous s) (β a b : ℝ) (R : ℕ) (W : Cfg(cube4 n)) :
    HasDerivAt (annulusLog M L s β a b R W)
      (annulusCondCentred G s β n R (plaqCubeCellField s) 0 W) 0 := by
  have hφ := continuous_plaqCubeCellField hs (N := cube4 n) 0
  have hm := mass_response M L hs β a b hφ 0
  rw [twiceMean_eq M L hs β a b hφ 0 hφ] at hm
  simp only [zero_mul, add_zero] at hm
  exact (HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦
    (ball_response M L hs β a b (R + j.val) W hφ).sub hm)).const_mul (1 / (R : ℝ))

/-- Unit susceptibility at most, uniformly in every exterior and retained field. -/
theorem cube_readout_slope {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β a b : ℝ) (r : ℕ) (W : Cfg(cube4 n)) (t : ℝ) (Z : Cfg L) :
    let φ := plaqCubeCellField F.wilsonPlaq (N := cube4 n) 0
    deriv (fun u ↦ readout M L (freeze r W) F.wilsonPlaq β a b φ u φ Z -
      ymExpect4D G F.wilsonPlaq β (cube4 n) φ) t ∈ Set.Icc 0 1 := by
  intro φ
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hφ : Continuous φ := continuous_plaqCubeCellField hs 0
  have hb := abs_wilsonPlaq_le_and_one_pos F
  have hc : ∀ U, |φ U - 0| ≤ 1 := by
    intro U
    rw [sub_zero]
    exact abs_plaqCubeCellField_le _ hb.1 hb.2 0 U
  rw [deriv_sub_const]
  simpa only [one_pow] using
    readout_slope M L (freeze_cont r W) hs β a b hφ hc t Z

/-- The full R⁴ exponential insertion, with the nonlinearities taken before averaging. -/
theorem annulus_mgf {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β a b c : ℝ) (R : ℕ) (n : ℕ) [NeZero n] :
    twiceMean M L F.wilsonPlaq β a b (N := cube4 n) (plaqCubeCellField F.wilsonPlaq 0) 0
      (fun W ↦ Real.exp (c * (R : ℝ)^4 *
        |deriv (annulusLog M L F.wilsonPlaq β a b R W) 0|)) =
      ymExpect4D G F.wilsonPlaq β (cube4 n) (annulusIntegrand F n β c R) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have ha : Continuous (annulusIntegrand F n β c R) :=
    (continuous_const.mul (continuous_annulusCondCentred G hs β (R := R)
      (continuous_plaqCubeCellField hs) 0).abs).rexp
  have he (W : Cfg(cube4 n)) :
      Real.exp (c * (R : ℝ)^4 * |deriv (annulusLog M L F.wilsonPlaq β a b R W) 0|) =
        annulusIntegrand F n β c R W := by
    rw [(annulus_response M L hs β a b R W).deriv]
    rfl
  simp_rw [he]
  rw [twiceMean_eq M L hs β a b (continuous_plaqCubeCellField hs 0) 0 ha]
  simp only [zero_mul, add_zero]
  rfl

end
end Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D
