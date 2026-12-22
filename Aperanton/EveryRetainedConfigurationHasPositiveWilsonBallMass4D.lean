/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D

/-!
# From a sparse configuration to every ball about it

Openness of the fixed sparse event puts a neighbourhood of the original
interior links inside each retained fibre. Thus a retained sample sees
the actual conditional means at every radius in the annulus.
-/
namespace Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem sparse_open {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε : ℝ) (r k : ℕ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    IsOpen (sparse F ε r k N) := by
  unfold sparse
  rw [isOpen_compl_iff]
  refine isClosed_biUnion_finset fun S _ ↦ ?_
  have he : roughPlaqAnimalEvent4D F ε S =
      ⋂ p ∈ S, {U : Link4D N → G |
        ε ≤ (d:ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} := by
    ext U
    simp [roughPlaqAnimalEvent4D]
  rw [he]
  exact isClosed_biInter fun p _ ↦ isClosed_le continuous_const
    (continuous_const.sub ((continuous_charPlaq G F.rep).comp
      (continuous_plaquetteHolonomy4D G p)))

theorem fibre_mass_pos (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : IsOpen S) {W : Ω} (hW : W ∈ S) :
    0 < ballCondExpect G s β M r 0 (S.indicator fun _ ↦ 1) W := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  have : Measure.IsOpenPosMeasure (ballLinkHaar G M r 0) := by
    unfold ballLinkHaar
    infer_instance
  let P := fun u ↦ patchBallLinks M r 0 u W
  let w := fun u ↦ wilsonBoltzmann4D s β (P u)
  have hp : Continuous P := patch_continuous r W
  have hw : Continuous w := (continuous_wilsonBoltzmann4D G hs β).comp hp
  have ho : IsOpen (P ⁻¹' S) := hS.preimage hp
  have hn : (P ⁻¹' S).Nonempty := by
    refine ⟨fun e ↦ W e.val, ?_⟩
    have he : P (fun e ↦ W e.val) = W := by
      funext e
      simp [P, patchBallLinks]
    rw [Set.mem_preimage, he]
    exact hW
  have he : (fun u ↦ w u * S.indicator (fun _ ↦ (1:ℝ)) (P u)) = (P ⁻¹' S).indicator w := by
    funext u
    by_cases h : P u ∈ S <;> simp [Set.indicator, h]
  refine div_pos ?_ (ballCondPartition_pos G hs β M r 0 W)
  change 0 < ∫ u, w u * S.indicator (fun _ ↦ (1:ℝ)) (P u) ∂ballLinkHaar G M r 0
  rw [he]
  have hi := hw.integrable_of_hasCompactSupport (μ := ballLinkHaar G M r 0)
    (HasCompactSupport.of_compactSpace _)
  refine (integral_pos_iff_support_of_nonneg (fun u ↦ Set.indicator_nonneg
    (fun u _ ↦ (wilsonBoltzmann4D_pos s β (P u)).le) u) (hi.indicator ho.measurableSet)).mpr ?_
  refine (ho.measure_pos (ballLinkHaar G M r 0) hn).trans_le (measure_mono ?_)
  intro u hu
  rw [Function.mem_support, Set.indicator_of_mem hu]
  exact (wilsonBoltzmann4D_pos s β (P u)).ne'

theorem sparse_fibre_pos {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε β : ℝ) (q k r : ℕ)
    {W : Ω} (hW : W ∈ sparse F ε q k (cube4 M)) :
    0 < ballCondExpect G F.wilsonPlaq β M r 0
      ((sparse F ε q k (cube4 M)).indicator fun _ ↦ 1) W :=
  fibre_mass_pos (continuous_charPlaq G F.rep) β r (sparse_open F ε q k _) hW

theorem projection_sub_const (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : IsOpen S) {W : Ω} (hW : W ∈ S)
    {f : Ω → ℝ} (hf : Continuous f) (c : ℝ) :
    restrictedProjection s β r S (fun U ↦ f U - c) W =
      restrictedProjection s β r S f W - c := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  let P := fun u ↦ patchBallLinks M r 0 u W
  let w := fun u ↦ wilsonBoltzmann4D s β (P u)
  have hp : Continuous P := patch_continuous r W
  have hw : Continuous w := (continuous_wilsonBoltzmann4D G hs β).comp hp
  have hi {g : Ω → ℝ} (hg : Continuous g) :
      Integrable (fun u ↦ w u * S.indicator g (P u)) (ballLinkHaar G M r 0) := by
    have hh := (hw.mul (hg.comp hp)).integrable_of_hasCompactSupport
      (μ := ballLinkHaar G M r 0) (HasCompactSupport.of_compactSpace _)
    convert hh.indicator (hS.measurableSet.preimage hp.measurable) using 1
    funext u
    by_cases h : P u ∈ S <;> simp [Set.indicator, h]
  have he : (fun u ↦ w u * S.indicator (fun U ↦ f U - c) (P u)) =
      fun u ↦ w u * S.indicator f (P u) - w u * S.indicator (fun _ ↦ (1:ℝ)) (P u) * c := by
    funext u
    by_cases h : P u ∈ S <;> simp [h, mul_sub]
  have hsub : ballCondExpect G s β M r 0 (S.indicator (fun U ↦ f U - c)) W =
      ballCondExpect G s β M r 0 (S.indicator f) W -
        ballCondExpect G s β M r 0 (S.indicator fun _ ↦ 1) W * c := by
    unfold ballCondExpect
    unfold w P at he
    rw [he, integral_sub (hi hf) ((hi (g := fun _ ↦ 1) continuous_const).mul_const c),
      integral_mul_const, sub_div, div_mul_eq_mul_div]
  simp only [restrictedProjection, restrictMean]
  rw [hsub, sub_div, mul_div_cancel_left₀ _ (fibre_mass_pos hs β r hS hW).ne']

theorem retained_projections (hs : Continuous s) (β : ℝ) (R : ℕ)
    {S : Set Ω} (hS : IsOpen S) {W : Ω} (hW : W ∈ S) {f : Ω → ℝ} (hf : Continuous f) :
    NormalizedSparseWilsonAnnulus4D.retained s β R S f W =
      1 / (R : ℝ) * ∑ j : Fin R,
        restrictedProjection s β (R + j.val) S (centredSource s β S f) W := by
  unfold NormalizedSparseWilsonAnnulus4D.retained
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold centredSource
  rw [projection_sub_const hs β _ hS hW hf]
  rfl

theorem retained_signals (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S : Set Ω} (hS : IsOpen S) {W : Ω} (hW : W ∈ S)
    {f : Ω → ℝ} (hf : Continuous f) :
    NormalizedSparseWilsonAnnulus4D.retained s β R S f W =
      1 / (R : ℝ) * ∑ j : Fin R, shellSignal s β (R + j.val) S f W /
        ((R + j.val : ℕ) : ℝ) ^ 4 := by
  unfold NormalizedSparseWilsonAnnulus4D.retained
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn : 0 < ((R + j.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold shellSignal centredSource
  rw [projection_sub_const hs β _ hS hW hf, mul_div_cancel_left₀ _ (pow_pos hn 4).ne']
  rfl

end
end Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
