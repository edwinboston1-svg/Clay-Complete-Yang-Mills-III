/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

/-!
# A free comparison that keeps the normalizing power of the Wilson kernel

Use the deficit triangle inside the average over paths and integrate the reference envelope
over the whole group. Both the upper envelope of the insertion and the lower envelope of
the normalizer retain one copy of the free link partition function.
-/
namespace Aperanton.FreeLinkComparisonForTheExactStapledWilsonNormalizer4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} {Nf Nc : Fin 4 → ℕ}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem path_comparison (R : ContUnitaryRep G d) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v₀ v : G) :
    stapledPathDeficit R U ℓ v ≤
      2 * stapledPathDeficit R U ℓ v₀ + 2 * pairDeficit R v₀ v := by
  have ht (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
      2 * charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀) -
          charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) ≤
        (d : ℝ) + 2 * pairDeficit R v₀ v := by
    unfold pairDeficit
    linarith [deficit_triangle R (stapledPathHolonomy U ℓ η σ) v₀ v]
  have h := Finset.sum_le_sum (s := faceOffsets4D ℓ.2) fun η _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) fun σ _ ↦ ht η σ
  have hc : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, hc, card_faceOffsets4D, nsmul_eq_mul] at h
  push_cast at h
  unfold stapledPathDeficit
  linarith

omit [T2Space G] [SecondCountableTopology G] in
theorem free_translate (F : FaithfulGaugeCarrier G d) (a : ℝ) (v₀ : G) :
    (∫ v, Real.exp (-a * pairDeficit F.rep v₀ v) ∂probHaar G) = freeLinkPartition G F a :=
  integral_mul_left_eq_self (μ := probHaar G)
    (fun v : G ↦ Real.exp (-a * ((d : ℝ) - F.wilsonPlaq v))) v₀⁻¹

omit [T2Space G] [SecondCountableTopology G] in
theorem free_envelope_integrable (F : FaithfulGaugeCarrier G d) (a : ℝ) (v₀ : G) :
    Integrable (fun v ↦ Real.exp (-a * pairDeficit F.rep v₀ v)) (probHaar G) := by
  have h : Continuous (fun v : G ↦ pairDeficit F.rep v₀ v) :=
    continuous_const.sub (F.continuous_wilsonPlaq.comp (continuous_const.mul continuous_id))
  exact (Real.continuous_exp.comp (continuous_const.mul h)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem action_continuous (F : FaithfulGaugeCarrier G d) (a : ℝ) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) : Continuous (fun v ↦ stapledLinkAct F.wilsonPlaq a U ℓ v) := by
  simp_rw [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ F.continuous_wilsonPlaq.comp
      (continuous_const.mul continuous_id))

omit [T2Space G] [SecondCountableTopology G] in
theorem normalizer_ge_free (F : FaithfulGaugeCarrier G d) {a : ℝ} (ha : 0 ≤ a)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    Real.exp (a * ((d : ℝ) - 2 * stapledPathDeficit F.rep U ℓ v₀)) *
      freeLinkPartition G F (2 * a) ≤ stapledLinkNorm G F.wilsonPlaq a U ℓ := by
  rw [← free_translate F _ v₀, ← integral_const_mul, stapledLinkNorm]
  refine integral_mono ((free_envelope_integrable F _ v₀).const_mul _)
    ((Real.continuous_exp.comp (action_continuous F a U ℓ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun v ↦ ?_
  dsimp only
  rw [← Real.exp_add, Real.exp_le_exp]
  change _ ≤ stapledLinkAct (charPlaq G F.rep) a U ℓ v
  rw [stapledLinkAct_eq_mul_sub_deficit]
  linarith [mul_le_mul_of_nonneg_left (path_comparison F.rep U ℓ v₀ v) ha]

theorem quarter_comparison (F : FaithfulGaugeCarrier G d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 0 ≤ a →
      freeLinkPartition G F (a / 4) ≤ C * freeLinkPartition G F (2 * a) := by
  obtain ⟨C, hC, h⟩ := freeLinkPartition_half_div_uniform_bound G F
  have hc : 0 ≤ C := by linarith
  refine ⟨C ^ 3, one_le_pow₀ hC, fun a ha ↦ ?_⟩
  have ht (t : ℝ) (h0 : 0 ≤ t) :=
    (div_le_iff₀ (freeLinkPartition_pos G F t).1).mp (h t h0)
  have he := ht (2 * a) (by positivity)
  rw [show 2 * a / 2 = a by ring] at he
  rw [show a / 4 = a / 2 / 2 by ring]
  refine (ht _ (by positivity)).trans
    ((mul_le_mul_of_nonneg_left ((ht _ ha).trans
      (mul_le_mul_of_nonneg_left he hc)) hc).trans_eq ?_)
  ring

end
end Aperanton.FreeLinkComparisonForTheExactStapledWilsonNormalizer4D
