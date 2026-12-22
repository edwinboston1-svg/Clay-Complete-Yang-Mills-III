/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FreeLinkComparisonForTheExactStapledWilsonNormalizer4D

/-!
# A sharpness-uniform exponential estimate on a single coarse link

Keep the average over the 192 actual paths. A quarter of the sharpness can be spent on the
squared distance to the reference. The gain from integrating the remaining displacement
cancels the scale dependence of the denominator.
-/
namespace Aperanton.UniformExponentialMomentForTheActualStapledWilsonLink4D

open MeasureTheory
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.FreeLinkComparisonForTheExactStapledWilsonNormalizer4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} {Nf Nc : Fin 4 → ℕ}

theorem link_numerator (F : FaithfulGaugeCarrier G d) {a : ℝ} (ha : 0 ≤ a)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    (∫ v, Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) *
        Real.exp (a / 4 * pairDeficit F.rep v₀ v) ∂probHaar G) ≤
      Real.exp (a * ((d : ℝ) + stapledPathDeficit F.rep U ℓ v₀)) *
        freeLinkPartition G F (a / 4) := by
  have h : Continuous (fun v : G ↦ pairDeficit F.rep v₀ v) :=
    continuous_const.sub (F.continuous_wilsonPlaq.comp (continuous_const.mul continuous_id))
  have hf := (Real.continuous_exp.comp (action_continuous F a U ℓ)).mul
    (Real.continuous_exp.comp ((continuous_const (y := a / 4)).mul h))
  rw [← free_translate F _ v₀, ← integral_const_mul]
  refine integral_mono (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((free_envelope_integrable F _ v₀).const_mul _) fun v ↦ ?_
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have he : stapledLinkAct F.wilsonPlaq a U ℓ v =
      a * ((d : ℝ) - stapledPathDeficit F.rep U ℓ v) :=
    stapledLinkAct_eq_mul_sub_deficit F.rep a U ℓ v
  rw [he, pairDeficit]
  linarith [mul_le_mul_of_nonneg_left
    (half_deficit_sub_le_stapledPathDeficit G F.rep U ℓ v v₀) ha]

theorem link_exp (F : FaithfulGaugeCarrier G d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Nf Nc : Fin 4 → ℕ} {a : ℝ}, 0 ≤ a →
      ∀ (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G),
      (∫ v, stapledLinkKer G F.wilsonPlaq a U ℓ v *
        Real.exp (a / 4 * pairDeficit F.rep v₀ v) ∂probHaar G) ≤
        C * Real.exp (3 * a * stapledPathDeficit F.rep U ℓ v₀) := by
  obtain ⟨C, hc, h⟩ := quarter_comparison F
  refine ⟨C, hc, fun {Nf Nc a} ha U ℓ v₀ ↦ ?_⟩
  have hc0 : 0 ≤ C := by linarith
  simp only [stapledLinkKer, div_mul_eq_mul_div, integral_div]
  rw [div_le_iff₀ (stapledLinkNorm_pos G F.continuous_wilsonPlaq a U ℓ)]
  have hnum := link_numerator F ha U ℓ v₀
  simp only [div_mul_eq_mul_div] at hnum
  refine hnum.trans ?_
  refine (mul_le_mul_of_nonneg_left (h a ha) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (normalizer_ge_free F ha U ℓ v₀)
    (mul_nonneg hc0 (Real.exp_pos _).le))
  let d₀ := stapledPathDeficit F.rep U ℓ v₀
  have he : Real.exp (a * ((d : ℝ) + d₀)) =
      Real.exp (3 * a * d₀) * Real.exp (a * ((d : ℝ) - 2 * d₀)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold d₀ at he
  rw [he]
  exact le_of_eq (by ring)

theorem corner_link_exp (F : FaithfulGaugeCarrier G d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)],
      (∀ μ, Nf μ = 2 * Nc μ) → ∀ {a δ : ℝ}, 0 ≤ a → 0 ≤ δ →
      ∀ (U : Link4D Nf → G) (ℓ : Link4D Nc),
        (∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q) ≤ δ) →
        (∫ v, stapledLinkKer G F.wilsonPlaq a U ℓ v *
          Real.exp (a / 4 * pairDeficit F.rep (longTwoStep U (dblSite4D ℓ.1) ℓ.2) v)
            ∂probHaar G) ≤ C * Real.exp (192 * a * δ) := by
  obtain ⟨C, hc, h⟩ := link_exp F
  refine ⟨C, hc, fun {Nf Nc} _ he {a δ} ha hδ U ℓ hu ↦ (h ha U ℓ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
  linarith [mul_le_mul_of_nonneg_left (stapledPathDeficit_corner_le F.rep he hδ ℓ hu) ha]

end
end Aperanton.UniformExponentialMomentForTheActualStapledWilsonLink4D
