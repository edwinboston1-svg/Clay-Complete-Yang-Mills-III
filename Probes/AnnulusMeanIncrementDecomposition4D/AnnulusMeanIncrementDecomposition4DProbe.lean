/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanIncrementDecomposition4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.AnnulusMeanIncrementDecomposition4D`

- `K1`: `Z2` at `SU2Group` with Wilson's plaquette function, side `8`, radius `2`, centre `0`.
- `K2`: known answer: at `R = 1` the decomposition `Z1` reads
  `annulusCondCentred 1 ψ z W = ballCondExpect 1 (ψ z) W - fieldMean ψ`.
- `K3`: known answer: `Z0` over the empty family.
- `K4`: from `Z2`, the second moment of the outer term is at most the second moment of the
  annulus mean.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanIncrementDecomposition4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D

noncomputable section

/-- `K1`: the exact second moment of the annulus mean at `SU2Group`, side `8`, radius `2`. -/
theorem probe_k1_second_moment_su2 (β : ℝ)
    {ψ : Site4D (cube4 8) → (Link4D (cube4 8) → SU2Group) → ℝ} (hψ : Continuous (ψ 0)) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 ψ 0 U ^ 2) =
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
          (fun U ↦ (ballCondExpect SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + 2) 0 (ψ 0) U -
            fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8) ψ) ^ 2) +
        ∑ i : Fin 2, ((((i : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) ^ 2 *
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
            (fun U ↦ (ballCondExpect SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + i) 0 (ψ 0) U -
              ballCondExpect SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + (i + 1)) 0
                (ψ 0) U) ^ 2) :=
  ymExpect4D_sq_annulusCondCentred SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num) 0 hψ

/-- `K2`: at `R = 1` the annulus mean is the conditional expectation over the ball of radius
    `1`, centred. -/
theorem probe_k2_radius_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M 1 ψ z W =
      ballCondExpect G s β M 1 z (ψ z) W - fieldMean s β (cube4 M) ψ := by
  rw [annulusCondCentred_eq_outer_add_weighted_increments G s β (le_refl 1) ψ z W,
    Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add, add_zero, div_one, one_mul]
  ring

/-- `K3`: `Z0` over the empty family. -/
theorem probe_k3_empty_family
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (w : ℕ → ℝ) (d : ℕ → (Link4D N → G) → ℝ)
    {c : (Link4D N → G) → ℝ} (hc : Continuous c) :
    ymExpect4D G s β N (fun U ↦ (c U + ∑ i ∈ (∅ : Finset ℕ), w i * d i U) ^ 2) =
      ymExpect4D G s β N (fun U ↦ c U ^ 2) +
        ∑ i ∈ (∅ : Finset ℕ), w i ^ 2 * ymExpect4D G s β N (fun U ↦ d i U ^ 2) :=
  ymExpect4D_sq_add_orthogonal_sum G hs β N w d ∅ (by simp) (by simp) c hc (by simp)

/-- `K4`: the second moment of the outer term is at most that of the annulus mean. -/
theorem probe_k4_outer_term_below
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M (R + R) z (ψ z) U -
          fieldMean s β (cube4 M) ψ) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) := by
  rw [ymExpect4D_sq_annulusCondCentred G hs β hR z hψ]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) ?_)
  unfold ymExpect4D
  exact div_nonneg
    (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (sq_nonneg _))
    (wilsonPartition4D_pos G hs β (cube4 M)).le

end

end Aperanton.AnnulusMeanIncrementDecomposition4DProbe
