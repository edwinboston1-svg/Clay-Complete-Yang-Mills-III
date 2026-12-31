/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanIncrementDecomposition4D

/-!
# Forged control 1: `Z0` with the orthogonality asked on the DIAGONAL

`ymExpect4D_sq_add_orthogonal_sum` asks `E (d i * d k) = 0` for `i ≠ k`. Here it is given for
`i = k` only: a bent hypothesis on Wilson's measure.
-/
set_option autoImplicit false

namespace Aperanton.AnnulusMeanIncrementDecomposition4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D

noncomputable section

theorem forged1_orthogonal_sum_from_the_diagonal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (w : ℕ → ℝ) (d : ℕ → (Link4D N → G) → ℝ) (S : Finset ℕ)
    (hd : ∀ i ∈ S, Continuous (d i))
    (horth_bad : ∀ i ∈ S, ∀ k ∈ S, i = k → ymExpect4D G s β N (fun U ↦ d i U * d k U) = 0)
    (c : (Link4D N → G) → ℝ) (hc : Continuous c)
    (hcd : ∀ i ∈ S, ymExpect4D G s β N (fun U ↦ c U * d i U) = 0) :
    ymExpect4D G s β N (fun U ↦ (c U + ∑ i ∈ S, w i * d i U) ^ 2) =
      ymExpect4D G s β N (fun U ↦ c U ^ 2) +
        ∑ i ∈ S, w i ^ 2 * ymExpect4D G s β N (fun U ↦ d i U ^ 2) :=
  ymExpect4D_sq_add_orthogonal_sum G hs β N w d S hd horth_bad c hc hcd

end

end Aperanton.AnnulusMeanIncrementDecomposition4DForged1
