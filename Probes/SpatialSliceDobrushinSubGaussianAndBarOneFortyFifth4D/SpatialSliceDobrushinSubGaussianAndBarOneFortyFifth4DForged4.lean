/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
# Forged Control 4 (Dropping `(1 - α_Dob) ^ 2` in Interacting Slice MGF) for
# `Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`

Countermodel (`SSDB4` coupled 2-spin model): as `α_Dob → 1⁻`, `(exp 2 + exp (-2)) / 2 > exp 1`,
refuting `(1 - α_Dob) ^ 2`-free sub-Gaussian variance `(∑ c_ℓ^2) / 4`. Must fail with 1 error,
0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged4

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

theorem forged_drop_dobrushin_gap_denominator
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)]
    (q S : (Link3D M → SU3Group) → ℝ)
    (hq_cont : Continuous q) (hq_nn : ∀ U, 0 ≤ q U)
    (hq_mass : ∫ U, q U ∂sliceHaar3D SU3Group M = 1)
    (hS_cont : Continuous S)
    (α_Dob : ℝ) (hα_nn : 0 ≤ α_Dob) (hα_lt1 : α_Dob < 1)
    (R : Link3D M → Link3D M → ℝ) (hR_nn : ∀ i j, 0 ≤ R i j)
    (hrow : ∀ i : Link3D M, (∑ j : Link3D M, R i j) ≤ 1 / (1 - α_Dob))
    (hcol : ∀ j : Link3D M, (∑ i : Link3D M, R i j) ≤ 1 / (1 - α_Dob))
    (c : Link3D M → ℝ) (hc_nn : ∀ ℓ : Link3D M, 0 ≤ c ℓ)
    (e : Link3D M ≃ Fin (Fintype.card (Link3D M)))
    (Δ : ℕ → (Link3D M → SU3Group) → ℝ) (d : ℕ → ℝ) (hd_nn : ∀ k, 0 ≤ d k)
    (htel : ∀ U : Link3D M → SU3Group,
      S U - (∫ W, S W * q W ∂sliceHaar3D SU3Group M) =
        ∑ k ∈ Finset.range (Fintype.card (Link3D M)), Δ k U)
    (hd_dob : ∀ k (hk : k < Fintype.card (Link3D M)),
      d k ≤ ∑ ℓ : Link3D M, R (e.symm ⟨k, hk⟩) ℓ * c ℓ)
    (hpeel : ∀ (η : ℝ) (k : ℕ), k < Fintype.card (Link3D M) →
      (∫ U, (∏ j ∈ Finset.range k, Real.exp (η * Δ j U)) *
          Real.exp (η * Δ k U) * q U ∂sliceHaar3D SU3Group M) ≤
        Real.exp (η ^ 2 * (d k) ^ 2 / 8) *
          ∫ U, (∏ j ∈ Finset.range k, Real.exp (η * Δ j U)) * q U ∂sliceHaar3D SU3Group M)
    (η : ℝ) :
    Real.log (∫ U, Real.exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D SU3Group M)) * q U
        ∂sliceHaar3D SU3Group M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / 2 := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  exact @martingale_dobrushin_slice_subgaussian_mgf_le
    SU3Group i1 i2 i3 i4 i5 i6 i7 i8 M instM q S hq_cont hq_nn hq_mass hS_cont
    α_Dob hα_nn hα_lt1 R hR_nn hrow hcol c hc_nn e Δ d hd_nn htel hd_dob hpeel η

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged4
