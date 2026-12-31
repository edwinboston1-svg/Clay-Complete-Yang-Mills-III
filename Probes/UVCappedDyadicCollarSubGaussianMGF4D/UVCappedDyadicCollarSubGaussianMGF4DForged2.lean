/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

/-!
# Forged Control 2 (`linkHaar4D SU2Group` Control Weakening `0 ≤ condFib` in `UCDC2`)

Must FAIL with a single Lean type error on bare 4D `linkHaar4D SU2Group (cube4 2)`.
-/

set_option autoImplicit false

namespace Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged2

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

private lemma forged2_su2_weak_condFib
    (condFib : (Link4D (cube4 2) → SU2Group) → ℝ)
    (hfib_m : AEStronglyMeasurable condFib (linkHaar4D SU2Group (cube4 2)))
    (hfib_weak : ∀ ω ∈ (Set.univ : Set (Link4D (cube4 2) → SU2Group)), -1 ≤ condFib ω)
    (hfib_bd : ∀ ω ∈ (Set.univ : Set (Link4D (cube4 2) → SU2Group)),
      condFib ω ≤ Real.exp ((1 / 2) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2))
    (hXc_int : Integrable
      ((Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
        fun _ω ↦ Real.exp ((1 : ℝ) * 0))
      (linkHaar4D SU2Group (cube4 2)))
    (hXc_bd : ∫ ω, (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
        (fun _ω ↦ Real.exp ((1 : ℝ) * 0)) ω ∂(linkHaar4D SU2Group (cube4 2)) ≤
      1 * Real.exp ((1 / 2) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) :
    ∫ ω, (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
        (fun _ω ↦ Real.exp ((1 : ℝ) * 0) * condFib ω) ω ∂(linkHaar4D SU2Group (cube4 2)) ≤
      1 * Real.exp ((1 / 2) * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) * (1 : ℝ) ^ 2) :=
  tower_step_subgaussian_mgf (linkHaar4D SU2Group (cube4 2)) Set.univ MeasurableSet.univ
    (fun _ ↦ 0) condFib aestronglyMeasurable_const hfib_m hfib_weak
    (σ_c := 1) (σ_fib := 1) (M_c := 1) (t := 1) hfib_bd hXc_int hXc_bd

end Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged2
