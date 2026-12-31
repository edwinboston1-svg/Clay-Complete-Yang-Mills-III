/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Control `Forged3` for `Aperanton.MultiChannelContinuumDischarges4D`

The probe's `K6` with one bent piece: the Lorentz law of the stress component `(0, 1)` is claimed
with the entries of `Λ⁻¹` where `pseudoscalar_stress_curvQuad_lorentz_of_wick_so4` gives the
entries of `Λ`. Lean must refuse the term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelContinuumDischarges4DForged3

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D

theorem forged3_stress_lorentz_law_with_inverse
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (Λ : ProperOrthochronousLorentz4) (F₁ : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (0 + 1)
        (Fin.cons (embedTag4D (.stress2pp 0 1)) Fin.elim0) (schwartzLorentzN (0 + 1) Λ F₁) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (Λ⁻¹.mat α 0 : ℂ) * (Λ⁻¹.mat β 1 : ℂ) *
          boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (0 + 1)
            (Fin.cons (embedTag4D (.stress2pp α β)) Fin.elim0) F₁ :=
  (pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn_mixed hHolo hPoly hPseudo_so4 hStress_so4 hCurv_so4).2.1
    0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0 1 Λ F₁

end Aperanton.MultiChannelContinuumDischarges4DForged3
