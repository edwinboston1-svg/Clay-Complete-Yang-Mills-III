/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalAllArityTubePolyBound4D

set_option autoImplicit false

namespace Aperanton.GlobalAllArityTubePolyBound4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.GlobalAllArityTubePolyBound4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.ClaySpecEuclideanModel4D

/-- Forged2: bends `1 ≤ C₀` to `0 ≤ C₀` in `tubeKernel_hasGlobalTubePolyBound`. -/
theorem forged2_tubeKernel_global_nonneg_C0
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (m : ℕ) :
    HasTubePolyBound m (tubeKernel hC₁ hlaws ho4 hreal m) :=
  tubeKernel_hasGlobalTubePolyBound (S := S) (C₀ := C₀) hC₀ hlaws ho4 hreal m

end Aperanton.GlobalAllArityTubePolyBound4DForged2
