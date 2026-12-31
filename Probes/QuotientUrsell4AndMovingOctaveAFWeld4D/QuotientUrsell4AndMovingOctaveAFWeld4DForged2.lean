/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayMillenniumSpec4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledUrsell4LowerBound4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

/- Forged2 (`QUAF1a`): weakens zero 1-point mean `S_F m 1 F₁ = 0` to `S_F m 1 F₁ = 1`. -/

example
    (S_G S_F : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (T : SeparatedTestQuadruple4D)
    (h1_G : ∀ (m : ℕ) (F₁ : OffDiagSchwartzSubmodule 1), S_G m 1 F₁ = 0)
    (h1_F_bad : ∀ (m : ℕ) (F₁ : OffDiagSchwartzSubmodule 1), S_F m 1 F₁ = 1)
    (hdiff4 : ∀ F₄ : OffDiagSchwartzSubmodule 4,
      Tendsto (fun m : ℕ ↦ S_G m 4 F₄ - S_F m 4 F₄) atTop (𝓝 0))
    (hdiff2 : ∀ F₂ : OffDiagSchwartzSubmodule 2,
      Tendsto (fun m : ℕ ↦ S_G m 2 F₂ - S_F m 2 F₂) atTop (𝓝 0))
    (hbdd2 : ∀ F₂ : OffDiagSchwartzSubmodule 2,
      ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ‖S_F m 2 F₂‖ ≤ B) :
    Tendsto (fun m : ℕ ↦ ursellCumulant4 (S_G m) T - ursellCumulant4 (S_F m) T)
      atTop (𝓝 0) :=
  ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24 S_G S_F T h1_G h1_F_bad
    hdiff4 hdiff2 hbdd2
