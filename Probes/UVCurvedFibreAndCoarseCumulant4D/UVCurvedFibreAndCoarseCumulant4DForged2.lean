/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D

/-!
# Forged Probe 2: Halved Covariance Coefficient `2 * ε_pyr ^ 2` vs `4 * ε_pyr ^ 2` (`LEAN_RC=1`)

Claims `(pyrCondExpect_discharges_htail_hfib2_hfib4 ...).2.1` bounds `|iterCondCov2 ...|` by
`2 * ε_pyr ^ 2` instead of `4 * ε_pyr ^ 2` (must fail with a type mismatch).
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayMillenniumSpec4D Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D

theorem forged2_halved_iterCondCov2_coefficient
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [iM : NeZero M] (hR : 1 ≤ R)
    (σ : Fin 4 → Site4D (scaleBox4D r (cube4 M)))
    (hsep : ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j)))
    (F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (hF_cont : ∀ i : Fin 4, Continuous (F i))
    (hF_loc1 : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        SiteNear4D (scaleBox4D r (cube4 M)) 1 (σ i) e.1 → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (ψ : Fin 4 → (Link4D (cube4 M) → G) → ℝ)
    {B_loc ε_pyr : ℝ} (hB_nn : 0 ≤ B_loc) (hε_nn : 0 ≤ ε_pyr)
    (V : Link4D (cube4 M) → G)
    (hψ_bdd : ∀ i : Fin 4, |ψ i V| ≤ B_loc)
    (hpyr : ∀ (i : Fin 4) (ω : TrajLink4D (cube4 M) r → G),
      |pyrCondExpect G s aSeq β₀ M r R (coarseProjSite r (σ i)) (F i) V ω - ψ i V| ≤ ε_pyr)
    (i j : Fin 4) (hij : i ≠ j) :
    |iterCondCov2 G s aSeq β₀ (cube4 M) r (F i) (F j) V| ≤ 2 * ε_pyr ^ 2 :=
  (@pyrCondExpect_discharges_htail_hfib2_hfib4 G i1 i2 i3 i4 i5 i6 i7 i8 s hs aSeq β₀ M r R iM hR
    σ hsep F hF_cont hF_loc1 ψ B_loc ε_pyr hB_nn hε_nn V hψ_bdd hpyr).2.1 i j hij
