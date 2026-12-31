/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedPyramidAndBoxCumulant4D

/-!
# Forged Probe 2: Missing Positive Trajectory Depth `0 ≤ r` on Duhamel Collar FTC (`LEAN_RC=1`)

Hands `hr_bad : 0 ≤ r` where `1 ≤ r` is required on the lattice pyramid conditional measure in
`pyrCondExpect_sub_eq_intervalIntegral_collarCov` (`UCPB4a`; must fail with a type mismatch).
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D

theorem forged2_zero_depth_duhamel_collar_ftc
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [iM : NeZero M] (hr_bad : 0 ≤ r) (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F U₁ = F U₂)
    (V : Link4D (cube4 M) → G) (ω₀ ω₁ : TrajLink4D (cube4 M) r → G) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω₁ -
        pyrCondExpect G s aSeq β₀ M r R z F V ω₀ =
      ∫ t in (0 : ℝ)..1, pyrDuhamelCollarCov G s aSeq β₀ M r R z F V ω₀ ω₁ t :=
  @pyrCondExpect_sub_eq_intervalIntegral_collarCov G i1 i2 i3 i4 i5 i6 i7 i8 s hs aSeq β₀
    M r R iM hr_bad z F hF hF_loc V ω₀ ω₁
