/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadialTwoPointAndStressWard4D

/-!
# Negative Control G4 for `Aperanton.RadialTwoPointAndStressWard4D`

Hands trivial zero cutoff convergence `𝓝 0` (instead of `𝓝 (P_borchers jw1 ν ψ)`) to
`poincare_momentum_gen_of_strong_tendsto` (must be refused with one `Application type mismatch`).
-/

set_option autoImplicit false

namespace Aperanton.RadialTwoPointAndStressWard4DForged4

open Filter Topology
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RadialTwoPointAndStressWard4D

theorem forged_rw_g4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hStrong_bad : ∀ (ψ : D_borchers jw1) (ν : Fin 4),
      Tendsto (fun R_idx : ℕ ↦ stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx) ψ)
        atTop (𝓝 0)) :
    ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx)
      (F : SchwartzMap (SpacetimeN r) ℂ) (φ : jw1.H_full) (ν : Fin 4),
      let ψ := jw1.mixedState r αs F
      ∃ p_val : ℂ,
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ⟫_ℂ)
          (Complex.I * p_val) 0 ∧
        Tendsto (fun R_idx : ℕ ↦
          stressMatrixElem jw1 φ ψ 0 ν (canonicalSpatialCutoffSeq R_idx))
          atTop (𝓝 p_val) :=
  poincare_momentum_gen_of_strong_tendsto jw1 hStrong_bad

end Aperanton.RadialTwoPointAndStressWard4DForged4
