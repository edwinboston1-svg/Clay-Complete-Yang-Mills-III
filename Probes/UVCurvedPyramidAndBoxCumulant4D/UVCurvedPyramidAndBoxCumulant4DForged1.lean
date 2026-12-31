/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedPyramidAndBoxCumulant4D

/-!
# Forged Probe 1: Understated `L^4` Cumulant Transfer Constant `8 * B ^ 3 * ε` vs `16 * B ^ 3 * ε`
# (`LEAN_RC=1`)

Claims `|jointTrajCumulant4 ... g - jointTrajCumulant4 ... ψ| ≤ 8 * B ^ 3 * ε` on the lattice
trajectory Gibbs measure `jointTrajHaar4D`, where `16 * B ^ 3 * ε` is proved in
`jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le` (`UCPB1c`; must fail with a type mismatch).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D

theorem forged1_understated_L4_cumulant_transfer
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [iNc : ∀ μ, NeZero (Nc μ)] (r : ℕ)
    (g ψ : Fin 4 → JointTrajCfg G Nc r → ℝ)
    (hg_cont : ∀ i, Continuous (g i)) (hψ_cont : ∀ i, Continuous (ψ i))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hg4 : ∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 4) ≤ B ^ 4)
    (hψ4 : ∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ i p) ^ 4) ≤ B ^ 4)
    (hd4 : ∀ i : Fin 4,
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p - ψ i p) ^ 4) ≤ ε ^ 4) :
    |jointTrajCumulant4 G s aSeq β₀ Nc r g - jointTrajCumulant4 G s aSeq β₀ Nc r ψ| ≤
      8 * B ^ 3 * ε :=
  (@jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le G i1 i2 i3 i4 i5 i6 i7 i8 s hs aSeq β₀
    Nc iNc r g ψ hg_cont hψ_cont).1 hB hε hg4 hψ4 hd4
