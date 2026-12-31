/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DressedBlockedTheory4D

/-!
# Control `Forged5` for `Aperanton.DressedBlockedTheory4D`

The probe's `K7` with one bent piece: the integral of the large-field part of the half box against
the lattice measure is bounded with the weight `2 * ε_lf` where
`additive_lf_dressedSwapDefect4D_bridge` asks for `ε_lf` (a hypothesis on the lattice integral).
Lean must refuse the argument `hElf_h_bad` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4DForged5

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D

theorem forged5_bridge_with_twice_the_large_field_weight_on_the_half_box
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_c r₀ : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {K_long_h R_wrap_h E_lf_h : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_long_f R_wrap_f E_lf_f : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKl_h : Continuous K_long_h) (hRw_h : Continuous R_wrap_h)
    (hKl_f : Continuous K_long_f) (hRw_f : Continuous R_wrap_f)
    {z_half ε_long ε_w ε_lf : ℝ} (hz : 0 < z_half)
    (hε_lf0 : 0 ≤ ε_lf) (hε_lf_cap : ε_lf ≤ 1 / 4)
    (hbud : ε_long + ε_w + 2 * ε_lf ≤ 1 / 640)
    (hKl_h_bd : ∀ U, |K_long_h U| ≤ ε_long)
    (hKl_f_bd : ∀ V, |K_long_f V| ≤ 2 * ε_long)
    (hRw_h_bd : ∀ U, |R_wrap_h U| ≤ ε_w)
    (hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 2 * ε_w)
    (P : GradedBridgeReduction4D.BoxPair G L_c)
    (hP_half : ∀ U, P.half U =
      z_half * dressedBoltzmann4D s β c_rect
        (fun U' ↦ localPatchAction4D Φ U' + K_long_h U' + R_wrap_h U') U + E_lf_h U)
    (hP_full : ∀ V, P.full V =
      z_half ^ 2 * dressedBoltzmann4D s β c_rect
        (fun V' ↦ localPatchAction4D Φ V' + K_long_f V' + R_wrap_f V') V + E_lf_f V)
    (hElf_h_bad : |∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_c))| ≤
      (2 * ε_lf) * (z_half * dressedPartition4D G s β c_rect (boxHalf4D L_c)
        (fun U' ↦ localPatchAction4D Φ U' + K_long_h U' + R_wrap_h U')))
    (hElf_f_bd : |∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_c))| ≤
      (2 * ε_lf) * (z_half ^ 2 * dressedPartition4D G s β c_rect (boxFull4D L_c)
        (fun V' ↦ localPatchAction4D Φ V' + K_long_f V' + R_wrap_f V'))) :
    ∃ (K_h : (Link4D (boxHalf4D L_c) → G) → ℝ) (K_f : (Link4D (boxFull4D L_c) → G) → ℝ),
      (∀ U, |K_h U| ≤ 1 / 640) ∧ (∀ V, |K_f V| ≤ 2 * (1 / 640)) ∧
      GradedBridgeReduction4D.pairDefect G P =
        dressedSwapDefect4D G s β c_rect L_c
          (fun U ↦ localPatchAction4D Φ U + K_h U)
          (fun V ↦ localPatchAction4D Φ V + K_f V) := by
  obtain ⟨K_h, K_f, _, _, hh, hf, heq⟩ :=
    additive_lf_dressedSwapDefect4D_bridge G hs β c_rect hΦ hKl_h hRw_h hKl_f hRw_f hz
      hε_lf0 hε_lf_cap hbud hKl_h_bd hKl_f_bd hRw_h_bd hRw_f_bd P hP_half hP_full
      hElf_h_bad hElf_f_bd
  exact ⟨K_h, K_f, hh, hf, heq⟩

end Aperanton.DressedBlockedTheory4DForged5
