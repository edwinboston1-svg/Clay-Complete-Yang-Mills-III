/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D

/-!
# Control `Forged1` for `Aperanton.IntraBlockFibreWeld4D`

The probe's `K6` with one bent piece: the large-field part of the half box is bounded with the
constant `1 / 2` where `peierls_additive_dressedSwapDefect4D_bridge` asks for `1 / 5120` (a
hypothesis on the lattice integral of the pair). Lean must refuse the argument `hElf_h_bad` with
a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockFibreWeld4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.DressedBlockedTheory4D

theorem forged1_bridge_with_a_large_field_part_of_half_the_weight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {L_cur : ℕ} [NeZero L_cur]
    {P_half : (Link4D (boxHalf4D L_cur) → G) → ℝ} (hPh_cont : Continuous P_half)
    {P_full : (Link4D (boxFull4D L_cur) → G) → ℝ} (hPf_cont : Continuous P_full)
    {K_base_h R_wrap_h E_lf_h : (Link4D (boxHalf4D L_cur) → G) → ℝ}
    {K_base_f R_wrap_f E_lf_f : (Link4D (boxFull4D L_cur) → G) → ℝ}
    (hKb_h_cont : Continuous K_base_h) (hRw_h_cont : Continuous R_wrap_h)
    (hKb_f_cont : Continuous K_base_f) (hRw_f_cont : Continuous R_wrap_f)
    {z_half : ℝ} (hz_half : 0 < z_half)
    (hPh_eq : ∀ U : Link4D (boxHalf4D L_cur) → G,
      P_half U = z_half * dressedBoltzmann4D s β c_rect (fun U' ↦ K_base_h U' + R_wrap_h U') U +
        E_lf_h U)
    (hPf_eq : ∀ V : Link4D (boxFull4D L_cur) → G,
      P_full V = z_half ^ 2 *
        dressedBoltzmann4D s β c_rect (fun V' ↦ K_base_f V' + R_wrap_f V') V + E_lf_f V)
    (hRw_h_bd : ∀ U, |R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bad : |∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur))| ≤
      (1 / 2 : ℝ) * (z_half *
        dressedPartition4D G s β c_rect (boxHalf4D L_cur) (fun U' ↦ K_base_h U' + R_wrap_h U')))
    (hElf_f_bd : |∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur))| ≤
      (1 / 2560 : ℝ) * (z_half ^ 2 *
        dressedPartition4D G s β c_rect (boxFull4D L_cur)
          (fun V' ↦ K_base_f V' + R_wrap_f V'))) :
    ∃ c_h c_f : ℝ,
      pairDefect G ⟨P_half, P_full, hPh_cont, hPf_cont⟩ =
        dressedSwapDefect4D G s β c_rect L_cur
          (fun U ↦ K_base_h U + (R_wrap_h U + c_h))
          (fun V ↦ K_base_f V + (R_wrap_f V + c_f)) := by
  obtain ⟨c_h, c_f, _, _, _, _, _, _, heq⟩ :=
    peierls_additive_dressedSwapDefect4D_bridge G hs β c_rect hPh_cont hPf_cont hKb_h_cont
      hRw_h_cont hKb_f_cont hRw_f_cont hz_half hPh_eq hPf_eq hRw_h_bd hRw_f_bd hElf_h_bad
      hElf_f_bd
  exact ⟨c_h, c_f, heq⟩

end Aperanton.IntraBlockFibreWeld4DForged1
