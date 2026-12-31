/-
  SmallFieldBrascampLiebFibre4DForged0.lean -- written for the landing of 2026-11-21 (the Phase 0
  page, 5.1).  The control that bends a hypothesis on the lattice measure: `SFBL4` on `SU(2)` at
  `δ = 1 / 2` is handed the decomposition of the HALF-box small-field partition function at a
  coupling `β'`, while its conclusion on `swapDefect4D` is asked at `β`.
  Predicted: NOT COMPILED, one type mismatch at the argument `h1_forged`.
-/
import Aperanton.SmallFieldBrascampLiebFibre4D

set_option autoImplicit false

namespace SmallFieldBrascampLiebFibre4DForged0

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClayYangMillsDefs
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SmallFieldBrascampLiebFibre4D

theorem forged_decomposition_at_another_coupling :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      ∀ (L_c : ℕ) [NeZero L_c]
        (K : ℤ → Matrix Unit Unit ℝ)
        (hTh : (cyclicLocalMat L_c K).IsHermitian)
        (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
        {q : ℝ}, 0 ≤ q → q < 1 →
        (∀ i, |hTh.eigenvalues i| ≤ q) →
        (∀ j, |hTf.eigenvalues j| ≤ q) →
        ∀ {c : ℝ}, 0 < c →
        ∀ (a β' : ℝ) {β : ℝ}, 1 ≤ β →
        8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-((1 / 2 : ℝ) / 2) * β) ≤ 1 / 2 →
        ∀ {short_h short_f long_h long_f C_rem κ : ℝ},
        2 * short_h = short_f →
        |long_h| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        |long_f| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        Real.log (∫ V : Link4D (boxHalf4D L_c) → SU2Group,
          coarseBoltzmannSmallField SU2Group
            (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            su2IsCompactConnectedSimpleLieGroup.repDim (1 / 2) a β' V
            ∂(linkHaar4D SU2Group (boxHalf4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod L_c × Unit) (ZMod L_c × Unit) ℝ) -
              cyclicLocalMat L_c K)).det +
            short_h + long_h →
        Real.log (∫ V : Link4D (boxFull4D L_c) → SU2Group,
          coarseBoltzmannSmallField SU2Group
            (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            su2IsCompactConnectedSimpleLieGroup.repDim (1 / 2) a β V
            ∂(linkHaar4D SU2Group (boxFull4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod (2 * L_c) × Unit) (ZMod (2 * L_c) × Unit) ℝ) -
              cyclicLocalMat (2 * L_c) K)).det +
            short_f + long_f →
        haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (2 * L_c) ≤
          2 * (Fintype.card Unit : ℝ) * q ^ L_c / (1 - q) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-((1 / 2 : ℝ) / 2) * β) := by
  obtain ⟨C_p, hCp, hthm⟩ := smallField_fibre_and_peierls_swapDefect_le
    SU2Group su2IsCompactConnectedSimpleLieGroup (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C_p, hCp, ?_⟩
  intro L_c _ K hTh hTf q hq0 hq1 heig_h heig_f c hc a β' β hβ hhalf
    short_h short_f long_h long_f C_rem κ hlift hlong_h hlong_f h1_forged h2
  exact hthm L_c K hTh hTf hq0 hq1 heig_h heig_f hc a hβ hhalf hlift hlong_h hlong_f h1_forged h2

end SmallFieldBrascampLiebFibre4DForged0
