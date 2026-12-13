/-
  Aperanton/OffDiagWaveGapless4D.lean -- THE WAVE HAS NO GAP, ITS BUMP IS ORTHOGONAL TO THE
  VACUUM, AND THE POSITIVE MASS SHELL IS INSIDE THE CLOSED FORWARD CONE: THE WAVE ISOLATES NEITHER
  HYPOTHESIS OF SECTION 46'S V2.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 46.2
  (staked alone, `f8c3a70f59`, before any line of this file), rows N1 to N4.

  What is proved.
   N1  `positiveMassShell_subset_closedCone`: `PositiveMassShell4D Δ ⊆ ClosedForwardCone4D` at
       every real `Δ`.
   N2  `wave_bump_perp`: for the wave at `κ = 1` and `0 < ε < c₀`, the vector of the radial bump
       of radius `ε` at `c` is orthogonal to the vacuum (the pair of the vacuum with a one-point
       generator has an odd number of points).
   N3  `wave_not_hasMassGap`: `OSHasMassGap` fails for the wave at every real `Δ` (its time
       evolution is the identity and the bump of N2 is not `0`).
   N4  `wave_bump_shell_null_of_cone`: the shell gets no mass of the wave's bump, from section
       45's `wave_bump_cone_null` and N1 alone.

  So section 46's V3 is a corollary of section 45's W1, and the wave fails both hypotheses of V2
  (the invariance under `O(4)` at the order 2 and the gap): it isolates neither.
  NOT proved: a family with the gap and without the invariance whose bump is off the shell; a
  family with the invariance and without the gap.  Neither is in the tree.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBumpShellMass4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.StripMoment

noncomputable section

/-! ## N1. The shell is inside the cone -/

/-- **N1: THE POSITIVE MASS SHELL IS INSIDE THE CLOSED FORWARD CONE**, at every real `Δ`. -/
theorem positiveMassShell_subset_closedCone (Δ : ℝ) :
    PositiveMassShell4D Δ ⊆ ClosedForwardCone4D := by
  intro p hp
  exact ⟨hp.1.le, le_trans (sq_nonneg Δ) hp.2⟩

/-! ## N2. The wave's bump is orthogonal to the vacuum -/

lemma wave_pairVal_vac_bump {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) :
    pairVal (waveS 1) vac (bumpGen ε c) = 0 := by
  rw [bumpGen_of hε c hc, wave_pairVal]
  split_ifs with h
  · have h' : Even 1 := h
    exact absurd h' Nat.not_even_one
  · rfl

lemma wave_pairVal_bump_vac {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) :
    pairVal (waveS 1) (bumpGen ε c) vac = 0 := by
  rw [bumpGen_of hε c hc, wave_pairVal]
  split_ifs with h
  · have h' : Even 1 := h
    exact absurd h' Nat.not_even_one
  · rfl

/-- **N2: THE VECTOR OF THE WAVE'S RADIAL BUMP IS ORTHOGONAL TO THE VACUUM**, for `0 < ε < c₀`.
Outside that range the generator is the vacuum and the statement is false. -/
theorem wave_bump_perp {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) :
    inner ℝ (osVacuum (osDataOfOffDiag (wave_osHyp 1))) (bumpVec (wave_osHyp 1) ε c) = 0 := by
  rw [inner_vac_bumpVec]
  unfold kern
  rw [wave_pairVal_vac_bump hε c hc, wave_pairVal_bump_vac hε c hc]
  simp

/-! ## N3. The wave has no gap -/

/-- **N3: THE WAVE HAS NO GAP.**  Its time evolution is the identity, and the vector of its bump
is orthogonal to the vacuum and not `0`: the decay clause of the gap fails at every `Δ > 0`. -/
theorem wave_not_hasMassGap (Δ : ℝ) :
    ¬ Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (wave_osHyp 1)) Δ := by
  rintro ⟨hΔ, hdecay, -⟩
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have ht₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hc : (1 / 2 : ℝ) < (ctr 1 0) 0 := by
    rw [ctr_zero]
    exact ht₁
  have hperp := wave_bump_perp hε (ctr 1 0) hc
  have hd := (@hdecay 1 zero_le_one (bumpVec (wave_osHyp 1) (1 / 2) (ctr 1 0)) hperp).1
  rw [wave_semigroup_eq_self 1 zero_le_one] at hd
  have hsq : 0 < ‖bumpVec (wave_osHyp 1) (1 / 2) (ctr 1 0)‖ ^ 2 := by
    have h := wave_bump_norm_pos hε ht₁ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    unfold bumpC at h
    rw [Cx.norm_ofReal] at h
    exact h
  have hpos : 0 < ‖bumpVec (wave_osHyp 1) (1 / 2) (ctr 1 0)‖ := by
    rcases (norm_nonneg (bumpVec (wave_osHyp 1) (1 / 2) (ctr 1 0))).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hsq
      norm_num at hsq
  have hexp : Real.exp (-Δ * 1) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -Δ * 1 < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hlt := mul_lt_mul_of_pos_right hexp hpos
  rw [one_mul] at hlt
  linarith

/-! ## N4. The shell's mass 0 from the cone's -/

/-- **N4: THE SHELL GETS NO MASS OF THE WAVE'S BUMP**, from the cone's statement of section 45 and
N1 alone.  No point mass is named. -/
theorem wave_bump_shell_null_of_cone {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (Δ : ℝ) :
    momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) (bumpC (wave_osHyp 1) ε t₁)
      (PositiveMassShell4D Δ) = 0 :=
  measure_mono_null (positiveMassShell_subset_closedCone Δ) (wave_bump_cone_null hε ht₁)

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.positiveMassShell_subset_closedCone
#print axioms Aperanton.OffDiagOSDatum.wave_bump_perp
#print axioms Aperanton.OffDiagOSDatum.wave_not_hasMassGap
#print axioms Aperanton.OffDiagOSDatum.wave_bump_shell_null_of_cone
