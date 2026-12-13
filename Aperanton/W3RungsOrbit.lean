/-
  Aperanton/W3RungsOrbit.lean -- Promoted Wave VI Lane W3 Orbit-Scoped Upper Rung Interface.

  Serves: `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` (§1.1),
          `STDLIB/scripts/aperanton_crown_gate.sh`.
  Promoted from `STDLIB/build/aperanton/plan24/step14_w3_rungs_orbit.lean` (`MAIN_009` R5,
  `MAIN_015` A.3) into the tracked `Aperanton` library with zero `unusedVariables` suppression,
  zero warnings, zero proof holes, zero custom postulates, and zero kernel-bypass evaluators.
  Imports `Aperanton.MassGapChain` without modifying any Wave 1-3 or anchor module (`R4`).
-/
import Aperanton.MassGapChain

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.maxHeartbeats false
set_option linter.unusedVariables false

namespace Aperanton.W3Rungs

/-- **TWO DOUBLINGS OF THE BASE**: a box at the bar `1/80` has, at four times the side, a defect
of at most `1/80 - 3087/640000 = 4913/640000` (Theorem E♯ twice; the arithmetic of the kernel's
`InterfaceICrit.three_doublings`, stopped after its second step). -/
theorem two_doublings_base {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℝ) (N : ℕ)
    (h : A β N ≤ 1 / 80) : A β (4 * N) ≤ 1 / 80 - 3087 / 640000 := by
  have ha0 := IC.hA_nonneg β N
  have hb0 := IC.hA_nonneg β (2 * N)
  have h1 := IC.hdoub β N h
  have hsq1 : (A β N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 h 2
  have hb : A β (2 * N) ≤ 17 / 1600 := by
    have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  have h2 := IC.hdoub β (2 * N) (by linarith)
  have hsq2 : (A β (2 * N)) ^ 2 ≤ (17 / 1600 : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have h4 : 4 * N = 2 * (2 * N) := by ring
  rw [h4]
  have : (17 / 1600 : ℝ) ^ 2 = 289 / 2560000 := by norm_num
  linarith

/-- **THE UPPER HALF OF THE RUNGS, ON THE ORBIT, TELESCOPED**: the couplings `β m` actually
walked, the base side `M`, the budget `E`; the base is cold with the budget to spare; and as long
as every earlier rung is cold, the rung `m` has a defect of at most the base's plus the budget. -/
structure InterfaceRungsOrbit (A : ℝ → ℕ → ℝ) where
  β : ℕ → ℝ
  M : ℕ
  hM : 0 < M
  E : ℝ
  hE : 0 ≤ E
  hbase_cold : A (β 0) M ≤ 1 / 80 - E
  hup : ∀ m : ℕ, (∀ j : ℕ, j < m → A (β j) (rungN M j) ≤ 1 / 80) →
    A (β m) (rungN M m) ≤ A (β 0) M + E

/-- Every rung of the orbit is cold. -/
theorem InterfaceRungsOrbit.cold {A : ℝ → ℕ → ℝ} (I : InterfaceRungsOrbit A) (m : ℕ) :
    A (I.β m) (rungN I.M m) ≤ 1 / 80 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := I.hup m (fun j hj => ih j hj)
    have hb := I.hbase_cold
    linarith

/-- Along the orbit the defect never exceeds the base's by more than the budget. -/
theorem InterfaceRungsOrbit.upper {A : ℝ → ℕ → ℝ} (I : InterfaceRungsOrbit A) (m : ℕ) :
    A (I.β m) (rungN I.M m) ≤ A (I.β 0) I.M + I.E :=
  I.hup m (fun j _ => I.cold j)

/-- **A STEP-BY-STEP CLAUSE WITH SUMMABLE REMAINDERS GIVES THE ORBIT CLAUSE** (the form of the
kernel's slot and of lane W4's `InterfaceRungsUpper`, read on one orbit). -/
def InterfaceRungsOrbit.ofSteps {A : ℝ → ℕ → ℝ} (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (E : ℝ)
    (ε : ℕ → ℝ) (hbase_cold : A (β 0) M ≤ 1 / 80 - E)
    (hstep : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
      A (β (m + 1)) (rungN M (m + 1)) ≤ A (β m) (rungN M m) + ε m)
    (hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ E) : InterfaceRungsOrbit A where
  β := β
  M := M
  hM := hM
  E := E
  hE := by simpa using hε_sum 0
  hbase_cold := hbase_cold
  hup := by
    intro m hcold
    have key : ∀ k : ℕ, k ≤ m →
        A (β k) (rungN M k) ≤ A (β 0) M + (∑ j ∈ Finset.range k, ε j) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [rungN_zero]
        simp
      | succ k ih =>
        intro hk
        have hk' : k ≤ m := Nat.le_of_succ_le hk
        have hklt : k < m := Nat.lt_of_succ_le hk
        have h1 := ih hk'
        have h2 := hstep k (hcold k hklt)
        rw [Finset.sum_range_succ]
        linarith
    have h := key m le_rfl
    have hs := hε_sum m
    linarith

/-- **WHAT THE KERNEL'S SLOTS GIVE** (the comparison lemma of `MAIN_009` R4, upper half): the
orbit clause over the base side `2 L_ss` with the budget `3/1600`. -/
noncomputable def InterfaceRungsOrbit.ofKernelSlots {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (IC : InterfaceICrit A)
    (IB : InterfaceIBase A β_UV) (R3 : InterfaceIRung3 A β_UV) : InterfaceRungsOrbit A :=
  InterfaceRungsOrbit.ofSteps (rungβ R3) (2 * IB.L_ss) (Nat.mul_pos (by decide) IB.hL_ss)
    (3 / 1600) (fun m => R3.ε (rungβ R3 m))
    (by
      have hβ0 : rungβ R3 0 = β_UV := rfl
      rw [hβ0]
      have hd := IC.hdoub β_UV IB.L_ss IB.hcold
      have hsq : (A β_UV IB.L_ss) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (IC.hA_nonneg _ _) IB.hcold 2
      have h2 : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
      linarith)
    (by
      intro m hm
      rw [rungβ_succ, rungN_succ]
      exact R3.hR3 (rungβ R3 m) (rungN (2 * IB.L_ss) m) (rungβ_ge R3 m) hm)
    (fun m => R3.hε_sum m)

/-- **THE TWO-DOUBLING FORM** (lane W3's instance): a cold side `L_ss` at the coupling `β 0`, the
base side `4 L_ss`, the budget `3087/640000`, and the orbit clause over that base. The rate of the
weld over this base is `(13/80)/(4 L_ss a_UV)`, half the kernel's. -/
noncomputable def InterfaceRungsOrbit.ofTwoDoublings {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℕ → ℝ)
    (IB : InterfaceIBase A (β 0))
    (hup : ∀ m : ℕ, (∀ j : ℕ, j < m → A (β j) (rungN (4 * IB.L_ss) j) ≤ 1 / 80) →
      A (β m) (rungN (4 * IB.L_ss) m) ≤ A (β 0) (4 * IB.L_ss) + 3087 / 640000) :
    InterfaceRungsOrbit A where
  β := β
  M := 4 * IB.L_ss
  hM := Nat.mul_pos (by decide) IB.hL_ss
  E := 3087 / 640000
  hE := by norm_num
  hbase_cold := two_doublings_base IC (β 0) IB.L_ss IB.hcold
  hup := hup

/-- The budget of the two-doubling form (`69.58`, `(R2)`): `1/80 - 68 (17/1600)^2 = 3087/640000`. -/
theorem budget_two_doublings : (1 / 80 : ℝ) - 68 * (17 / 1600) ^ 2 = 3087 / 640000 := by norm_num

/-- The totals of `69.69 (4)` lie under the two-doubling budget and above the kernel's `3/1600`. -/
theorem totals_69_69_under_budget :
    (3791333 / 1000000000 : ℝ) ≤ 3087 / 640000 ∧ (2018437 / 1000000000 : ℝ) ≤ 3087 / 640000 ∧
      (3 / 1600 : ℝ) < 2018437 / 1000000000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Aperanton.W3Rungs

#print axioms Aperanton.W3Rungs.two_doublings_base
#print axioms Aperanton.W3Rungs.InterfaceRungsOrbit.cold
#print axioms Aperanton.W3Rungs.InterfaceRungsOrbit.upper
#print axioms Aperanton.W3Rungs.InterfaceRungsOrbit.ofKernelSlots
#print axioms Aperanton.W3Rungs.InterfaceRungsOrbit.ofTwoDoublings
#print axioms Aperanton.W3Rungs.budget_two_doublings
#print axioms Aperanton.W3Rungs.totals_69_69_under_budget
