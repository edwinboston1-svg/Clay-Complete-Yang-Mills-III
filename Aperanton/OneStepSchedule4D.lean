/-
  Aperanton/OneStepSchedule4D.lean -- THEOREM S ON ONE RUNG: FOR ONE FIXED NON-NEGATIVE TEST
  FUNCTION THE LATTICE VARIANCE FUNCTIONAL OF THE PLAQUETTE CELL FIELD IS POSITIVE AT COUPLINGS
  AS LARGE AS ONE WISHES.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 7 (staked before this module, commit 838a8a8d62); prediction S7, one rung.

  `schedule_one_rung`: a symbol `x` with `0 ≤ Re x`, supported in `t₀ ≤ v₀`, `|v| ≤ R`, positive at
     a point of the lattice layer `k + 1` (`k ≥ 1`), with `(k + 1) a ≤ t₀` and
     `R + (2 k + 2) a < n a`: for every `B` there is `β ≥ B` with `0 < latVar` at `x` itself.
  `carrier_schedule_one_rung`: the same for the plaquette function of every carrier.

  A correction of the stake: the room that the rung must have is `R + (2 k + 2) a < n a`, where
  `k + 1` is the lowest lattice layer of the support, not `R + 3 a < n a`.

  What is NOT in this module.  Nothing uniform in the rung.  No bound for a normalised field.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCellPositive4D
import Aperanton.OneStepCarrier4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Peristrophe
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

section Schedule

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
lemma timeShiftSite_add_neg (σ : Site4D N) (j : ℤ) :
    timeShiftSite (timeShiftSite σ j) (-j) = σ := by
  have h := timeShiftSite_neg_add σ (-j)
  rw [neg_neg] at h
  exact h

lemma sub_timeVec_zero (v : Spacetime4) (t : ℝ) : (v - timeVec t) 0 = v 0 - t := by
  simp [timeVec]

/-- **THEOREM S ON ONE RUNG.** -/
theorem schedule_one_rung (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ}
    (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) {a : ℝ} (ha : 0 < a) (x : Sym)
    {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) {k : ℕ} (hk : 1 ≤ k)
    (hlayer : ((k : ℝ) + 1) * a ≤ t₀) (vstar : Spacetime4) (hvpos : 0 < (x.1 vstar).re)
    (hvlayer : ⌊vstar 0 / a⌋ = (k : ℤ) + 1)
    (hroom : R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a (plaqCellField s)
      R hR t₀ ht₀ x.1 hbdd hpos := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hak : 0 ≤ a * (k : ℝ) := mul_nonneg ha.le hk0
  have hcont : ∀ σ : Site4D N, Continuous (plaqCellField (G := G) s σ) :=
    fun σ ↦ continuous_plaqCellField hs.cont σ
  -- the symbol moved down `k` lattice steps
  obtain ⟨y, hy⟩ : ∃ y : Sym, y = symShift (-(a * (k : ℝ))) x := ⟨_, rfl⟩
  have hxy : symShift (a * (k : ℝ)) y = x := by
    rw [hy, ← symShift_add, show a * (k : ℝ) + -(a * (k : ℝ)) = 0 by ring, symShift_zero]
  have hq : symShift (a * ((1 : ℕ) : ℝ)) y = symShift (a * (((1 - (k : ℤ) : ℤ)) : ℝ)) x := by
    rw [hy, ← symShift_add]
    congr 1
    push_cast
    ring
  -- supports
  have hyval : ∀ v : Spacetime4, y.1 v = x.1 (v - timeVec (-(a * (k : ℝ)))) := by
    intro v
    rw [hy]
    rfl
  have hy_pos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ - a * (k : ℝ) ≤ v 0 := by
    intro v hv
    rw [hyval] at hv
    have h := hpos _ hv
    rw [sub_timeVec_zero] at h
    linarith
  have hy_bdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ (R + a * (k : ℝ)) ^ 2 := by
    intro v hv
    rw [hy] at hv
    have h := shiftFn_bdd hR hbdd (-(a * (k : ℝ))) v hv
    rw [abs_neg, abs_of_nonneg hak] at h
    exact h
  have hRy : 0 < R + a * (k : ℝ) := by linarith
  have hty : 0 < t₀ - a * (k : ℝ) := by nlinarith
  have hymem : y ∈ Aperanton.ClaySpecZeroPropagation4D.boxSyms (t₀ - a * (k : ℝ))
      (R + a * (k : ℝ)) := ⟨hy_pos, hy_bdd⟩
  have hlow : ((1 : ℕ) : ℝ) * a ≤ t₀ - a * (k : ℝ) := by
    push_cast
    nlinarith
  have hhigh : R + a * (k : ℝ) + a * (k : ℝ) + ((1 : ℕ) : ℝ) * a < (n : ℝ) * a := by
    push_cast
    nlinarith
  -- the symbol one step up
  have hqval : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v =
      y.1 (v - timeVec (a * ((1 : ℕ) : ℝ))) := fun v ↦ rfl
  have hb₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 →
      euclidNormSq4 v ≤ (R + a * (k : ℝ) + a) ^ 2 := by
    intro v hv
    have h := shiftFn_bdd hRy hy_bdd (a * ((1 : ℕ) : ℝ)) v hv
    have e : |a * ((1 : ℕ) : ℝ)| = a := by
      push_cast
      rw [mul_one, abs_of_pos ha]
    rw [e] at h
    exact h
  have hq_time : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 →
      t₀ - a * (k : ℝ) + a ≤ v 0 := by
    intro v hv
    rw [hqval] at hv
    have h := hy_pos _ hv
    rw [sub_timeVec_zero] at h
    push_cast at h
    linarith
  have hp₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 →
      t₀ - a * (k : ℝ) ≤ v 0 := fun v hv ↦ by
    have := hq_time v hv
    linarith
  have hq2 : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 →
      ((2 : ℕ) : ℝ) * a ≤ v 0 := fun v hv ↦ by
    have := hq_time v hv
    push_cast
    nlinarith
  have hR₁ : 0 < R + a * (k : ℝ) + a := by linarith
  have hhigh₁ : R + a * (k : ℝ) + a + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a := by
    push_cast
    nlinarith
  -- the symbol `k` steps up is `x`
  have hb₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 →
      euclidNormSq4 v ≤ R ^ 2 := by
    rw [hxy]
    exact hbdd
  have hp₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 →
      t₀ - a * (k : ℝ) ≤ v 0 := by
    rw [hxy]
    intro v hv
    have := hpos v hv
    linarith
  -- the cell coefficient at the lattice time `2`
  have hσval : ((timeShiftSite (cellSite N a vstar) (1 - (k : ℤ))) 0).val = 2 := by
    rw [timeShiftSite_zero_coord, cellSite_apply, hvlayer, ← Int.cast_add,
      show (k : ℤ) + 1 + (1 - (k : ℤ)) = 2 by ring]
    have hv2 : ((((2 : ℤ) : ZMod (N 0)).val : ℕ) : ℤ) = 2 := by
      rw [ZMod.val_intCast]
      exact Int.emod_eq_of_lt (by norm_num) (by omega)
    omega
  have hcσ : cellCoeffR N a (symShift (a * ((1 : ℕ) : ℝ)) y).1
      (timeShiftSite (cellSite N a vstar) (1 - (k : ℤ))) ≠ 0 := by
    rw [hq]
    show cellCoeffR N a (shiftFn (a * (((1 - (k : ℤ) : ℤ)) : ℝ)) x.1)
      (timeShiftSite (cellSite N a vstar) (1 - (k : ℤ))) ≠ 0
    rw [cellCoeffR_shiftFn ha, timeShiftSite_add_neg]
    exact (cellCoeffR_pos ha x.1 hre vstar hvpos).ne'
  obtain ⟨β, hβB, hβ⟩ := one_step_latVar_all_heights hN hev hN0 hn hs hs0 h1 ha hRy hty hlow k
    hhigh y hymem hk le_rfl (R + a * (k : ℝ) + a) hR₁ hb₁ hp₁ R hR hb₂ hp₂ hq2 hhigh₁ hσval hcσ B
  refine ⟨β, hβB, ?_⟩
  rw [Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn hs.cont β hcont x R hR t₀ ht₀ hbdd hpos]
  rw [Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn hs.cont β hcont
    (symShift (a * (k : ℝ)) y) R hR (t₀ - a * (k : ℝ)) hty hb₂ hp₂, hxy] at hβ
  exact hβ

/-- **THEOREM S ON ONE RUNG, FOR EVERY CARRIER.** -/
theorem carrier_schedule_one_rung {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) {k : ℕ} (hk : 1 ≤ k)
    (hlayer : ((k : ℝ) + 1) * a ≤ t₀) (vstar : Spacetime4) (hvpos : 0 < (x.1 vstar).re)
    (hvlayer : ⌊vstar 0 / a⌋ = (k : ℤ) + 1)
    (hroom : R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq β N a
      (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos :=
  schedule_one_rung hN hev hN0 hn (isCentralSym_wilsonPlaq C) (integral_wilsonPlaq_eq_zero C)
    (wilsonPlaq_one_pos C).ne' ha x hR ht₀ hbdd hpos hre hk hlayer vstar hvpos hvlayer hroom B

end Schedule

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.schedule_one_rung
#print axioms Aperanton.OneStep4D.carrier_schedule_one_rung
